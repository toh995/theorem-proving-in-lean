{
  lib,
  pkgs,
  inputs,
  ...
}: let
  workspaceHost = "/Users/toh995/theorem-proving-in-lean";

  # Egress allowlist. Everything else is dropped by nftables below.
  allowedDomains = [
    "api.anthropic.com" # Claude API
    "claude.ai" # OAuth sign-in
    "console.anthropic.com" # OAuth sign-in
    "cache.nixos.org" # signed binary cache (registry is pinned, no github needed)
    "release.lean-lang.org" # elan toolchain downloads
  ];
in {
  system.stateVersion = "25.05";
  networking.hostName = "tpil-sandbox";
  nixpkgs.config.allowUnfree = true; # claude-code

  microvm = {
    hypervisor = "vfkit";
    vcpu = 4;
    mem = 4096;
    vmHostPackages = inputs.nixpkgs.legacyPackages.aarch64-darwin;
    interfaces = [
      {
        type = "user"; # vfkit only supports user-mode networking (egress only)
        id = "net0";
        mac = "02:00:00:00:00:01";
      }
    ];
    shares = [
      {
        tag = "workspace";
        source = workspaceHost;
        mountPoint = "/workspace";
        proto = "virtiofs";
      }
      {
        tag = "agent-home";
        source = "${workspaceHost}/.sandbox-home";
        mountPoint = "/home/agent";
        proto = "virtiofs";
      }
    ];
  };

  networking.useDHCP = true;

  # uid 501 matches the macOS host uid so virtiofs file ownership lines up;
  # NixOS forbids isNormalUser below uid 1000, hence the isSystemUser shape
  users.groups.agent = {};
  users.users.agent = {
    isSystemUser = true;
    uid = 501;
    group = "agent";
    home = "/home/agent";
    createHome = false; # virtiofs mount
    shell = pkgs.bashInteractive;
    password = "";
  };
  services.getty.autologinUser = "agent";

  environment.systemPackages = with pkgs; [
    claude-code
    elan
    git
    jq
    ripgrep
    fd
    python3
    gnumake
    unzip
    curl
    which
    file
    tree
  ];

  # elan-downloaded Lean toolchains are FHS dynamic binaries; nix-ld lets
  # them run on NixOS
  programs.nix-ld.enable = true;

  nix.settings.experimental-features = ["nix-command" "flakes"];
  # pin the registry to the baked nixpkgs: `nix shell nixpkgs#foo` evaluates
  # offline and only needs cache.nixos.org for binaries
  nix.registry.nixpkgs.flake = inputs.nixpkgs;

  environment.variables.CLAUDE_CODE_DISABLE_NONESSENTIAL_TRAFFIC = "1";
  environment.loginShellInit = ''
    if [ "$USER" = agent ] && [ -d /workspace ]; then cd /workspace; fi
  '';

  # --- egress firewall: default-drop, allowlist resolved at boot ---
  networking.firewall.enable = false;
  networking.nftables = {
    enable = true;
    ruleset = ''
      table inet egress {
        set allowed4 {
          type ipv4_addr
          flags interval
        }
        chain output {
          type filter hook output priority 0; policy drop;
          oifname "lo" accept
          ct state established,related accept
          udp dport { 53, 67, 68, 123 } accept
          tcp dport 53 accept
          tcp dport { 80, 443 } ip daddr @allowed4 accept
        }
      }
    '';
  };

  systemd.services.egress-allowlist = {
    description = "Resolve allowlisted domains into the nftables egress set";
    after = ["network-online.target" "nftables.service"];
    wants = ["network-online.target"];
    wantedBy = ["multi-user.target"];
    serviceConfig.Type = "oneshot";
    path = with pkgs; [nftables getent gawk coreutils];
    script = ''
      for d in ${lib.concatStringsSep " " allowedDomains}; do
        for ip in $(getent ahostsv4 "$d" | awk '{print $1}' | sort -u); do
          nft add element inet egress allowed4 "{ $ip }" || true
        done
      done
    '';
  };
  # CDN IPs rotate; re-resolve periodically
  systemd.timers.egress-allowlist = {
    wantedBy = ["timers.target"];
    timerConfig.OnUnitActiveSec = "5m";
  };
}
