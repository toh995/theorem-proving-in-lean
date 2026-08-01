{
  description = "Theorem Proving in Lean";

  inputs = {
    flake-parts.url = "github:hercules-ci/flake-parts";
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
  };

  outputs = inputs @ {
    flake-parts,
    nixpkgs,
    ...
  }:
    flake-parts.lib.mkFlake {inherit inputs;} {
      systems = ["x86_64-linux" "aarch64-linux" "aarch64-darwin"];
      perSystem = {
        lib,
        system,
        ...
      }: let
        pkgs = import nixpkgs {
          inherit system;
          config.allowUnfreePredicate = pkg:
            builtins.elem (lib.getName pkg) ["docker-sbx"];
        };

        # packages shared between the host dev machine, and the sandbox
        shared = with pkgs; [elan];
      in {
        devShells.default = pkgs.mkShell {
          packages = with pkgs;
            shared
            ++ [just docker-sbx podman]
            # podman machine's applehv provider drives its VM through vfkit
            ++ lib.optionals pkgs.stdenv.isDarwin [vfkit];
        };
        packages.sandbox-env = pkgs.buildEnv {
          name = "sandbox-env";
          paths = shared;
        };
      };
    };
}
