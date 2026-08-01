{
  description = "Theorem Proving in Lean";

  inputs = {
    flake-parts.url = "github:hercules-ci/flake-parts";
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
  };

  outputs = inputs @ {flake-parts, ...}:
    flake-parts.lib.mkFlake {inherit inputs;} {
      systems = ["x86_64-linux" "aarch64-linux" "aarch64-darwin" "x86_64-darwin"];
      perSystem = {pkgs, ...}: let
        # tools that must be the SAME version on the dev host and in the
        # sandbox; sandbox-only tooling lives in the Dockerfile
        shared = with pkgs; [elan];
      in {
        devShells.default = pkgs.mkShell {
          packages = shared ++ [pkgs.just];
        };
        packages.sandbox-env = pkgs.buildEnv {
          name = "sandbox-env";
          paths = shared;
        };
      };
    };
}
