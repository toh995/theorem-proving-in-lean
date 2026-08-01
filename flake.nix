{
  description = "Theorem Proving in Lean — dev shell + agent sandbox";

  inputs = {
    flake-parts.url = "github:hercules-ci/flake-parts";
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
    microvm = {
      url = "github:microvm-nix/microvm.nix";
      inputs.nixpkgs.follows = "nixpkgs";
    };
  };

  outputs = inputs @ {
    flake-parts,
    nixpkgs,
    ...
  }:
    flake-parts.lib.mkFlake {inherit inputs;} {
      systems = ["x86_64-linux" "aarch64-linux" "aarch64-darwin" "x86_64-darwin"];

      flake.nixosConfigurations.sandbox = nixpkgs.lib.nixosSystem {
        system = "aarch64-linux";
        specialArgs = {inherit inputs;};
        modules = [
          inputs.microvm.nixosModules.microvm
          ./nix/sandbox.nix
        ];
      };

      perSystem = {pkgs, ...}: {
        devShells.default = pkgs.mkShell {
          packages = with pkgs; [elan just];
        };
        # host-side runner for the sandbox VM: `nix run .#sandbox`
        packages.sandbox =
          inputs.self.nixosConfigurations.sandbox.config.microvm.declaredRunner;
      };
    };
}
