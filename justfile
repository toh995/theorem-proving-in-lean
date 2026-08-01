# boot the agent sandbox (nix rebuilds it automatically if the flake changed)
sandbox:
    mkdir -p .sandbox-home
    nix run .#sandbox
