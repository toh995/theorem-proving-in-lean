image_ref := "local.test/tpil-sandbox:latest"
sandbox_name := "tpil"

sbx:
    sbx run --name {{sandbox_name}}

sbx-build:
    #!/usr/bin/env bash
    set -euo pipefail
    podman machine init 2>/dev/null || true
    podman machine start 2>/dev/null || true
    podman build --pull=newer -f .sandbox/Dockerfile -t {{image_ref}} .
    tar_path="$(mktemp -d)/img.tar"
    podman save --format docker-archive -o "$tar_path" {{image_ref}}
    sbx template load "$tar_path"
    rm -rf "$(dirname "$tar_path")"
    sbx rm --force {{sandbox_name}} 2>/dev/null || true
    sbx run --template {{image_ref}} --kit ./.sandbox/kit --name {{sandbox_name}} claude
