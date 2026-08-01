# boot the agent sandbox; `container build` is cached, so unchanged
# sources rebuild in ~1s and the image is always current
sandbox:
    mkdir -p .sandbox-home
    container system start 2>/dev/null || true
    container build -t tpil-sandbox .
    container run --rm -it --cpus 4 --memory 4g \
        --volume "$PWD:/workspace" \
        --volume "$PWD/.sandbox-home:/home/agent" \
        tpil-sandbox

# refresh "latest" everywhere: re-pull base images and bust the layer cache
# so claude-code, apt packages, etc. actually update
sandbox-update:
    container build --no-cache -t tpil-sandbox .
