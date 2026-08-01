FROM nixos/nix:latest AS builder
WORKDIR /src
COPY flake.nix flake.lock ./
RUN nix build --extra-experimental-features "nix-command flakes" \
      .#sandbox-env -o /tmp/result
RUN mkdir -p /tmp/closure && cp -R $(nix-store -qR /tmp/result) /tmp/closure

FROM ubuntu:latest

# host/sandbox-shared tools from the flake (currently: elan); nixpkgs store
# paths are self-contained, so they run on Ubuntu without a nix installation
COPY --from=builder /tmp/closure /nix/store
COPY --from=builder /tmp/result /opt/sandbox-env
ENV PATH=/opt/elan/bin:/opt/sandbox-env/bin:$PATH

# sandbox-only agent toolbox
RUN apt-get update && apt-get install -y --no-install-recommends \
      ca-certificates curl git jq python3 ripgrep fd-find unzip \
      build-essential iptables tinyproxy nodejs npm \
 && rm -rf /var/lib/apt/lists/* \
 && ln -s "$(command -v fdfind)" /usr/local/bin/fd

RUN npm install -g @anthropic-ai/claude-code

# uid 501 matches the macOS host uid so virtiofs file ownership lines up
RUN useradd --uid 501 --create-home --shell /bin/bash agent

# bake the pinned Lean toolchain outside /home/agent, since the home dir is
# shadowed by the persistent volume mount at runtime
ENV ELAN_HOME=/opt/elan
COPY lean-toolchain /tmp/lean-toolchain
RUN mkdir -p /opt/elan && chown agent:agent /opt/elan
USER agent
RUN elan toolchain install "$(cat /tmp/lean-toolchain)" \
 && elan default "$(cat /tmp/lean-toolchain)"
USER root

COPY sandbox/ /opt/sandbox/
RUN chmod +x /opt/sandbox/*.sh

# all egress goes through the domain-filtering proxy; direct egress is
# blocked per-uid by init-firewall.sh at boot
ENV HTTP_PROXY=http://127.0.0.1:8888 \
    HTTPS_PROXY=http://127.0.0.1:8888 \
    NO_PROXY=localhost,127.0.0.1
RUN printf 'Acquire::http::Proxy "http://127.0.0.1:8888";\nAcquire::https::Proxy "http://127.0.0.1:8888";\n' \
      > /etc/apt/apt.conf.d/99sandbox-proxy

ENV DISABLE_AUTOUPDATER=1
ENV CLAUDE_CODE_DISABLE_NONESSENTIAL_TRAFFIC=1

WORKDIR /workspace
ENTRYPOINT ["/opt/sandbox/entrypoint.sh"]
