FROM nixos/nix:latest AS builder
WORKDIR /build
COPY flake.nix flake.lock ./
RUN nix build --extra-experimental-features "nix-command flakes" \
      .#sandbox-env -o /tmp/result
RUN mkdir -p /tmp/closure && cp -R $(nix-store -qR /tmp/result) /tmp/closure

FROM docker/sandbox-templates:claude-code
COPY --from=builder /tmp/closure /nix/store
COPY --from=builder /tmp/result /opt/sandbox-env
ENV PATH=/opt/sandbox-env/bin:$PATH

USER root
RUN echo 'export PATH=/opt/sandbox-env/bin:$PATH' >> /etc/sandbox-persistent.sh

USER agent
COPY lean-toolchain /tmp/lean-toolchain
RUN elan toolchain install "$(cat /tmp/lean-toolchain)" \
 && elan default "$(cat /tmp/lean-toolchain)"
