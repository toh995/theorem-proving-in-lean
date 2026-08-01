#!/bin/bash
set -euo pipefail

tinyproxy -c /opt/sandbox/tinyproxy.conf
/opt/sandbox/init-firewall.sh

exec setpriv --reuid=agent --regid=agent --init-groups \
  env HOME=/home/agent USER=agent \
  claude --dangerously-skip-permissions "$@"
