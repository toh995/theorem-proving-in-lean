#!/bin/bash
# uid-fence: only the proxy's uid gets direct egress. The agent can reach
# nothing but localhost (i.e. the proxy), which enforces the domain
# allowlist by hostname — no IP resolution loops, and DNS is closed to the
# agent entirely (the proxy resolves).
set -euo pipefail

iptables -F OUTPUT
iptables -P OUTPUT DROP
iptables -A OUTPUT -o lo -j ACCEPT
iptables -A OUTPUT -m owner --uid-owner tinyproxy -j ACCEPT
iptables -A OUTPUT -m state --state ESTABLISHED,RELATED -j ACCEPT

# self-tests
proxy="http://127.0.0.1:8888"
code() { curl -s -o /dev/null -w '%{http_code}' --max-time 10 -x "$1" "$2" || true; }

# direct egress (bypassing the proxy) must fail
if curl -s --noproxy '*' --max-time 5 https://example.com >/dev/null 2>&1; then
  echo "FIREWALL SELF-TEST FAILED: direct egress is open" >&2
  exit 1
fi
# non-allowlisted domain through the proxy must be denied
if [ "$(code "$proxy" https://example.com)" = "200" ]; then
  echo "FIREWALL SELF-TEST FAILED: proxy allows example.com" >&2
  exit 1
fi
# allowlisted domain through the proxy must connect (any HTTP status is fine)
if [ "$(code "$proxy" https://api.anthropic.com)" = "000" ]; then
  echo "FIREWALL SELF-TEST FAILED: proxy cannot reach api.anthropic.com" >&2
  exit 1
fi
echo "egress fence active: proxy-only, domain allowlist enforced"
