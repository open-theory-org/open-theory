#!/usr/bin/env bash
# Install bubblewrap for `lake comparator` on an Ubuntu 24.04 runner, and check that it works.
#
# Ubuntu 24.04 restricts unprivileged user namespaces through AppArmor
# (kernel.apparmor_restrict_unprivileged_userns=1). Rather than lifting that for every process,
# this grants user namespaces to /usr/bin/bwrap alone, the way Ubuntu documents for programs that
# need them. The code being judged runs inside bwrap and gets no such profile.
set -euo pipefail

sudo apt-get update -qq
sudo apt-get install -y -qq bubblewrap

if [ -e /proc/sys/kernel/apparmor_restrict_unprivileged_userns ]; then
  sudo tee /etc/apparmor.d/bwrap >/dev/null <<'EOF'
abi <abi/4.0>,
include <tunables/global>

profile bwrap /usr/bin/bwrap flags=(unconfined) {
  userns,

  include if exists <local/bwrap>
}
EOF
  sudo apparmor_parser -r /etc/apparmor.d/bwrap
fi

bwrap --ro-bind / / --unshare-all --die-with-parent true
echo "bubblewrap works: $(bwrap --version)"
