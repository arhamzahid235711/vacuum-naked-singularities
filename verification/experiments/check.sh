#!/bin/sh
set -eu
cd "$(dirname "$0")"
for script in verify_transport.py verify_horizon.py verify_optics.py referee1-check.py referee2_radial.py verify_fixed_scale.py verify_multiscale.py verify_signed_front.py verify_marked_cut.py verify_short_cone.py
do
    echo "Running $script"
    python3 "$script"
done
