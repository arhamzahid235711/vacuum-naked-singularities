#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
if [ -n "${MATHLIB_DIR:-}" ]; then
    cd "$MATHLIB_DIR"
    test "$(git rev-parse HEAD)" = c44e0c8ee63ca166450922a373c7409c5d26b00b
else
    cd "$here"
fi
lake env lean "$here/Horizon.lean"
lake env lean "$here/OpticalEnd.lean"
lake env lean "$here/SignedFront.lean"
lake env lean "$here/MarkedCut.lean"
