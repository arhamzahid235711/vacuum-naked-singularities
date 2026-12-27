# SPDX-License-Identifier: Apache-2.0
SHELL := /bin/sh
.PHONY: paper check-paper experiments lean kernels compare verify

paper:
	python3 verification/build-paper.py --write

check-paper:
	python3 verification/build-paper.py --check

experiments:
	sh verification/experiments/check.sh

lean:
	verification/check-lean.sh

kernels:
	verification/check-lean.sh --external

compare:
	verification/compare.sh

verify: check-paper experiments kernels compare
