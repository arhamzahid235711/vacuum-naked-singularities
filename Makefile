# SPDX-License-Identifier: Apache-2.0
SHELL := /bin/sh
.PHONY: paper check-paper experiments lean kernels compare verify

paper:
	python3 verification/build-paper.py --write
	python3 verification/correspondence.py --write

check-paper:
	python3 verification/build-paper.py --check
	python3 verification/correspondence.py
	python3 verification/test_correspondence.py

experiments:
	sh verification/experiments/check.sh

lean:
	verification/check-lean.sh

kernels:
	verification/check-lean.sh --external

compare:
	verification/compare.sh

verify: check-paper experiments kernels compare
