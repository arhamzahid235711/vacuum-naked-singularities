SHELL := /bin/sh
.PHONY: paper multiscale experiments lean verify

paper:
	mkdir -p build
	cd manuscripts && latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=../build bridge.tex
	cp build/bridge.pdf manuscripts/bridge.pdf

multiscale:
	mkdir -p build
	python3 manuscripts/ms/assemble.py
	cd manuscripts && latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=../build multiscale.tex
	cp build/multiscale.pdf manuscripts/multiscale.pdf

experiments:
	sh experiments/check.sh

lean:
	verification/check-lean.sh

verify: paper multiscale experiments lean
