SHELL := /bin/sh
.PHONY: paper experiments lean verify

paper:
	mkdir -p build
	cd manuscripts && latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=../build bridge.tex
	cp build/bridge.pdf manuscripts/bridge.pdf

experiments:
	sh experiments/check.sh

lean:
	sh formalization/check.sh

verify: paper experiments lean
