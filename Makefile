.PHONY: all build audit check replay demo crosscheck report

all: check

build:
	lake build

audit: build
	@lake env lean -DwarningAsError=true Audit.lean >.lake/audit.log 2>&1 || { cat .lake/audit.log; exit 1; }
	@head -n 2 .lake/audit.log

replay: build
	lake env leanchecker --fresh Patterns

check: audit replay
	@echo "Kernel replay succeeded. Selected theorem types are in .lake/audit.log."

crosscheck: audit
	lake env sh scripts/replay.sh

demo: build
	lake env lean -DwarningAsError=true Demo.lean

report:
	@mkdir -p .lake/tex
	latexmk -pdf -interaction=nonstopmode -halt-on-error -file-line-error -outdir=.lake/tex report/patterns.tex
	@cp .lake/tex/patterns.pdf report/patterns.pdf
