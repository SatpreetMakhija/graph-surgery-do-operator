LATEXMK ?= latexmk
NAME := do-operator-semantics
BUILD := build
ARXIV_OUT := output/arxiv

.PHONY: all check arxiv clean

all:
	mkdir -p $(BUILD)
	$(LATEXMK) -pdf -interaction=nonstopmode -halt-on-error \
		-outdir=$(BUILD) -jobname=$(NAME) main.tex
	cp $(BUILD)/$(NAME).pdf $(NAME).pdf

check: all
	@if grep -E 'LaTeX Warning|Package .* Warning|Overfull|undefined references|multiply defined' \
		$(BUILD)/$(NAME).log; then \
		echo "LaTeX warnings or layout errors found" >&2; \
		exit 1; \
	fi
	@echo "Paper build and log audit passed."

arxiv: all
	mkdir -p $(ARXIV_OUT)
	cp $(BUILD)/$(NAME).bbl main.bbl
	COPYFILE_DISABLE=1 tar -czf $(ARXIV_OUT)/$(NAME)-source.tar.gz \
		main.tex main.bbl llncs.cls
	rm -f main.bbl

clean:
	$(LATEXMK) -C -outdir=$(BUILD) -jobname=$(NAME) main.tex
	rm -rf $(BUILD) $(ARXIV_OUT)
