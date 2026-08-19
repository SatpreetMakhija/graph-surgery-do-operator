LATEXMK ?= latexmk
NAME := do-operator-semantics
BUILD := build
ARXIV_OUT := output/arxiv
ARXIV_STAGE := $(ARXIV_OUT)/staging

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
	rm -rf $(ARXIV_STAGE)
	mkdir -p $(ARXIV_STAGE)/anc/lean-mechanization
	cp main.tex references.bib llncs.cls splncs04.bst $(ARXIV_STAGE)/
	cp $(BUILD)/$(NAME).bbl $(ARXIV_STAGE)/main.bbl
	rsync -a --exclude='.lake/' --exclude='.DS_Store' \
		../mechanization/ $(ARXIV_STAGE)/anc/lean-mechanization/
	cp ../LICENSE $(ARXIV_STAGE)/anc/lean-mechanization/LICENSE
	COPYFILE_DISABLE=1 tar -czf $(ARXIV_OUT)/$(NAME)-source.tar.gz \
		-C $(ARXIV_STAGE) \
		main.tex main.bbl references.bib llncs.cls splncs04.bst anc
	rm -rf $(ARXIV_STAGE)

clean:
	$(LATEXMK) -C -outdir=$(BUILD) -jobname=$(NAME) main.tex
	rm -rf $(BUILD) $(ARXIV_OUT)
