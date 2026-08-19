.PHONY: all check paper mechanization clean

all: check

check: paper mechanization

paper:
	$(MAKE) -C paper check

mechanization:
	cd mechanization && ./check.sh

clean:
	$(MAKE) -C paper clean
