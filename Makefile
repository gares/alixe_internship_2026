# Each directory has its own _RocqProject, from which a makefile is generated.
#
#   make             build everything, tests included
#   make calc        build one directory, and what it depends on
#   make build-calc  build one directory only (used by the opam packages)
#   make install     install calc and calc_mathcomp
#
# By default the rocq found in PATH is used. To select an opam switch, run
# "make SWITCH=name" or put "SWITCH = name" in Makefile.local (not versioned).
-include Makefile.local

DIRS = calc calc_mathcomp tests
RUN = $(if $(SWITCH),opam exec --switch=$(SWITCH) --set-switch --)

all: tests

calc: build-calc
calc_mathcomp: build-calc_mathcomp
tests: build-tests

# Only when building from the root: the opam packages use the installed files, and
# not the ones in calc, see calc_mathcomp/Makefile.coq.local.
ifeq ($(filter build-% install-%,$(MAKECMDGOALS)),)
export CALC_FROM_SOURCES = yes
build-calc_mathcomp: build-calc
build-tests: build-calc_mathcomp
endif

$(DIRS:%=build-%): build-%: %/Makefile.coq
	+@$(RUN) $(MAKE) -C $* -f Makefile.coq

# The packages are installed as findlib packages, and also in user-contrib, where
# they are found without passing -package to rocq (--legacy-support). A package can
# only have one -Q: the Makefile.coq.local files add the one for ../calc.
calc/Makefile.coq: FLAGS = --rocq-package rocq-calc --legacy-support \
  --description "Tactics to write calculational proofs in Rocq"
calc_mathcomp/Makefile.coq: FLAGS = --rocq-package rocq-calc-mathcomp \
  --legacy-support -package rocq-calc \
  --description "Calculational proofs in Rocq: support for MathComp"
tests/Makefile.coq: FLAGS = -Q ../calc_mathcomp Calc --no-rocq-package-warning

$(DIRS:%=%/Makefile.coq): %/Makefile.coq: %/_RocqProject Makefile
	cd $* && $(RUN) rocq makefile $(FLAGS) $$(grep -v '\.\./' _RocqProject) -o Makefile.coq

install: install-calc install-calc_mathcomp

install-calc install-calc_mathcomp: install-%: %/Makefile.coq
	+@$(RUN) $(MAKE) -C $* -f Makefile.coq install

clean: $(DIRS:%=clean-%)

$(DIRS:%=clean-%): clean-%: %/Makefile.coq
	+@$(RUN) $(MAKE) -C $* -f Makefile.coq cleanall
	rm -f $*/Makefile.coq $*/Makefile.coq.conf

.PHONY: all $(DIRS) $(DIRS:%=build-%) install install-calc install-calc_mathcomp \
  clean $(DIRS:%=clean-%)
