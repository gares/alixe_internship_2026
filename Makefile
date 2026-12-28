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

# Only when building from the root: the opam packages use the installed files.
ifeq ($(filter build-%,$(MAKECMDGOALS)),)
build-calc_mathcomp: build-calc
build-tests: build-calc_mathcomp
endif

$(DIRS:%=build-%): build-%: %/Makefile.coq
	+@$(RUN) $(MAKE) -C $* -f Makefile.coq

$(DIRS:%=%/Makefile.coq): %/Makefile.coq: %/_RocqProject
	cd $* && $(RUN) rocq makefile -f _RocqProject -o Makefile.coq

install: install-calc install-calc_mathcomp

install-calc install-calc_mathcomp: install-%: %/Makefile.coq
	+@$(RUN) $(MAKE) -C $* -f Makefile.coq install

clean: $(DIRS:%=clean-%)

$(DIRS:%=clean-%): clean-%: %/Makefile.coq
	+@$(RUN) $(MAKE) -C $* -f Makefile.coq cleanall
	rm -f $*/Makefile.coq $*/Makefile.coq.conf

.PHONY: all $(DIRS) $(DIRS:%=build-%) install install-calc install-calc_mathcomp \
  clean $(DIRS:%=clean-%)
