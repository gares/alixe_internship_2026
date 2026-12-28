# Thin wrapper: targets are forwarded to the makefile generated from _CoqProject.
#
# By default the rocq found in PATH is used. To select an opam switch, run
# "make SWITCH=name" or put "SWITCH = name" in Makefile.local (not versioned).
-include Makefile.local

RUN = $(if $(SWITCH),opam exec --switch=$(SWITCH) --set-switch --)

all: Makefile.coq
	+@$(RUN) $(MAKE) -f Makefile.coq all

clean: Makefile.coq
	+@$(RUN) $(MAKE) -f Makefile.coq cleanall
	rm -f Makefile.coq Makefile.coq.conf

Makefile.coq: _CoqProject
	$(RUN) rocq makefile -f _CoqProject -o Makefile.coq

%: Makefile.coq force
	+@$(RUN) $(MAKE) -f Makefile.coq $@

force: ;
_CoqProject Makefile Makefile.local: ;

.PHONY: all clean force
