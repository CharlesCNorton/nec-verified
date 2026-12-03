# Build, check and test nec.v with Rocq 9.0 and OCaml.
#
#   make        compile nec.v; any compiler output fails the build
#   make check  re-check the compiled library with rocqchk
#   make test   compile the extracted OCaml and run test/smoke.ml
#   make ci     all three

ROCQ ?= rocq
ROCQCHK ?= rocqchk
OCAMLC ?= ocamlc
OCAMLRUN ?= ocamlrun

.PHONY: all check test ci clean

all: nec.vo

# Compiling nec.v also writes the extraction, nec.ml and nec.mli.
nec.vo: nec.v
	$(ROCQ) compile -w -comment-terminator-in-string -Q . NEC nec.v > build.log 2>&1 || (cat build.log; exit 1)
	@if [ -s build.log ]; then cat build.log; exit 1; fi

# rocqchk re-checks every proof term with a separate kernel and prints the
# axioms of the checked context; the target fails if any is listed.
check: nec.vo
	$(ROCQCHK) -o -silent -Q . NEC NEC.nec > rocqchk.log 2>&1 || (cat rocqchk.log; exit 1)
	@cat rocqchk.log
	@grep -q "Axioms: <none>" rocqchk.log

test: nec.vo
	$(OCAMLC) -c nec.mli
	$(OCAMLC) -c nec.ml
	$(OCAMLC) -I . -o smoke.byte nec.cmo test/smoke.ml
	$(OCAMLRUN) smoke.byte

ci: all check test

clean:
	rm -f nec.vo nec.vok nec.vos nec.glob .nec.aux .lia.cache .nia.cache
	rm -f nec.ml nec.mli nec.cmi nec.cmo smoke.byte
	rm -f test/smoke.cmi test/smoke.cmo build.log rocqchk.log
