# SPDX-License-Identifier: MIT
# MATH v1.6.0 — Atlas of Classification & Complexity Boundaries (Lean 4 + Ring-0 C17)

FLOW_DIR ?= ../FLOW
INFO_DIR ?= ../INFO
LEAN ?= $(shell command -v lean || echo $(HOME)/.elan/bin/lean)
LEANCHECKER ?= $(shell command -v leanchecker || echo $(HOME)/.elan/bin/leanchecker)
CC ?= clang
CLANG_TIDY ?= $(shell command -v clang-tidy || echo /opt/homebrew/opt/llvm/bin/clang-tidy)
CLANG_FORMAT ?= $(shell command -v clang-format || echo /opt/homebrew/opt/llvm/bin/clang-format)
PYTHON ?= python3
JOBS ?= 4

UNAME_S := $(shell uname -s)
FLOW_BUILD_LEAN := $(abspath $(FLOW_DIR))/build/lean
MATH_BUILD_LEAN := $(abspath build/lean)
LEAN_SEARCH := $(MATH_BUILD_LEAN):$(FLOW_BUILD_LEAN)

C17_COMMON_FLAGS := -std=c17 -O2 -Wall -Wextra -Wpedantic -Wconversion -Wundef \
	-Wmissing-prototypes -Werror -Iinclude -Ibuild \
	-isystem $(FLOW_DIR)/core -isystem $(FLOW_DIR)/sdk
C17_RING0_FLAGS := $(C17_COMMON_FLAGS) -ffreestanding -fno-builtin \
	-fno-stack-protector -fno-jump-tables -mgeneral-regs-only
C17_HOST_FLAGS := $(C17_COMMON_FLAGS)

SCHEMA_HDR := build/math_schema_abi.h
RING0_OBJ := build/math_ring0.o
MATH_BIN := build/math

OLEANS := \
	build/lean/Math/Ring0Core.olean \
	build/lean/Math/Algebra.olean \
	build/lean/Math/Lattice.olean \
	build/lean/Math/Homology.olean \
	build/lean/Math/Manifold.olean \
	build/lean/Math/Knot3D.olean \
	build/lean/Math/LieAlgebra.olean \
	build/lean/Math/Complexity.olean \
	build/lean/Math/ProofComplexity.olean \
	build/lean/Math/Combinatorics.olean \
[redacted historical line]
	build/lean/Math/ComplexityFrontiers.olean \
	build/lean/Math/MillenniumAndPrimes.olean \
	build/lean/Math/FiniteForm.olean \
	build/lean/Math/AdditiveSpectrum.olean \
	build/lean/Math/BooleanComplexity.olean \
	build/lean/Math/SboxComplexity.olean \
	build/lean/Math/ExtremalWitnesses.olean \
	build/lean/Math/RadoInfiniteCert.olean \
	build/lean/Math/FrontierWitnessCert.olean \
	build/lean/Math/Wave4RamseyCert.olean \
	build/lean/Math/RamseyR3333Cert.olean \
	build/lean/Math/Theory.olean \
	build/lean/Math.olean

C_SOURCES := src/math_ring0.c src/math_cli.c
C_HEADERS := include/math_core.h include/math_wire.h src/math_cert.h

.PHONY: all lean fast-lean fmt metal-search verify verify-all fast-verify test gate0 gate1 gate2 gate3 gate4 gate5 gate6 gate7 distill clean

all: lean $(RING0_OBJ) $(MATH_BIN)

lean: $(OLEANS) $(SCHEMA_HDR)

build/lean/Math/Ring0Core.olean: Math/Ring0Core.lean
	@mkdir -p build/lean/Math
	LEAN_PATH="$(LEAN_SEARCH)" $(LEAN) -DwarningAsError=true -R . -o $@ $<

build/lean/Math/Algebra.olean: Math/Algebra.lean
	@mkdir -p build/lean/Math
	LEAN_PATH="$(LEAN_SEARCH)" $(LEAN) -R . -o $@ $<

build/lean/Math/Lattice.olean: Math/Lattice.lean build/lean/Math/Algebra.olean
	@mkdir -p build/lean/Math
	LEAN_PATH="$(LEAN_SEARCH)" $(LEAN) -R . -o $@ $<

build/lean/Math/Homology.olean: Math/Homology.lean build/lean/Math/Algebra.olean
	@mkdir -p build/lean/Math
	LEAN_PATH="$(LEAN_SEARCH)" $(LEAN) -R . -o $@ $<

build/lean/Math/Manifold.olean: Math/Manifold.lean build/lean/Math/Lattice.olean build/lean/Math/Homology.olean
	@mkdir -p build/lean/Math
	LEAN_PATH="$(LEAN_SEARCH)" $(LEAN) -R . -o $@ $<

build/lean/Math/Knot3D.olean: Math/Knot3D.lean build/lean/Math/Algebra.olean
	@mkdir -p build/lean/Math
	LEAN_PATH="$(LEAN_SEARCH)" $(LEAN) -R . -o $@ $<

build/lean/Math/LieAlgebra.olean: Math/LieAlgebra.lean build/lean/Math/Lattice.olean build/lean/Math/Manifold.olean
	@mkdir -p build/lean/Math
	LEAN_PATH="$(LEAN_SEARCH)" $(LEAN) -R . -o $@ $<

build/lean/Math/Complexity.olean: Math/Complexity.lean build/lean/Math/Algebra.olean build/lean/Math/Lattice.olean build/lean/Math/Homology.olean build/lean/Math/Manifold.olean build/lean/Math/Knot3D.olean build/lean/Math/LieAlgebra.olean
	@mkdir -p build/lean/Math
	LEAN_PATH="$(LEAN_SEARCH)" $(LEAN) -R . -o $@ $<

build/lean/Math/ProofComplexity.olean: Math/ProofComplexity.lean build/lean/Math/Complexity.olean
	@mkdir -p build/lean/Math
	LEAN_PATH="$(LEAN_SEARCH)" $(LEAN) -R . -o $@ $<

build/lean/Math/Combinatorics.olean: Math/Combinatorics.lean build/lean/Math/ProofComplexity.olean
	@mkdir -p build/lean/Math
	LEAN_PATH="$(LEAN_SEARCH)" $(LEAN) -R . -o $@ $<

[redacted historical line]
	@mkdir -p build/lean/Math
	LEAN_PATH="$(LEAN_SEARCH)" $(LEAN) -R . -o $@ $<

[redacted historical line]
	@mkdir -p build/lean/Math
	LEAN_PATH="$(LEAN_SEARCH)" $(LEAN) -R . -o $@ $<

build/lean/Math/MillenniumAndPrimes.olean: Math/MillenniumAndPrimes.lean build/lean/Math/ComplexityFrontiers.olean
	@mkdir -p build/lean/Math
	LEAN_PATH="$(LEAN_SEARCH)" $(LEAN) -R . -o $@ $<

build/lean/Math/FiniteForm.olean: Math/FiniteForm.lean build/lean/Math/MillenniumAndPrimes.olean
	@mkdir -p build/lean/Math
	LEAN_PATH="$(LEAN_SEARCH)" $(LEAN) -R . -o $@ $<

build/lean/Math/AdditiveSpectrum.olean: Math/AdditiveSpectrum.lean build/lean/Math/MillenniumAndPrimes.olean
	@mkdir -p build/lean/Math
	LEAN_PATH="$(LEAN_SEARCH)" $(LEAN) -R . -o $@ $<

build/lean/Math/BooleanComplexity.olean: Math/BooleanComplexity.lean build/lean/Math/AdditiveSpectrum.olean
	@mkdir -p build/lean/Math
	LEAN_PATH="$(LEAN_SEARCH)" $(LEAN) -R . -o $@ $<

build/lean/Math/SboxComplexity.olean: Math/SboxComplexity.lean
	@mkdir -p build/lean/Math
	LEAN_PATH="$(LEAN_SEARCH)" $(LEAN) -R . -o $@ $<

build/lean/Math/ExtremalWitnesses.olean: Math/ExtremalWitnesses.lean
	@mkdir -p build/lean/Math
	LEAN_PATH="$(LEAN_SEARCH)" $(LEAN) -R . -o $@ $<

build/lean/Math/RadoInfiniteCert.olean: Math/RadoInfiniteCert.lean
	@mkdir -p build/lean/Math
	LEAN_PATH="$(LEAN_SEARCH)" $(LEAN) -DwarningAsError=true -R . -o $@ $<

build/lean/Math/FrontierWitnessCert.olean: Math/FrontierWitnessCert.lean
	@mkdir -p build/lean/Math
	LEAN_PATH="$(LEAN_SEARCH)" $(LEAN) -DwarningAsError=true -R . -o $@ $<

build/lean/Math/Wave4RamseyCert.olean: Math/Wave4RamseyCert.lean
	@mkdir -p build/lean/Math
	LEAN_PATH="$(LEAN_SEARCH)" $(LEAN) -DwarningAsError=true -R . -o $@ $<

build/lean/Math/RamseyR3333Cert.olean: Math/RamseyR3333Cert.lean build/lean/Math/Wave4RamseyCert.olean
	@mkdir -p build/lean/Math
	LEAN_PATH="$(LEAN_SEARCH)" $(LEAN) -DwarningAsError=true -R . -o $@ $<

build/lean/Math/Theory.olean: Math/Theory.lean build/lean/Math/Ring0Core.olean build/lean/Math/ProofComplexity.olean build/lean/Math/Combinatorics.olean build/lean/Math/MillenniumAndPrimes.olean build/lean/Math/FiniteForm.olean build/lean/Math/AdditiveSpectrum.olean build/lean/Math/BooleanComplexity.olean build/lean/Math/SboxComplexity.olean build/lean/Math/ExtremalWitnesses.olean build/lean/Math/RadoInfiniteCert.olean build/lean/Math/FrontierWitnessCert.olean build/lean/Math/Wave4RamseyCert.olean build/lean/Math/RamseyR3333Cert.olean
	@mkdir -p build/lean/Math
	LEAN_PATH="$(LEAN_SEARCH)" $(LEAN) -R . -o $@ $<

build/lean/Math.olean: Math.lean build/lean/Math/Theory.olean
	@mkdir -p build/lean
	LEAN_PATH="$(LEAN_SEARCH)" $(LEAN) -R . -o $@ $<

$(SCHEMA_HDR): Math.lean build/lean/Math.olean
	@mkdir -p build
	LEAN_PATH="$(LEAN_SEARCH)" $(LEAN) --run Math.lean emit-schema $@

$(RING0_OBJ): src/math_ring0.c include/math_core.h include/math_wire.h $(SCHEMA_HDR)
	@mkdir -p build
	$(CC) $(C17_RING0_FLAGS) -c src/math_ring0.c -o $@

$(MATH_BIN): src/math_cli.c src/math_cert.h $(RING0_OBJ)
	@mkdir -p build
	$(CC) $(C17_HOST_FLAGS) src/math_cli.c $(RING0_OBJ) -o $@

ifeq ($(UNAME_S),Darwin)
METAL_SEARCH_BIN := build/math_metal_search
$(METAL_SEARCH_BIN): src/math_metal_search.mm shaders/combinatorial_search.metal
	@mkdir -p build
	clang++ -std=c++17 -ObjC++ -O3 -Wall -Wextra -Werror -fobjc-arc -framework Metal -framework Foundation src/math_metal_search.mm -o $@

metal-search: $(METAL_SEARCH_BIN)
else
metal-search:
	@echo "[MATH-METAL] Skipping Metal search build on non-Darwin $(UNAME_S)"
endif

fmt:
	$(CLANG_FORMAT) -i $(C_HEADERS) $(C_SOURCES)

MATH_SUBMODS := \
	Ring0Core \
	Algebra \
	Lattice \
	Homology \
	Manifold \
	Knot3D \
	LieAlgebra \
	Complexity \
	ProofComplexity \
	Combinatorics \
[redacted historical line]
	ComplexityFrontiers \
	MillenniumAndPrimes \
	FiniteForm \
	AdditiveSpectrum \
	BooleanComplexity \
	SboxComplexity \
	ExtremalWitnesses \
	RadoInfiniteCert \
	FrontierWitnessCert \
	Wave4RamseyCert \
	RamseyR3333Cert \
	Theory
MATH_CHECKS := $(patsubst %,build/lean/Math/%.checked,$(MATH_SUBMODS)) build/lean/Math.checked
MATH_CHECK_MODS := $(patsubst %,Math.%,$(MATH_SUBMODS)) Math

build/lean/Math/%.checked: build/lean/Math/%.olean
	LEAN_PATH="$(LEAN_SEARCH)" $(LEANCHECKER) Math.$* && touch $@

build/lean/Math.checked: build/lean/Math.olean
	LEAN_PATH="$(LEAN_SEARCH)" $(LEANCHECKER) Math && touch $@

build/lean/Math.axioms.checked: $(MATH_CHECKS) $(SCHEMA_HDR)
	@$(PYTHON) -c 'import re, sys, pathlib; \
	bad = [str(p) for p in [*pathlib.Path("Math").glob("*.lean"), pathlib.Path("Math.lean")] if re.search(r"\b(sorry|axiom|sorryAx)\b", re.sub(r"/-.*?-/", " ", re.sub(r"--[^\n]*", " ", p.read_text(encoding="utf-8")), flags=re.S))]; \
	assert not bad, f"Forbidden sorry/axiom in {bad}"'
	LEAN_PATH="$(LEAN_SEARCH)" $(LEAN) --run Math.lean emit-schema build/math_schema_abi.check.h
	cmp -s $(SCHEMA_HDR) build/math_schema_abi.check.h
	@rm -f build/math_schema_abi.check.h
	@touch $@

fast-lean: build/lean/Math.axioms.checked
	@echo "[Gate 0 Incremental] PASS (0 sorry, 0 axioms, 24 modules leanchecked, schema bit-exact)"

gate0: lean
	@echo "[Gate 0] Lean 4 pure-Init 17-pillar tower, leanchecker & schema check"
	@$(PYTHON) -c 'import re, sys, pathlib; \
	bad = [str(p) for p in [*pathlib.Path("Math").glob("*.lean"), pathlib.Path("Math.lean")] if re.search(r"\b(sorry|axiom|sorryAx)\b", re.sub(r"/-.*?-/", " ", re.sub(r"--[^\n]*", " ", p.read_text(encoding="utf-8")), flags=re.S))]; \
	assert not bad, f"Forbidden sorry/axiom in {bad}"'
	@printf '%s\n' $(MATH_CHECK_MODS) | xargs -P $(JOBS) -I {} sh -c 'LEAN_PATH="$(LEAN_SEARCH)" "$(LEANCHECKER)" "$$1" || exit 255' _ {}
	LEAN_PATH="$(LEAN_SEARCH)" $(LEAN) --run Math.lean emit-schema build/math_schema_abi.check.h
	cmp -s $(SCHEMA_HDR) build/math_schema_abi.check.h
	@rm -f build/math_schema_abi.check.h
	@echo "[Gate 0] PASS (0 sorry, 0 axioms, 22 modules leanchecked, schema bit-exact)"

gate1: $(SCHEMA_HDR)
	@echo "[Gate 1] clang-format & clang-tidy static analysis"
	$(CLANG_FORMAT) --dry-run --Werror $(C_HEADERS) $(C_SOURCES)
	$(CLANG_TIDY) --warnings-as-errors='*' \
		--checks='-*,clang-analyzer-*,bugprone-*,-bugprone-easily-swappable-parameters,-clang-analyzer-security.insecureAPI.DeprecatedOrUnsafeBufferHandling' \
		$(C_SOURCES) -- $(C17_HOST_FLAGS)
	@echo "[Gate 1] PASS"

gate2: $(RING0_OBJ)
	@echo "[Gate 2] Ring-0 freestanding symbol & disassembly audit"
	@UNDEF=$$(nm -u $(RING0_OBJ) | tr -d '[:space:]'); \
	if [ -n "$$UNDEF" ]; then \
		echo "ERROR: Undefined symbols in $(RING0_OBJ):"; nm -u $(RING0_OBJ); exit 1; \
	fi
ifeq ($(UNAME_S),Darwin)
	@if otool -tv $(RING0_OBJ) | awk '/^[0-9a-f]+[[:space:]]/{ sub(/^[0-9a-f]+[[:space:]]+/, ""); print }' | \
		grep -E '(^|[[:space:]])(udiv|sdiv|fdiv|fmul|fadd|fsub|blr|br)([[:space:]]|$$)|__divti3|__udivti3|%?[xyz]mm[0-9]+|(^|[[:space:],])v[0-9]+\.'; then \
		echo "ERROR: Forbidden hardware/FP/branch instruction in Ring-0 object"; exit 1; \
	fi
else
	@if objdump -d --no-show-raw-insn $(RING0_OBJ) | awk '/^[[:space:]]*[0-9a-f]+:[[:space:]]+/{ sub(/^[[:space:]]*[0-9a-f]+:[[:space:]]+/, ""); sub(/<[^>]*>/, ""); print }' | \
		grep -E '(^|[[:space:]])(udiv|sdiv|fdiv|fmul|fadd|fsub|blr|br)([[:space:]]|$$)|__divti3|__udivti3|%?[xyz]mm[0-9]+|(^|[[:space:],])v[0-9]+\.'; then \
		echo "ERROR: Forbidden hardware/FP/branch instruction in Ring-0 object"; exit 1; \
	fi
endif
	@echo "[Gate 2] PASS (0 undefined symbols, 0 div/FP/SIMD/blr instructions)"

gate3: $(MATH_BIN)
	@echo "[Gate 3] Host C17 self-test suite (T1..T32)"
	./$(MATH_BIN) selftest

gate4: $(MATH_BIN)
	@echo "[Gate 4] Binary hygiene audit (zero leanshared, zero heap allocation)"
ifeq ($(UNAME_S),Darwin)
	@if otool -L $(MATH_BIN) | grep -E "leanshared|libLean"; then \
		echo "ERROR: leanshared linked into $(MATH_BIN)"; exit 1; \
	fi
	@if nm -u $(MATH_BIN) | grep -E '\b_?(malloc|free|calloc|realloc)$$'; then \
		echo "ERROR: Heap allocator imported by $(MATH_BIN)"; exit 1; \
	fi
else
	@if ldd $(MATH_BIN) | grep -E "leanshared|libLean"; then \
		echo "ERROR: leanshared linked into $(MATH_BIN)"; exit 1; \
	fi
	@if nm -u $(MATH_BIN) | grep -E '\b_?(malloc|free|calloc|realloc)(@|$$)'; then \
		echo "ERROR: Heap allocator imported by $(MATH_BIN)"; exit 1; \
	fi
endif
	@echo "[Gate 4] PASS"

gate5: $(MATH_BIN) lean
	@echo "[Gate 5] Independent Python exact oracle + 12x Lean certificate replay"
	$(PYTHON) oracles/verify_math_oracle.py

gate6: $(MATH_BIN) $(SCHEMA_HDR)
	@echo "[Gate 6] 50-mutant single-fault Ring-0 sabotage campaign"
	$(PYTHON) tools/math_sabotage_check.py

gate7: $(MATH_BIN)
	@echo "[Gate 7] Deterministic bit-exact replay audit"
	@mkdir -p build/replay1 build/replay2
	./$(MATH_BIN) selftest > build/replay1/selftest.txt
	./$(MATH_BIN) selftest > build/replay2/selftest.txt
	./$(MATH_BIN) classify-lattice --preset k3 --out-json build/replay1/k3.json >/dev/null
	./$(MATH_BIN) classify-lattice --preset k3 --out-json build/replay2/k3.json >/dev/null
	./$(MATH_BIN) classify-homology --preset rp2 --out-json build/replay1/rp2.json >/dev/null
	./$(MATH_BIN) classify-homology --preset rp2 --out-json build/replay2/rp2.json >/dev/null
	./$(MATH_BIN) classify-dim --dim 7 --pi1-trivial 1 --out-json build/replay1/dim7.json >/dev/null
	./$(MATH_BIN) classify-dim --dim 7 --pi1-trivial 1 --out-json build/replay2/dim7.json >/dev/null
	./$(MATH_BIN) classify-knot --preset trefoil --out-json build/replay1/trefoil.json >/dev/null
	./$(MATH_BIN) classify-knot --preset trefoil --out-json build/replay2/trefoil.json >/dev/null
	./$(MATH_BIN) classify-lie --type e8 --out-json build/replay1/e8lie.json >/dev/null
	./$(MATH_BIN) classify-lie --type e8 --out-json build/replay2/e8lie.json >/dev/null
	./$(MATH_BIN) compare-perm-det --preset j6 --out-json build/replay1/j6.json >/dev/null
	./$(MATH_BIN) compare-perm-det --preset j6 --out-json build/replay2/j6.json >/dev/null
[redacted historical line]
[redacted historical line]
	./$(MATH_BIN) check-nt --mode collatz --n 27 --out-json build/replay1/collatz.json >/dev/null
	./$(MATH_BIN) check-nt --mode collatz --n 27 --out-json build/replay2/collatz.json >/dev/null
	./$(MATH_BIN) classify-frontier --id 16 --out-json build/replay1/rh.json >/dev/null
	./$(MATH_BIN) classify-frontier --id 16 --out-json build/replay2/rh.json >/dev/null
	./$(MATH_BIN) check-walsh 0356 --out-json build/replay1/walsh.json >/dev/null
	./$(MATH_BIN) check-walsh 0356 --out-json build/replay2/walsh.json >/dev/null
	./$(MATH_BIN) check-bent6 --class c4 --out-json build/replay1/bent6.json >/dev/null
	./$(MATH_BIN) check-bent6 --class c4 --out-json build/replay2/bent6.json >/dev/null
	./$(MATH_BIN) check-u3-blindspot --pair 0 --out-json build/replay1/u3.json >/dev/null
	./$(MATH_BIN) check-u3-blindspot --pair 0 --out-json build/replay2/u3.json >/dev/null
	./$(MATH_BIN) check-capset --n 5 --out-json build/replay1/capset5.json >/dev/null
	./$(MATH_BIN) check-capset --n 5 --out-json build/replay2/capset5.json >/dev/null
	cmp -s build/replay1/selftest.txt build/replay2/selftest.txt
	cmp -s build/replay1/k3.json build/replay2/k3.json
	cmp -s build/replay1/rp2.json build/replay2/rp2.json
	cmp -s build/replay1/dim7.json build/replay2/dim7.json
	cmp -s build/replay1/trefoil.json build/replay2/trefoil.json
	cmp -s build/replay1/e8lie.json build/replay2/e8lie.json
	cmp -s build/replay1/j6.json build/replay2/j6.json
	cmp -s build/replay1/chacha.json build/replay2/chacha.json
	cmp -s build/replay1/collatz.json build/replay2/collatz.json
	cmp -s build/replay1/rh.json build/replay2/rh.json
	cmp -s build/replay1/walsh.json build/replay2/walsh.json
	cmp -s build/replay1/bent6.json build/replay2/bent6.json
	cmp -s build/replay1/u3.json build/replay2/u3.json
	cmp -s build/replay1/capset5.json build/replay2/capset5.json
	@echo "[Gate 7] PASS (bit-exact deterministic replay verified)"

verify-all: gate0 gate1 gate2 gate3 gate4 gate5 gate6 gate7
	@echo "[MATH] ALL 8 VERIFICATION GATES PASSED."

verify: verify-all

fast-verify: fast-lean test
	@echo "[MATH] INCREMENTAL FAST-VERIFY PASSED."

test: $(MATH_BIN) gate2 gate3 gate4
	$(CC) $(C17_RING0_FLAGS) -c tests/test_ring0_headers.c -o build/test_ring0_headers_r0.o
	cc -std=c17 -Wall -Wextra -Werror -Iinclude -isystem $(FLOW_DIR)/core -isystem $(FLOW_DIR)/sdk tests/test_ring0_headers.c -o build/test_ring0_headers
	./build/test_ring0_headers

distill: $(OLEANS)
	@echo "[INFO-Distill] Auditing dead fields, unused hypotheses, .infp v2 codec & isolated Challenge replay"
	$(PYTHON) experiments/math_mdl_distill.py

clean:
	rm -rf build

.PHONY: discover
discover:
	python3 ../Discover/tools/fleet_discover_pipeline.py --repo MATH
