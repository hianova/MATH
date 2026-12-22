# SPDX-License-Identifier: MIT
# MATH v1.6.0 — Atlas of Mathematical Classification & Combinatorics (Lean 4 + Ring-0 C17)

FLOW_DIR ?= ../FLOW
INFO_DIR ?= ../INFO
INFO_ROOT ?= $(INFO_DIR)
INFO_LIB ?= $(INFO_ROOT)/build/libinfo.a
LEAN ?= $(shell command -v lean || echo $(HOME)/.elan/bin/lean)
LEANCHECKER ?= $(shell command -v leanchecker || echo $(HOME)/.elan/bin/leanchecker)
CC ?= clang
CXX ?= clang++
AR ?= ar
CLANG_TIDY ?= $(shell command -v clang-tidy || echo /opt/homebrew/opt/llvm/bin/clang-tidy)
CLANG_FORMAT ?= $(shell command -v clang-format || echo /opt/homebrew/opt/llvm/bin/clang-format)
PYTHON ?= python3
AUDITOR ?= $(shell command -v auditor || echo $(HOME)/.local/bin/auditor)
JOBS ?= 4

UNAME_S := $(shell uname -s)
FLOW_BUILD_LEAN := $(abspath $(FLOW_DIR))/build/lean
MATH_BUILD_LEAN := $(abspath build/lean)
LEAN_SEARCH := $(MATH_BUILD_LEAN):$(FLOW_BUILD_LEAN)

INC_COMMON := -Iinclude -Ibuild -isystem $(FLOW_DIR)/core -isystem $(FLOW_DIR)/sdk
C17_COMMON_FLAGS := -std=c17 -O2 -Wall -Wextra -Wpedantic -Wconversion -Wundef \
	-Wmissing-prototypes -Werror $(INC_COMMON)
C17_RING0_FLAGS := $(C17_COMMON_FLAGS) -ffreestanding -fno-builtin \
	-fno-stack-protector -fno-jump-tables -mgeneral-regs-only
C17_HOST_FLAGS := $(C17_COMMON_FLAGS)
C17_MATH_HOST_FLAGS := $(C17_HOST_FLAGS) -I$(INFO_ROOT)/include -I$(INFO_ROOT)/build

SCHEMA_HDR := build/math_schema_abi.h
RING0_OBJ := build/math_ring0.o
HENSEL_RING0_OBJ := build/math_hensel_ring0.o
CEGAR_RING0_OBJ := build/math_cegar_ring0.o
HOST_LIB := build/libmath_host.a
HOST_TEST_BIN := build/test_math_host
MATH_BIN := build/math

OLEANS := \
	build/lean/Math/Ring0Core.olean \
	build/lean/Math/TensorGeometry.olean \
	build/lean/Math/Algebra.olean \
	build/lean/Math/Lattice.olean \
	build/lean/Math/Homology.olean \
	build/lean/Math/Manifold.olean \
	build/lean/Math/Knot3D.olean \
	build/lean/Math/LieAlgebra.olean \
	build/lean/Math/Combinatorics.olean \
	build/lean/Math/MillenniumAndPrimes.olean \
	build/lean/Math/FiniteForm.olean \
	build/lean/Math/AdditiveSpectrum.olean \
	build/lean/Math/ExtremalWitnesses.olean \
	build/lean/Math/RadoInfiniteCert.olean \
	build/lean/Math/FrontierWitnessCert.olean \
	build/lean/Math/Wave4RamseyCert.olean \
	build/lean/Math/RamseyR3333Cert.olean \
	build/lean/Math/Hensel2Adic.olean \
	build/lean/Math/Theory.olean \
	build/lean/Math.olean

C_SOURCES := src/math_ring0.c src/math_cli.c src/math_hensel_ring0.c
C_HEADERS := include/math_core.h include/math_gram_walsh_ring0.h include/math_snf_ring0.h include/math_wire.h include/math_hensel_ring0.h src/math_cert.h
HOST_HEADERS := include/math_cegar_host.h include/math_cegar_io.h
HOST_SOURCES := src/math_cegar_host.c src/math_cegar_io.c

.PHONY: all lean fast-lean fmt metal-search verify verify-all fast-verify test gate0 gate1 gate2 gate3 gate4 gate5 gate7 gate-hensel-lean host-audit host-test distill clean

all: lean $(RING0_OBJ) $(HENSEL_RING0_OBJ) $(MATH_BIN) $(HOST_LIB)

lean: $(OLEANS) $(SCHEMA_HDR)

build/lean/Math/Ring0Core.olean: Math/Ring0Core.lean
	@mkdir -p build/lean/Math
	LEAN_PATH="$(LEAN_SEARCH)" $(LEAN) -DwarningAsError=true -R . -o $@ $<

build/lean/Math/TensorGeometry.olean: Math/TensorGeometry.lean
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

build/lean/Math/Combinatorics.olean: Math/Combinatorics.lean build/lean/Math/Algebra.olean
	@mkdir -p build/lean/Math
	LEAN_PATH="$(LEAN_SEARCH)" $(LEAN) -R . -o $@ $<

build/lean/Math/MillenniumAndPrimes.olean: Math/MillenniumAndPrimes.lean build/lean/Math/Combinatorics.olean
	@mkdir -p build/lean/Math
	LEAN_PATH="$(LEAN_SEARCH)" $(LEAN) -R . -o $@ $<

build/lean/Math/FiniteForm.olean: Math/FiniteForm.lean build/lean/Math/LieAlgebra.olean build/lean/Math/Knot3D.olean build/lean/Math/MillenniumAndPrimes.olean
	@mkdir -p build/lean/Math
	LEAN_PATH="$(LEAN_SEARCH)" $(LEAN) -R . -o $@ $<

build/lean/Math/AdditiveSpectrum.olean: Math/AdditiveSpectrum.lean build/lean/Math/LieAlgebra.olean build/lean/Math/Knot3D.olean build/lean/Math/MillenniumAndPrimes.olean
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

build/lean/Math/Hensel2Adic.olean: Math/Hensel2Adic.lean
	@mkdir -p build/lean/Math
	LEAN_PATH="$(LEAN_SEARCH)" $(LEAN) -DwarningAsError=true -R . -o $@ $<

build/lean/Math/Theory.olean: Math/Theory.lean build/lean/Math/Ring0Core.olean build/lean/Math/TensorGeometry.olean build/lean/Math/Combinatorics.olean build/lean/Math/MillenniumAndPrimes.olean build/lean/Math/FiniteForm.olean build/lean/Math/AdditiveSpectrum.olean build/lean/Math/ExtremalWitnesses.olean build/lean/Math/RadoInfiniteCert.olean build/lean/Math/FrontierWitnessCert.olean build/lean/Math/Wave4RamseyCert.olean build/lean/Math/RamseyR3333Cert.olean
	@mkdir -p build/lean/Math
	LEAN_PATH="$(LEAN_SEARCH)" $(LEAN) -R . -o $@ $<

build/lean/Math.olean: Math.lean build/lean/Math/Theory.olean
	@mkdir -p build/lean
	LEAN_PATH="$(LEAN_SEARCH)" $(LEAN) -R . -o $@ $<

$(SCHEMA_HDR): Math.lean build/lean/Math.olean
	@mkdir -p build
	LEAN_PATH="$(LEAN_SEARCH)" $(LEAN) --run Math.lean emit-schema $@

$(RING0_OBJ): src/math_ring0.c include/math_core.h include/math_gram_walsh_ring0.h include/math_snf_ring0.h include/math_wire.h $(SCHEMA_HDR)
	@mkdir -p build
	$(CC) $(C17_RING0_FLAGS) -c src/math_ring0.c -o $@

$(HENSEL_RING0_OBJ): src/math_hensel_ring0.c include/math_hensel_ring0.h
	@mkdir -p build
	$(CC) $(C17_RING0_FLAGS) -c src/math_hensel_ring0.c -o $@

$(CEGAR_RING0_OBJ): src/math_cegar_ring0.c include/math_cegar_ring0.h
	@mkdir -p build
	$(CC) $(C17_RING0_FLAGS) -c src/math_cegar_ring0.c -o $@

build/math_cegar_host.o: src/math_cegar_host.c include/math_cegar_host.h include/math_cegar_ring0.h include/math_hensel_ring0.h $(FLOW_DIR)/sdk/flow_obs_guard_ring0.h $(INFO_ROOT)/include/info.h
	@mkdir -p build
	$(CC) $(C17_MATH_HOST_FLAGS) -c src/math_cegar_host.c -o $@

build/math_cegar_io.o: src/math_cegar_io.c include/math_cegar_io.h include/math_cegar_host.h include/math_cegar_ring0.h $(FLOW_DIR)/sdk/flow_obs_guard_ring0.h $(FLOW_DIR)/sdk/flow_prim.h
	@mkdir -p build
	$(CC) $(C17_HOST_FLAGS) -c src/math_cegar_io.c -o $@

$(HOST_LIB): $(HENSEL_RING0_OBJ) build/math_cegar_host.o build/math_cegar_io.o
	$(AR) rcs $@ $^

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
	$(CLANG_FORMAT) -i $(C_HEADERS) $(C_SOURCES) $(HOST_HEADERS) $(HOST_SOURCES) $(wildcard tests/test_math_host.c)

MATH_SUBMODS := \
	Ring0Core \
	TensorGeometry \
	Algebra \
	Lattice \
	Homology \
	Manifold \
	Knot3D \
	LieAlgebra \
	Combinatorics \
	MillenniumAndPrimes \
	FiniteForm \
	AdditiveSpectrum \
	ExtremalWitnesses \
	RadoInfiniteCert \
	FrontierWitnessCert \
	Wave4RamseyCert \
	RamseyR3333Cert \
	Theory
MATH_CHECKS := $(patsubst %,build/lean/Math/%.checked,$(MATH_SUBMODS)) build/lean/Math.checked
MATH_CHECK_MODS := $(patsubst %,Math.%,$(MATH_SUBMODS)) Math

build/lean/Math/%.checked: build/lean/Math/%.olean
	PATH="$(dir $(LEAN)):$$PATH" LEAN_PATH="$(LEAN_SEARCH)" $(LEANCHECKER) Math.$* && touch $@

build/lean/Math.checked: build/lean/Math.olean
	PATH="$(dir $(LEAN)):$$PATH" LEAN_PATH="$(LEAN_SEARCH)" $(LEANCHECKER) Math && touch $@

gate-hensel-lean: build/lean/Math/Hensel2Adic.olean
	@echo "[Gate Hensel2Adic] Checking Math.Hensel2Adic via leanchecker and axiom audit..."
	@$(PYTHON) -c 'import re, pathlib; p = pathlib.Path("Math/Hensel2Adic.lean"); s = re.sub(r"/-.*?-/", " ", re.sub(r"--[^\n]*", " ", p.read_text(encoding="utf-8")), flags=re.S); assert not re.search(r"\b(sorry|axiom|sorryAx)\b", s), "Forbidden sorry/axiom in Math/Hensel2Adic.lean"; thms = [f"#print axioms Math.Hensel2Adic.{n}" for n in re.findall(r"^theorem\s+(\S+)", p.read_text(encoding="utf-8"), re.M)]; assert len(thms) == 17, f"Expected 17 public theorems, got {len(thms)}"; pathlib.Path("build/hensel_axioms.in").write_text("import Math.Hensel2Adic\n" + "\n".join(thms) + "\n", encoding="utf-8")'
	@PATH="$(dir $(LEAN)):$$PATH" LEAN_PATH="$(LEAN_SEARCH)" $(LEANCHECKER) Math.Hensel2Adic
	@LEAN_PATH="$(LEAN_SEARCH)" $(LEAN) --stdin < build/hensel_axioms.in > build/hensel_axioms.txt
	@if grep -q 'sorryAx' build/hensel_axioms.txt; then echo "ERROR: sorryAx detected"; exit 1; fi
	@if grep -q 'Lean\.ofReduceBool' build/hensel_axioms.txt; then echo "ERROR: Lean.ofReduceBool detected"; exit 1; fi
	@echo "[Gate Hensel2Adic] PASS (Math.Hensel2Adic 27 theorems [17 public, 10 private], 0 sorryAx, 0 ofReduceBool)"

build/lean/Math.axioms.checked: $(MATH_CHECKS) $(SCHEMA_HDR)
	@$(PYTHON) -c 'import re, sys, pathlib; \
	bad = [str(p) for p in [*pathlib.Path("Math").glob("*.lean"), pathlib.Path("Math.lean")] if re.search(r"\b(sorry|axiom|sorryAx)\b", re.sub(r"/-.*?-/", " ", re.sub(r"--[^\n]*", " ", p.read_text(encoding="utf-8")), flags=re.S))]; \
	assert not bad, f"Forbidden sorry/axiom in {bad}"'
	LEAN_PATH="$(LEAN_SEARCH)" $(LEAN) --run Math.lean emit-schema build/math_schema_abi.check.h
	cmp -s $(SCHEMA_HDR) build/math_schema_abi.check.h
	@rm -f build/math_schema_abi.check.h
	@touch $@

fast-lean: build/lean/Math.axioms.checked gate-hensel-lean
	@echo "[Gate 0 Incremental] PASS (0 sorry, 0 axioms, 19 modules + Hensel2Adic leanchecked, schema bit-exact)"

gate0: lean gate-hensel-lean
	@echo "[Gate 0] Lean 4 pure-Init 12-pillar tower, leanchecker & schema check"
	@$(PYTHON) -c 'import re, sys, pathlib; \
	bad = [str(p) for p in [*pathlib.Path("Math").glob("*.lean"), pathlib.Path("Math.lean")] if re.search(r"\b(sorry|axiom|sorryAx)\b", re.sub(r"/-.*?-/", " ", re.sub(r"--[^\n]*", " ", p.read_text(encoding="utf-8")), flags=re.S))]; \
	assert not bad, f"Forbidden sorry/axiom in {bad}"'
	@printf '%s\n' $(MATH_CHECK_MODS) | xargs -P $(JOBS) -I {} sh -c 'PATH="$(dir $(LEAN)):$$PATH" LEAN_PATH="$(LEAN_SEARCH)" "$(LEANCHECKER)" "$$1" || exit 255' _ {}
	LEAN_PATH="$(LEAN_SEARCH)" $(LEAN) --run Math.lean emit-schema build/math_schema_abi.check.h
	cmp -s $(SCHEMA_HDR) build/math_schema_abi.check.h
	@rm -f build/math_schema_abi.check.h
	@echo "[Gate 0] PASS (0 sorry, 0 axioms, 19 modules + Hensel2Adic leanchecked, schema bit-exact)"

gate1: $(SCHEMA_HDR)
	@echo "[Gate 1] clang-format & clang-tidy static analysis"
	$(CLANG_FORMAT) --dry-run --Werror $(C_HEADERS) $(C_SOURCES) $(HOST_HEADERS) $(HOST_SOURCES) $(wildcard tests/test_math_host.c)
	$(CLANG_TIDY) --warnings-as-errors='*' \
		--checks='-*,clang-analyzer-*,bugprone-*,-bugprone-easily-swappable-parameters,-clang-analyzer-security.insecureAPI.DeprecatedOrUnsafeBufferHandling' \
		$(C_SOURCES) -- $(C17_HOST_FLAGS)
	$(CLANG_TIDY) --warnings-as-errors='*' \
		--checks='-*,clang-analyzer-*,bugprone-*,-bugprone-easily-swappable-parameters,-clang-analyzer-security.insecureAPI.DeprecatedOrUnsafeBufferHandling' \
		$(HOST_SOURCES) -- $(C17_MATH_HOST_FLAGS)
	@echo "[Gate 1] PASS"

gate2: $(RING0_OBJ) $(HENSEL_RING0_OBJ)
	@echo "[Gate 2] Ring-0 freestanding symbol & disassembly audit"
	@for obj in $(RING0_OBJ) $(HENSEL_RING0_OBJ); do \
		UNDEF=$$(nm -u $$obj | tr -d '[:space:]'); \
		if [ -n "$$UNDEF" ]; then \
			echo "ERROR: Undefined symbols in $$obj:"; nm -u $$obj; exit 1; \
		fi; \
	done
ifeq ($(UNAME_S),Darwin)
	@for obj in $(RING0_OBJ) $(HENSEL_RING0_OBJ); do \
		if otool -tv $$obj | awk '/^[0-9a-f]+[[:space:]]/{ sub(/^[0-9a-f]+[[:space:]]+/, ""); print }' | \
			grep -E '(^|[[:space:]])(udiv|sdiv|fdiv|fmul|fadd|fsub|blr|br)([[:space:]]|$$)|__divti3|__udivti3|%?[xyz]mm[0-9]+|(^|[[:space:],])v[0-9]+\.'; then \
			echo "ERROR: Forbidden hardware/FP/branch instruction in $$obj"; exit 1; \
		fi; \
	done
else
	@for obj in $(RING0_OBJ) $(HENSEL_RING0_OBJ); do \
		if objdump -d --no-show-raw-insn $$obj | awk '/^[[:space:]]*[0-9a-f]+:[[:space:]]+/{ sub(/^[[:space:]]*[0-9a-f]+:[[:space:]]+/, ""); sub(/<[^>]*>/, ""); print }' | \
			grep -E '(^|[[:space:]])(udiv|sdiv|fdiv|fmul|fadd|fsub|blr|br)([[:space:]]|$$)|__divti3|__udivti3|%?[xyz]mm[0-9]+|(^|[[:space:],])v[0-9]+\.'; then \
			echo "ERROR: Forbidden hardware/FP/branch instruction in $$obj"; exit 1; \
		fi; \
	done
endif
	$(AUDITOR) asm $(HENSEL_RING0_OBJ) --ring0-gate --strict
	@echo "[Gate 2] PASS (0 undefined symbols, 0 div/FP/SIMD/blr instructions)"

gate3: $(MATH_BIN)
	@echo "[Gate 3] Host C17 self-test suite (fails=0)"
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
	@echo "[Gate 5] Independent Python exact oracle + 9x Lean certificate replay"
	PATH="$(dir $(LEAN)):$$PATH" LEAN="$(LEAN)" LEANCHECKER="$(LEANCHECKER)" $(PYTHON) oracles/verify_math_oracle.py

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
	./$(MATH_BIN) check-nt --mode collatz --n 27 --out-json build/replay1/collatz.json >/dev/null
	./$(MATH_BIN) check-nt --mode collatz --n 27 --out-json build/replay2/collatz.json >/dev/null
	./$(MATH_BIN) classify-frontier --id 0 --out-json build/replay1/rh.json >/dev/null
	./$(MATH_BIN) classify-frontier --id 0 --out-json build/replay2/rh.json >/dev/null
	./$(MATH_BIN) check-walsh 0356 --out-json build/replay1/walsh.json >/dev/null
	./$(MATH_BIN) check-walsh 0356 --out-json build/replay2/walsh.json >/dev/null
	./$(MATH_BIN) check-capset --n 5 --out-json build/replay1/capset5.json >/dev/null
	./$(MATH_BIN) check-capset --n 5 --out-json build/replay2/capset5.json >/dev/null
	cmp -s build/replay1/selftest.txt build/replay2/selftest.txt
	cmp -s build/replay1/k3.json build/replay2/k3.json
	cmp -s build/replay1/rp2.json build/replay2/rp2.json
	cmp -s build/replay1/dim7.json build/replay2/dim7.json
	cmp -s build/replay1/trefoil.json build/replay2/trefoil.json
	cmp -s build/replay1/e8lie.json build/replay2/e8lie.json
	cmp -s build/replay1/j6.json build/replay2/j6.json
	cmp -s build/replay1/collatz.json build/replay2/collatz.json
	cmp -s build/replay1/rh.json build/replay2/rh.json
	cmp -s build/replay1/walsh.json build/replay2/walsh.json
	cmp -s build/replay1/capset5.json build/replay2/capset5.json
	@echo "[Gate 7] PASS (bit-exact deterministic replay verified)"

verify-all: gate0 gate1 gate2 gate3 gate4 gate5 gate7
	@echo "[MATH] ALL 7 VERIFICATION GATES PASSED."

verify: verify-all

fast-verify: fast-lean test
	@echo "[MATH] INCREMENTAL FAST-VERIFY PASSED."

test: $(MATH_BIN) gate2 gate3 gate4 $(CEGAR_RING0_OBJ)
	$(AUDITOR) asm $(CEGAR_RING0_OBJ) --ring0-gate --strict
	$(AUDITOR) bug --check-nsw --strict src/math_cegar_ring0.c
	$(CC) $(C17_RING0_FLAGS) -c tests/test_ring0_headers.c -o build/test_headers_host.o
	cc -std=c17 -Wall -Wextra -Werror -Iinclude -isystem $(FLOW_DIR)/core -isystem $(FLOW_DIR)/sdk tests/test_ring0_headers.c $(CEGAR_RING0_OBJ) -o build/test_ring0_headers
	./build/test_ring0_headers
	$(PYTHON) tools/cegar_boundary_probe.py --selftest

host-audit: $(HOST_LIB) $(CEGAR_RING0_OBJ) gate-hensel-lean
	@echo "[Host Audit] Auditing C++20 headers, NSW & Ring-0 Hensel gate..."
	@for hdr in math_hensel_ring0.h math_cegar_host.h math_cegar_io.h; do \
		echo "#include \"$$hdr\"" | $(CXX) -std=c++20 -x c++ -fsyntax-only -Wall -Wextra -Werror $(INC_COMMON) - || exit 1; \
	done
	$(AUDITOR) asm $(HENSEL_RING0_OBJ) --ring0-gate --strict
	$(AUDITOR) bug --check-nsw --strict src/math_hensel_ring0.c
	$(AUDITOR) bug --check-nsw --strict -Iinclude -Ibuild -I$(FLOW_DIR)/core -I$(FLOW_DIR)/sdk -I$(INFO_ROOT)/include -I$(INFO_ROOT)/build src/math_cegar_host.c
	$(AUDITOR) bug --check-nsw --strict -Iinclude -Ibuild -I$(FLOW_DIR)/core -I$(FLOW_DIR)/sdk -I$(INFO_ROOT)/include -I$(INFO_ROOT)/build src/math_cegar_io.c
	@echo "[Host Audit] PASS"

$(HOST_TEST_BIN): tests/test_math_host.c $(HOST_LIB) $(CEGAR_RING0_OBJ) $(INFO_LIB)
	@mkdir -p build
	$(CC) $(C17_MATH_HOST_FLAGS) $< $(HOST_LIB) $(CEGAR_RING0_OBJ) $(INFO_LIB) -o $@

host-test: host-audit $(HOST_TEST_BIN)
	@echo "[Host Test] Running libmath_host.a unit & integration tests..."
	./$(HOST_TEST_BIN)
	@echo "[Host Test] PASS"

distill: $(OLEANS)
	@echo "[INFO-Distill] Auditing dead fields, unused hypotheses, .infp v2 codec & isolated Challenge replay"
	$(PYTHON) experiments/math_mdl_distill.py

clean:
	rm -rf build

.PHONY: discover
discover:
	python3 ../Discover/tools/fleet_discover_pipeline.py --repo MATH
