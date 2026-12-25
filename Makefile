# SPDX-License-Identifier: MIT
# MATH v1.7.0 — Atlas of Mathematical Classification & Combinatorics (Pure-Init Lean 4 + Ring-0 C17)

FLOW_DIR ?= ../FLOW
INFO_DIR ?= ../INFO
INFO_ROOT ?= $(INFO_DIR)
INFO_LIB ?= $(INFO_ROOT)/build/libinfo.a
CC ?= clang
CXX ?= clang++
AR ?= ar
CLANG_TIDY ?= $(shell command -v clang-tidy || echo /opt/homebrew/opt/llvm/bin/clang-tidy)
CLANG_FORMAT ?= $(shell command -v clang-format || echo /opt/homebrew/opt/llvm/bin/clang-format)
LEAN ?= $(shell command -v lean || echo $(HOME)/.elan/bin/lean)
AUDITOR ?= $(shell command -v auditor || echo $(HOME)/.local/bin/auditor)

UNAME_S := $(shell uname -s)

INC_COMMON := -Iinclude -isystem $(FLOW_DIR)/core -isystem $(FLOW_DIR)/sdk
C17_COMMON_FLAGS := -std=c17 -O2 -Wall -Wextra -Wpedantic -Wconversion -Wundef \
	-Wmissing-prototypes -Werror $(INC_COMMON)
C17_RING0_FLAGS := $(C17_COMMON_FLAGS) -ffreestanding -fno-builtin \
	-fno-stack-protector -fno-jump-tables -mgeneral-regs-only
C17_HOST_FLAGS := $(C17_COMMON_FLAGS)
C17_MATH_HOST_FLAGS := $(C17_HOST_FLAGS) -I$(INFO_ROOT)/include -I$(INFO_ROOT)/build

RING0_OBJ := build/math_ring0.o
HENSEL_RING0_OBJ := build/math_hensel_ring0.o
CEGAR_RING0_OBJ := build/math_cegar_ring0.o
HOST_LIB := build/libmath_host.a
HOST_TEST_BIN := build/test_math_host
RING0_HDR_TEST_BIN := build/test_ring0_headers
SOTA_FMM_TEST_BIN := build/test_sota_fmm_cert
SOTA_FMM_CERT_LEAN := build/SotaFmmCert.lean
SOS_TEST_BIN := build/test_math_sos_cert
SOS_CERT_LEAN := build/SosGeneratedCert.lean
MATH_BIN := build/math
SEARU_LIB ?= $(FLOW_DIR)/build/libsearu.a
DUAL_CEGAR_BIN := build/dual_sat_unsat_cegar

C_SOURCES := src/math_ring0.c src/math_cli.c src/math_hensel_ring0.c
C_HEADERS := include/math_core.h include/math_gram_walsh_ring0.h include/math_snf_ring0.h include/math_hensel_ring0.h src/math_cert.h
HOST_HEADERS := include/math_cegar_host.h include/math_cegar_io.h
HOST_SOURCES := src/math_cegar_host.c src/math_cegar_io.c

.PHONY: all fmt metal-search dual-cegar verify verify-all test gate1 gate2 gate3 gate4 gate7 host-audit host-test sota-fmm-test sos-cert-test lean-limit-cycle lean-sos audit clean

all: $(RING0_OBJ) $(HENSEL_RING0_OBJ) $(CEGAR_RING0_OBJ) $(MATH_BIN) $(HOST_LIB) $(SOS_TEST_BIN)

$(INFO_LIB):
	$(MAKE) -C $(INFO_ROOT) build/libinfo.a

$(RING0_OBJ): src/math_ring0.c include/math_core.h include/math_gram_walsh_ring0.h include/math_snf_ring0.h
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

$(RING0_HDR_TEST_BIN): tests/test_ring0_headers.c $(CEGAR_RING0_OBJ) include/math_cegar_ring0.h include/math_field_ring0.h include/math_polytope_ring0.h include/math_solver_ring0.h
	@mkdir -p build
	$(CC) $(C17_RING0_FLAGS) -c tests/test_ring0_headers.c -o build/test_headers_host.o
	$(CC) -std=c17 -Wall -Wextra -Werror $(INC_COMMON) tests/test_ring0_headers.c $(CEGAR_RING0_OBJ) -o $@

$(SOTA_FMM_TEST_BIN): tests/test_sota_fmm_cert.c
	@mkdir -p build
	$(CC) $(C17_HOST_FLAGS) tests/test_sota_fmm_cert.c -o $@

sota-fmm-test: $(SOTA_FMM_TEST_BIN)
	@echo "[SOTA-FMM] Verifying exact Z tensor schemes & emitting standalone pure-Init Lean 4 certificate..."
	./$(SOTA_FMM_TEST_BIN) --emit-lean $(SOTA_FMM_CERT_LEAN)
	$(LEAN) -DwarningAsError=true $(SOTA_FMM_CERT_LEAN)
	$(AUDITOR) bug --check-nsw --strict tests/test_sota_fmm_cert.c
	@echo "[SOTA-FMM] PASS (zero .olean, NSW-0 clean)"

$(SOS_TEST_BIN): tests/test_math_sos_cert.c include/math_sos_ring0.h
	@mkdir -p build
	$(CC) $(C17_HOST_FLAGS) tests/test_math_sos_cert.c -o $@

sos-cert-test: $(SOS_TEST_BIN)
	@echo "[MATH-SOS] Verifying Ring-0 Cholesky-SDD Gram verifier & emitting standalone pure-Init Lean 4 certificate..."
	./$(SOS_TEST_BIN) --emit-lean $(SOS_CERT_LEAN)
	$(LEAN) -DwarningAsError=true $(SOS_CERT_LEAN)
	$(AUDITOR) bug --check-nsw --strict -Iinclude tests/test_math_sos_cert.c
	@echo "[MATH-SOS] PASS (zero .olean, NSW-0 clean)"

lean-limit-cycle:
	@echo "[Lean] Checking pure-Init Math/GaussLimitCycle.lean (zero .olean)..."
	$(LEAN) -DwarningAsError=true Math/GaussLimitCycle.lean
	@echo "[Lean] PASS (Math/GaussLimitCycle.lean)"

lean-sos:
	@echo "[Lean] Checking pure-Init Math/SosPositivstellensatz.lean (zero .olean)..."
	$(LEAN) -DwarningAsError=true Math/SosPositivstellensatz.lean
	@echo "[Lean] PASS (Math/SosPositivstellensatz.lean)"

$(DUAL_CEGAR_BIN): tools/dual_sat_unsat_cegar.c $(CEGAR_RING0_OBJ) $(SEARU_LIB) include/math_cegar_ring0.h $(FLOW_DIR)/core/flow.h $(FLOW_DIR)/core/searu.h
	@mkdir -p build
	$(CC) $(C17_HOST_FLAGS) -DSEARU_EXPORT_RING0=1 -DSEARU_EXPORT_SOLVERS=1 tools/dual_sat_unsat_cegar.c $(CEGAR_RING0_OBJ) $(SEARU_LIB) -o $@

dual-cegar: $(DUAL_CEGAR_BIN)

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
	$(CLANG_FORMAT) -i $(C_HEADERS) $(C_SOURCES) $(HOST_HEADERS) $(HOST_SOURCES) include/math_sos_ring0.h $(wildcard tests/test_math_host.c) tests/test_sota_fmm_cert.c tests/test_math_sos_cert.c

gate1:
	@echo "[Gate 1] clang-format & clang-tidy static analysis"
	$(CLANG_FORMAT) --dry-run --Werror $(C_HEADERS) $(C_SOURCES) $(HOST_HEADERS) $(HOST_SOURCES) include/math_sos_ring0.h $(wildcard tests/test_math_host.c) tests/test_sota_fmm_cert.c tests/test_math_sos_cert.c
	$(CLANG_TIDY) --warnings-as-errors='*' \
		--checks='-*,clang-analyzer-*,bugprone-*,-bugprone-easily-swappable-parameters,-clang-analyzer-security.insecureAPI.DeprecatedOrUnsafeBufferHandling' \
		$(C_SOURCES) -- $(C17_HOST_FLAGS)
	$(CLANG_TIDY) --warnings-as-errors='*' \
		--checks='-*,clang-analyzer-*,bugprone-*,-bugprone-easily-swappable-parameters,-clang-analyzer-security.insecureAPI.DeprecatedOrUnsafeBufferHandling' \
		$(HOST_SOURCES) -- $(C17_MATH_HOST_FLAGS)
	@echo "[Gate 1] PASS"

gate2: $(RING0_OBJ) $(HENSEL_RING0_OBJ) $(CEGAR_RING0_OBJ)
	@echo "[Gate 2] Ring-0 freestanding symbol, disassembly & C++20 header audit"
	@for obj in $(RING0_OBJ) $(HENSEL_RING0_OBJ) $(CEGAR_RING0_OBJ); do \
		UNDEF=$$(nm -u $$obj | tr -d '[:space:]'); \
		if [ -n "$$UNDEF" ]; then \
			echo "ERROR: Undefined symbols in $$obj:"; nm -u $$obj; exit 1; \
		fi; \
	done
	$(AUDITOR) asm $(RING0_OBJ) $(HENSEL_RING0_OBJ) $(CEGAR_RING0_OBJ) --ring0-gate --strict
	$(AUDITOR) bug --check-nsw --strict -Iinclude -I$(FLOW_DIR)/core -I$(FLOW_DIR)/sdk src/math_ring0.c
	$(AUDITOR) bug --check-nsw --strict -Iinclude -I$(FLOW_DIR)/core -I$(FLOW_DIR)/sdk src/math_hensel_ring0.c
	$(AUDITOR) bug --check-nsw --strict -Iinclude -I$(FLOW_DIR)/core -I$(FLOW_DIR)/sdk src/math_cegar_ring0.c
	@for hdr in math_core.h math_hensel_ring0.h math_cegar_ring0.h math_polytope_ring0.h math_field_ring0.h math_solver_ring0.h math_sos_ring0.h; do \
		echo "#include \"$$hdr\"" | $(CXX) -std=c++20 -x c++ -fsyntax-only -Wall -Wextra -Werror $(INC_COMMON) - || exit 1; \
	done
	@echo "[Gate 2] PASS (0 undefined symbols, auditor asm --ring0-gate & NSW-0 clean, C++20 clean)"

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

host-audit: $(HOST_LIB) $(CEGAR_RING0_OBJ)
	@echo "[Host Audit] Auditing C++20 headers, NSW & Ring-0 Hensel gate..."
	@for hdr in math_hensel_ring0.h math_cegar_host.h math_cegar_io.h; do \
		echo "#include \"$$hdr\"" | $(CXX) -std=c++20 -x c++ -fsyntax-only -Wall -Wextra -Werror $(INC_COMMON) - || exit 1; \
	done
	$(AUDITOR) asm $(HENSEL_RING0_OBJ) --ring0-gate --strict
	$(AUDITOR) bug --check-nsw --strict -Iinclude -I$(FLOW_DIR)/core -I$(FLOW_DIR)/sdk src/math_hensel_ring0.c
	$(AUDITOR) bug --check-nsw --strict -Iinclude -I$(FLOW_DIR)/core -I$(FLOW_DIR)/sdk -I$(INFO_ROOT)/include -I$(INFO_ROOT)/build src/math_cegar_host.c
	$(AUDITOR) bug --check-nsw --strict -Iinclude -I$(FLOW_DIR)/core -I$(FLOW_DIR)/sdk -I$(INFO_ROOT)/include -I$(INFO_ROOT)/build src/math_cegar_io.c
	@echo "[Host Audit] PASS"

$(HOST_TEST_BIN): tests/test_math_host.c $(HOST_LIB) $(CEGAR_RING0_OBJ) $(INFO_LIB)
	@mkdir -p build
	$(CC) $(C17_MATH_HOST_FLAGS) $< $(HOST_LIB) $(CEGAR_RING0_OBJ) $(INFO_LIB) -o $@

host-test: host-audit $(HOST_TEST_BIN)
	@echo "[Host Test] Running libmath_host.a unit & integration tests..."
	./$(HOST_TEST_BIN)
	@echo "[Host Test] PASS"

test: $(MATH_BIN) gate2 gate3 gate4 $(RING0_HDR_TEST_BIN) host-test sota-fmm-test sos-cert-test lean-limit-cycle lean-sos
	./$(RING0_HDR_TEST_BIN)

audit:
	$(AUDITOR) scan -C . --bugs --strict

verify-all: gate1 gate2 gate3 gate4 gate7 test audit
	@echo "[MATH] ALL ZERO-PYTHON / ZERO-OLEAN VERIFICATION GATES PASSED."

verify: verify-all

clean:
	rm -rf build
