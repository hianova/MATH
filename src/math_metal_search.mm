#import <Foundation/Foundation.h>
#import <Metal/Metal.h>

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <limits>
#include <string>
#include <vector>

namespace {

constexpr uint32_t kWsStride = 128;
constexpr uint32_t kGraphRowStride = 64;
constexpr uint32_t kRam4Stride = 256;
constexpr uint32_t kS6Stride = 640;

uint32_t cpu_weak_schur_conflicts(const uint8_t *c, uint32_t n) {
    uint32_t conflicts = 0;
    for (uint32_t a = 1; a <= n; ++a) {
        const uint8_t ca = c[a];
        const uint32_t bmax = n - a;
        for (uint32_t b = a + 1; b <= bmax; ++b) {
            if (c[b] == ca && c[a + b] == ca) {
                ++conflicts;
            }
        }
    }
    return conflicts;
}

uint64_t cpu_tail_mask_gt(uint32_t idx, uint64_t valid_mask) {
    if (idx >= 63u) {
        return 0ULL;
    }
    return valid_mask & ((~0ULL) << (idx + 1u));
}

uint32_t cpu_ramsey_4color_triangles(const uint64_t *adj, uint32_t n) {
    const uint64_t valid_mask = (n >= 64u) ? (~0ULL) : ((1ULL << n) - 1ULL);
    uint32_t total = 0;
    for (uint32_t c = 0; c < 4u; ++c) {
        const uint64_t *rows = adj + (size_t)c * 64u;
        for (uint32_t u = 0; u < n; ++u) {
            uint64_t edges = rows[u] & cpu_tail_mask_gt(u, valid_mask);
            while (edges != 0ULL) {
                uint32_t v = static_cast<uint32_t>(__builtin_ctzll(edges));
                edges &= (edges - 1ULL);
                total += static_cast<uint32_t>(
                    __builtin_popcountll(rows[u] & rows[v] & cpu_tail_mask_gt(v, valid_mask)));
            }
        }
    }
    return total;
}

uint32_t cpu_schur_6color_conflicts(const uint8_t *c, uint32_t n) {
    uint32_t conflicts = 0;
    for (uint32_t a = 1; a <= n; ++a) {
        const uint8_t ca = c[a];
        const uint32_t bmax = n - a;
        for (uint32_t b = a; b <= bmax; ++b) {
            if (c[b] == ca && c[a + b] == ca) {
                ++conflicts;
            }
        }
    }
    return conflicts;
}

uint32_t cpu_ramsey_cliques(const uint64_t *rows, uint32_t n, uint32_t clique_k) {
    const uint64_t valid_mask = (n >= 64u) ? (~0ULL) : ((1ULL << n) - 1ULL);
    uint32_t total = 0;
    for (uint32_t i = 0; i < n; ++i) {
        const uint64_t tail_i = cpu_tail_mask_gt(i, valid_mask);
        const uint64_t red_i = rows[i] & tail_i;
        const uint64_t blue_i = ((~rows[i]) & tail_i) & ~(1ULL << i);

        for (uint32_t j = i + 1; j < n; ++j) {
            if ((red_i >> j) & 1ULL) {
                const uint64_t common = (red_i & rows[j]) & cpu_tail_mask_gt(j, valid_mask);
                if (clique_k == 3u) {
                    total += static_cast<uint32_t>(__builtin_popcountll(common));
                } else {
                    for (uint32_t k = j + 1; k < n; ++k) {
                        if ((common >> k) & 1ULL) {
                            const uint64_t last = common & rows[k] & cpu_tail_mask_gt(k, valid_mask);
                            total += static_cast<uint32_t>(__builtin_popcountll(last));
                        }
                    }
                }
            }
            if ((blue_i >> j) & 1ULL) {
                const uint64_t nbr_b_j = (~rows[j]) & valid_mask & ~(1ULL << j);
                const uint64_t common = (blue_i & nbr_b_j) & cpu_tail_mask_gt(j, valid_mask);
                if (clique_k == 3u) {
                    total += static_cast<uint32_t>(__builtin_popcountll(common));
                } else {
                    for (uint32_t k = j + 1; k < n; ++k) {
                        if ((common >> k) & 1ULL) {
                            const uint64_t nbr_b_k = (~rows[k]) & valid_mask & ~(1ULL << k);
                            const uint64_t last = common & nbr_b_k & cpu_tail_mask_gt(k, valid_mask);
                            total += static_cast<uint32_t>(__builtin_popcountll(last));
                        }
                    }
                }
            }
        }
    }
    return total;
}

uint64_t splitmix64(uint64_t &state) {
    state += 0x9E3779B97F4A7C15ULL;
    uint64_t z = state;
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}

struct MetalCtx {
    id<MTLDevice> device = nil;
    id<MTLCommandQueue> queue = nil;
    id<MTLComputePipelineState> ws_pso = nil;
    id<MTLComputePipelineState> ramsey_pso = nil;
    id<MTLComputePipelineState> ws_island_pso = nil;
    id<MTLComputePipelineState> ram4_island_pso = nil;
    id<MTLComputePipelineState> s6_island_pso = nil;
    std::string device_name;
};

bool load_shader_source(const char *argv0, NSString * __autoreleasing *out_src) {
    std::vector<std::string> candidates = {
        "shaders/combinatorial_search.metal",
        "/path/to/user/Documents/nature/MATH/shaders/combinatorial_search.metal",
    };
    if (argv0 != nullptr) {
        std::string p(argv0);
        auto pos = p.rfind('/');
        if (pos != std::string::npos) {
            std::string dir = p.substr(0, pos);
            candidates.insert(candidates.begin(), dir + "/../shaders/combinatorial_search.metal");
        }
    }
    NSFileManager *fm = [NSFileManager defaultManager];
    for (const auto &cand : candidates) {
        NSString *nsPath = [NSString stringWithUTF8String:cand.c_str()];
        if (nsPath != nil && [fm isReadableFileAtPath:nsPath]) {
            NSError *err = nil;
            NSString *src = [NSString stringWithContentsOfFile:nsPath
                                                      encoding:NSUTF8StringEncoding
                                                         error:&err];
            if (src != nil) {
                *out_src = src;
                return true;
            }
        }
    }
    return false;
}

bool init_metal(const char *argv0, MetalCtx &ctx) {
    ctx.device = MTLCreateSystemDefaultDevice();
    if (ctx.device == nil) {
        std::fprintf(stderr, "[MATH-METAL ERROR] MTLCreateSystemDefaultDevice() returned nil\n");
        return false;
    }
    ctx.device_name = std::string([[ctx.device name] UTF8String]);
    ctx.queue = [ctx.device newCommandQueue];
    if (ctx.queue == nil) {
        std::fprintf(stderr, "[MATH-METAL ERROR] Failed to create MTLCommandQueue\n");
        return false;
    }

    NSString *src = nil;
    if (!load_shader_source(argv0, &src)) {
        std::fprintf(stderr, "[MATH-METAL ERROR] Could not read shaders/combinatorial_search.metal\n");
        return false;
    }

    NSError *err = nil;
    MTLCompileOptions *opts = [[MTLCompileOptions alloc] init];
    id<MTLLibrary> lib = [ctx.device newLibraryWithSource:src options:opts error:&err];
    if (lib == nil) {
        std::fprintf(stderr, "[MATH-METAL ERROR] Shader compile failed: %s\n",
                     err ? [[err localizedDescription] UTF8String] : "unknown");
        return false;
    }

    id<MTLFunction> ws_fn = [lib newFunctionWithName:@"weak_schur_eval_batch"];
    id<MTLFunction> ram_fn = [lib newFunctionWithName:@"ramsey_graph_eval_batch"];
    id<MTLFunction> isl_fn = [lib newFunctionWithName:@"weak_schur_sa_island"];
    id<MTLFunction> ram4_fn = [lib newFunctionWithName:@"ramsey_4color_sa_island"];
    id<MTLFunction> s6_fn = [lib newFunctionWithName:@"schur_6color_sa_island"];
    if (ws_fn == nil || ram_fn == nil || isl_fn == nil || ram4_fn == nil || s6_fn == nil) {
        std::fprintf(stderr, "[MATH-METAL ERROR] Missing Metal kernel entrypoint(s)\n");
        return false;
    }

    ctx.ws_pso = [ctx.device newComputePipelineStateWithFunction:ws_fn error:&err];
    if (ctx.ws_pso == nil) {
        std::fprintf(stderr, "[MATH-METAL ERROR] ws_pso creation failed: %s\n",
                     err ? [[err localizedDescription] UTF8String] : "unknown");
        return false;
    }
    ctx.ramsey_pso = [ctx.device newComputePipelineStateWithFunction:ram_fn error:&err];
    if (ctx.ramsey_pso == nil) {
        std::fprintf(stderr, "[MATH-METAL ERROR] ramsey_pso creation failed: %s\n",
                     err ? [[err localizedDescription] UTF8String] : "unknown");
        return false;
    }
    ctx.ws_island_pso = [ctx.device newComputePipelineStateWithFunction:isl_fn error:&err];
    if (ctx.ws_island_pso == nil) {
        std::fprintf(stderr, "[MATH-METAL ERROR] ws_island_pso creation failed: %s\n",
                     err ? [[err localizedDescription] UTF8String] : "unknown");
        return false;
    }
    ctx.ram4_island_pso = [ctx.device newComputePipelineStateWithFunction:ram4_fn error:&err];
    if (ctx.ram4_island_pso == nil) {
        std::fprintf(stderr, "[MATH-METAL ERROR] ram4_island_pso creation failed: %s\n",
                     err ? [[err localizedDescription] UTF8String] : "unknown");
        return false;
    }
    ctx.s6_island_pso = [ctx.device newComputePipelineStateWithFunction:s6_fn error:&err];
    if (ctx.s6_island_pso == nil) {
        std::fprintf(stderr, "[MATH-METAL ERROR] s6_island_pso creation failed: %s\n",
                     err ? [[err localizedDescription] UTF8String] : "unknown");
        return false;
    }
    return true;
}

bool dispatch_ws(MetalCtx &ctx, id<MTLBuffer> in_buf, id<MTLBuffer> out_buf,
                 uint32_t n, uint32_t batch_count) {
    id<MTLCommandBuffer> cmd = [ctx.queue commandBuffer];
    id<MTLComputeCommandEncoder> enc = [cmd computeCommandEncoder];
    uint32_t stride = kWsStride;
    [enc setComputePipelineState:ctx.ws_pso];
    [enc setBuffer:in_buf offset:0 atIndex:0];
    [enc setBuffer:out_buf offset:0 atIndex:1];
    [enc setBytes:&n length:sizeof(n) atIndex:2];
    [enc setBytes:&stride length:sizeof(stride) atIndex:3];
    [enc setBytes:&batch_count length:sizeof(batch_count) atIndex:4];

    const NSUInteger max_t = [ctx.ws_pso maxTotalThreadsPerThreadgroup];
    const NSUInteger tg_w = (max_t >= 256) ? 256 : max_t;
    const MTLSize tg = MTLSizeMake(tg_w, 1, 1);
    [enc dispatchThreads:MTLSizeMake(batch_count, 1, 1) threadsPerThreadgroup:tg];
    [enc endEncoding];
    [cmd commit];
    [cmd waitUntilCompleted];
    return [cmd status] == MTLCommandBufferStatusCompleted;
}

bool dispatch_ramsey(MetalCtx &ctx, id<MTLBuffer> in_buf, id<MTLBuffer> out_buf,
                     uint32_t n, uint32_t clique_k, uint32_t batch_count) {
    id<MTLCommandBuffer> cmd = [ctx.queue commandBuffer];
    id<MTLComputeCommandEncoder> enc = [cmd computeCommandEncoder];
    uint32_t stride = kGraphRowStride;
    [enc setComputePipelineState:ctx.ramsey_pso];
    [enc setBuffer:in_buf offset:0 atIndex:0];
    [enc setBuffer:out_buf offset:0 atIndex:1];
    [enc setBytes:&n length:sizeof(n) atIndex:2];
    [enc setBytes:&stride length:sizeof(stride) atIndex:3];
    [enc setBytes:&clique_k length:sizeof(clique_k) atIndex:4];
    [enc setBytes:&batch_count length:sizeof(batch_count) atIndex:5];

    const NSUInteger max_t = [ctx.ramsey_pso maxTotalThreadsPerThreadgroup];
    const NSUInteger tg_w = (max_t >= 128) ? 128 : max_t;
    const MTLSize tg = MTLSizeMake(tg_w, 1, 1);
    [enc dispatchThreads:MTLSizeMake(batch_count, 1, 1) threadsPerThreadgroup:tg];
    [enc endEncoding];
    [cmd commit];
    [cmd waitUntilCompleted];
    return [cmd status] == MTLCommandBufferStatusCompleted;
}

bool dispatch_ws_island(MetalCtx &ctx, id<MTLBuffer> st_buf, id<MTLBuffer> best_buf,
                        id<MTLBuffer> out_buf, uint32_t n, uint32_t steps_per_launch,
                        uint64_t seed_base, uint32_t batch_count) {
    id<MTLCommandBuffer> cmd = [ctx.queue commandBuffer];
    id<MTLComputeCommandEncoder> enc = [cmd computeCommandEncoder];
    uint32_t stride = kWsStride;
    [enc setComputePipelineState:ctx.ws_island_pso];
    [enc setBuffer:st_buf offset:0 atIndex:0];
    [enc setBuffer:best_buf offset:0 atIndex:1];
    [enc setBuffer:out_buf offset:0 atIndex:2];
    [enc setBytes:&n length:sizeof(n) atIndex:3];
    [enc setBytes:&stride length:sizeof(stride) atIndex:4];
    [enc setBytes:&steps_per_launch length:sizeof(steps_per_launch) atIndex:5];
    [enc setBytes:&seed_base length:sizeof(seed_base) atIndex:6];
    [enc setBytes:&batch_count length:sizeof(batch_count) atIndex:7];

    const NSUInteger max_t = [ctx.ws_island_pso maxTotalThreadsPerThreadgroup];
    const NSUInteger tg_w = (max_t >= 64) ? 64 : max_t;
    const MTLSize tg = MTLSizeMake(tg_w, 1, 1);
    [enc dispatchThreads:MTLSizeMake(batch_count, 1, 1) threadsPerThreadgroup:tg];
    [enc endEncoding];
    [cmd commit];
    [cmd waitUntilCompleted];
    return [cmd status] == MTLCommandBufferStatusCompleted;
}

bool dispatch_ram4_island(MetalCtx &ctx, id<MTLBuffer> adj_buf, id<MTLBuffer> best_buf,
                          id<MTLBuffer> out_buf, uint32_t n, uint32_t steps_per_launch,
                          uint64_t seed_base, uint32_t batch_count) {
    id<MTLCommandBuffer> cmd = [ctx.queue commandBuffer];
    id<MTLComputeCommandEncoder> enc = [cmd computeCommandEncoder];
    [enc setComputePipelineState:ctx.ram4_island_pso];
    [enc setBuffer:adj_buf offset:0 atIndex:0];
    [enc setBuffer:best_buf offset:0 atIndex:1];
    [enc setBuffer:out_buf offset:0 atIndex:2];
    [enc setBytes:&n length:sizeof(n) atIndex:3];
    [enc setBytes:&steps_per_launch length:sizeof(steps_per_launch) atIndex:4];
    [enc setBytes:&seed_base length:sizeof(seed_base) atIndex:5];
    [enc setBytes:&batch_count length:sizeof(batch_count) atIndex:6];

    const NSUInteger max_t = [ctx.ram4_island_pso maxTotalThreadsPerThreadgroup];
    const NSUInteger tg_w = (max_t >= 64) ? 64 : max_t;
    const MTLSize tg = MTLSizeMake(tg_w, 1, 1);
    [enc dispatchThreads:MTLSizeMake(batch_count, 1, 1) threadsPerThreadgroup:tg];
    [enc endEncoding];
    [cmd commit];
    [cmd waitUntilCompleted];
    return [cmd status] == MTLCommandBufferStatusCompleted;
}

bool dispatch_s6_island(MetalCtx &ctx, id<MTLBuffer> st_buf, id<MTLBuffer> best_buf,
                        id<MTLBuffer> out_buf, uint32_t n, uint32_t steps_per_launch,
                        uint64_t seed_base, uint32_t batch_count) {
    id<MTLCommandBuffer> cmd = [ctx.queue commandBuffer];
    id<MTLComputeCommandEncoder> enc = [cmd computeCommandEncoder];
    uint32_t stride = kS6Stride;
    [enc setComputePipelineState:ctx.s6_island_pso];
    [enc setBuffer:st_buf offset:0 atIndex:0];
    [enc setBuffer:best_buf offset:0 atIndex:1];
    [enc setBuffer:out_buf offset:0 atIndex:2];
    [enc setBytes:&n length:sizeof(n) atIndex:3];
    [enc setBytes:&stride length:sizeof(stride) atIndex:4];
    [enc setBytes:&steps_per_launch length:sizeof(steps_per_launch) atIndex:5];
    [enc setBytes:&seed_base length:sizeof(seed_base) atIndex:6];
    [enc setBytes:&batch_count length:sizeof(batch_count) atIndex:7];

    const NSUInteger max_t = [ctx.s6_island_pso maxTotalThreadsPerThreadgroup];
    const NSUInteger tg_w = (max_t >= 64) ? 64 : max_t;
    const MTLSize tg = MTLSizeMake(tg_w, 1, 1);
    [enc dispatchThreads:MTLSizeMake(batch_count, 1, 1) threadsPerThreadgroup:tg];
    [enc endEncoding];
    [cmd commit];
    [cmd waitUntilCompleted];
    return [cmd status] == MTLCommandBufferStatusCompleted;
}

int run_selftest(MetalCtx &ctx) {
    // 1. Weak Schur parity: known WS(3) on {1..23} witness has 0 conflicts; N=24 forced >=1; +256 random WS(4) @ N=67
    static const uint8_t kWs3N23[24] = {
        0,
        0, 0, 1, 0, 1, 1, 1, 0, 2, 2, 0, 2,
        2, 2, 2, 0, 2, 2, 1, 2, 1, 0, 1
    };
    const uint32_t ws_batch = 258;
    id<MTLBuffer> ws_in = [ctx.device newBufferWithLength:(NSUInteger)ws_batch * kWsStride
                                                  options:MTLResourceStorageModeShared];
    id<MTLBuffer> ws_out = [ctx.device newBufferWithLength:(NSUInteger)ws_batch * sizeof(uint32_t)
                                                   options:MTLResourceStorageModeShared];
    if (ws_in == nil || ws_out == nil) {
        std::fprintf(stderr, "[MATH-METAL ERROR] Shared buffer alloc failed\n");
        return 1;
    }
    auto *ws_ptr = static_cast<uint8_t *>([ws_in contents]);
    std::memset(ws_ptr, 0, (size_t)ws_batch * kWsStride);

    // Candidate 0: N=23 exact WS(3) witness
    for (uint32_t x = 1; x <= 23; ++x) {
        ws_ptr[x] = kWs3N23[x];
    }
    if (!dispatch_ws(ctx, ws_in, ws_out, 23, 1)) {
        std::fprintf(stderr, "[MATH-METAL ERROR] WS(3) N=23 dispatch failed\n");
        return 1;
    }
    auto *ws_res = static_cast<const uint32_t *>([ws_out contents]);
    const uint32_t cpu_n23 = cpu_weak_schur_conflicts(ws_ptr, 23);
    if (cpu_n23 != 0 || ws_res[0] != cpu_n23) {
        std::fprintf(stderr, "[MATH-METAL FAIL] WS(3) N=23 cpu=%u gpu=%u\n", cpu_n23, ws_res[0]);
        return 1;
    }

    // Random parity batch at N=67 (4 colors)
    uint64_t rng = 0x5EED20261206ULL;
    for (uint32_t b = 0; b < ws_batch; ++b) {
        uint8_t *row = ws_ptr + (size_t)b * kWsStride;
        for (uint32_t x = 1; x <= 67; ++x) {
            row[x] = static_cast<uint8_t>(splitmix64(rng) & 3ULL);
        }
    }
    if (!dispatch_ws(ctx, ws_in, ws_out, 67, ws_batch)) {
        std::fprintf(stderr, "[MATH-METAL ERROR] WS(4) N=67 parity dispatch failed\n");
        return 1;
    }
    for (uint32_t b = 0; b < ws_batch; ++b) {
        const uint32_t cpu = cpu_weak_schur_conflicts(ws_ptr + (size_t)b * kWsStride, 67);
        if (ws_res[b] != cpu) {
            std::fprintf(stderr, "[MATH-METAL FAIL] WS(4) parity mismatch idx=%u cpu=%u gpu=%u\n",
                         b, cpu, ws_res[b]);
            return 1;
        }
    }

    // 2. Ramsey parity: C_5 on N=5 has 0 monochromatic K_3; K_6 random & 128 graphs at N=16 (K_3 and K_4)
    const uint32_t g_batch = 128;
    id<MTLBuffer> g_in = [ctx.device newBufferWithLength:(NSUInteger)g_batch * kGraphRowStride * sizeof(uint64_t)
                                                 options:MTLResourceStorageModeShared];
    id<MTLBuffer> g_out = [ctx.device newBufferWithLength:(NSUInteger)g_batch * sizeof(uint32_t)
                                                  options:MTLResourceStorageModeShared];
    if (g_in == nil || g_out == nil) {
        std::fprintf(stderr, "[MATH-METAL ERROR] Ramsey buffer alloc failed\n");
        return 1;
    }
    auto *g_ptr = static_cast<uint64_t *>([g_in contents]);
    std::memset(g_ptr, 0, (size_t)g_batch * kGraphRowStride * sizeof(uint64_t));

    // Candidate 0: C_5 (0 monochromatic K_3)
    for (uint32_t i = 0; i < 5; ++i) {
        uint32_t nxt = (i + 1) % 5;
        uint32_t prv = (i + 4) % 5;
        g_ptr[i] = (1ULL << nxt) | (1ULL << prv);
    }
    if (!dispatch_ramsey(ctx, g_in, g_out, 5, 3, 1)) {
        std::fprintf(stderr, "[MATH-METAL ERROR] Ramsey C_5 dispatch failed\n");
        return 1;
    }
    auto *g_res = static_cast<const uint32_t *>([g_out contents]);
    const uint32_t cpu_c5 = cpu_ramsey_cliques(g_ptr, 5, 3);
    if (cpu_c5 != 0 || g_res[0] != 0) {
        std::fprintf(stderr, "[MATH-METAL FAIL] Ramsey C_5 cpu=%u gpu=%u\n", cpu_c5, g_res[0]);
        return 1;
    }

    // Candidate 0 at N=6 (R(3,3)=6 => must have >=2 monochromatic K_3)
    for (uint32_t i = 0; i < 6; ++i) {
        g_ptr[i] = 0;
    }
    for (uint32_t i = 0; i < 6; ++i) {
        for (uint32_t j = i + 1; j < 6; ++j) {
            if (((i + j) % 2) == 1) {
                g_ptr[i] |= (1ULL << j);
                g_ptr[j] |= (1ULL << i);
            }
        }
    }
    if (!dispatch_ramsey(ctx, g_in, g_out, 6, 3, 1)) {
        std::fprintf(stderr, "[MATH-METAL ERROR] Ramsey N=6 dispatch failed\n");
        return 1;
    }
    const uint32_t cpu_k6 = cpu_ramsey_cliques(g_ptr, 6, 3);
    if (cpu_k6 < 2 || g_res[0] != cpu_k6) {
        std::fprintf(stderr, "[MATH-METAL FAIL] Ramsey N=6 cpu=%u gpu=%u\n", cpu_k6, g_res[0]);
        return 1;
    }

    // 128 random symmetric graphs at N=16 tested for both K_3 and K_4 parity
    for (uint32_t b = 0; b < g_batch; ++b) {
        uint64_t *rows = g_ptr + (size_t)b * kGraphRowStride;
        std::memset(rows, 0, kGraphRowStride * sizeof(uint64_t));
        for (uint32_t i = 0; i < 16; ++i) {
            for (uint32_t j = i + 1; j < 16; ++j) {
                if ((splitmix64(rng) & 1ULL) != 0ULL) {
                    rows[i] |= (1ULL << j);
                    rows[j] |= (1ULL << i);
                }
            }
        }
    }
    for (uint32_t k : {3u, 4u}) {
        if (!dispatch_ramsey(ctx, g_in, g_out, 16, k, g_batch)) {
            std::fprintf(stderr, "[MATH-METAL ERROR] Ramsey K_%u N=16 dispatch failed\n", k);
            return 1;
        }
        for (uint32_t b = 0; b < g_batch; ++b) {
            const uint32_t cpu = cpu_ramsey_cliques(g_ptr + (size_t)b * kGraphRowStride, 16, k);
            if (g_res[b] != cpu) {
                std::fprintf(stderr, "[MATH-METAL FAIL] Ramsey K_%u mismatch idx=%u cpu=%u gpu=%u\n",
                             k, b, cpu, g_res[b]);
                return 1;
            }
        }
    }

    std::printf("MATH_METAL_SELFTEST_PASS device=\"%s\" ws_checked=%u ramsey_checked=%u\n",
                ctx.device_name.c_str(), ws_batch + 1u, g_batch * 2u + 2u);

    // 3. Fused SA island kernel delta-conflict parity check against CPU oracle at N=23 & N=67
    id<MTLBuffer> isl_st = [ctx.device newBufferWithLength:64u * kWsStride
                                                   options:MTLResourceStorageModeShared];
    id<MTLBuffer> isl_best = [ctx.device newBufferWithLength:64u * kWsStride
                                                     options:MTLResourceStorageModeShared];
    id<MTLBuffer> isl_out = [ctx.device newBufferWithLength:64u * sizeof(uint32_t)
                                                    options:MTLResourceStorageModeShared];
    if (isl_st == nil || isl_best == nil || isl_out == nil) {
        std::fprintf(stderr, "[MATH-METAL ERROR] Island selftest buffer alloc failed\n");
        return 1;
    }
    auto *st_p = static_cast<uint8_t *>([isl_st contents]);
    auto *bst_p = static_cast<uint8_t *>([isl_best contents]);
    auto *out_p = static_cast<uint32_t *>([isl_out contents]);
    std::memset(st_p, 0, 64u * kWsStride);
    std::memset(bst_p, 0, 64u * kWsStride);
    for (uint32_t b = 0; b < 64u; ++b) {
        for (uint32_t x = 2; x <= 67; ++x) {
            const uint8_t col = static_cast<uint8_t>(splitmix64(rng) & 3ULL);
            st_p[(size_t)b * kWsStride + x] = col;
            bst_p[(size_t)b * kWsStride + x] = col;
        }
        out_p[b] = cpu_weak_schur_conflicts(st_p + (size_t)b * kWsStride, 67);
    }
    if (!dispatch_ws_island(ctx, isl_st, isl_best, isl_out, 67, 512, 0xABCD2026ULL, 64)) {
        std::fprintf(stderr, "[MATH-METAL ERROR] Island kernel selftest dispatch failed\n");
        return 1;
    }
    for (uint32_t b = 0; b < 64u; ++b) {
        const uint32_t cpu_b = cpu_weak_schur_conflicts(bst_p + (size_t)b * kWsStride, 67);
        if (cpu_b != out_p[b]) {
            std::fprintf(stderr, "[MATH-METAL FAIL] Island delta parity mismatch idx=%u cpu=%u gpu=%u\n",
                         b, cpu_b, out_p[b]);
            return 1;
        }
    }

    // 4. R(3,3,3,3) 4-color island delta-conflict parity check at N=16 (32 islands x 128 steps)
    const uint32_t r4_test_batch = 32;
    const uint32_t r4_test_n = 16;
    id<MTLBuffer> r4_st = [ctx.device newBufferWithLength:(NSUInteger)r4_test_batch * kRam4Stride * sizeof(uint64_t)
                                                  options:MTLResourceStorageModeShared];
    id<MTLBuffer> r4_best = [ctx.device newBufferWithLength:(NSUInteger)r4_test_batch * kRam4Stride * sizeof(uint64_t)
                                                    options:MTLResourceStorageModeShared];
    id<MTLBuffer> r4_out = [ctx.device newBufferWithLength:(NSUInteger)r4_test_batch * sizeof(uint32_t)
                                                   options:MTLResourceStorageModeShared];
    if (r4_st == nil || r4_best == nil || r4_out == nil) {
        std::fprintf(stderr, "[MATH-METAL ERROR] R3333 selftest buffer alloc failed\n");
        return 1;
    }
    auto *r4_sp = static_cast<uint64_t *>([r4_st contents]);
    auto *r4_bp = static_cast<uint64_t *>([r4_best contents]);
    auto *r4_op = static_cast<uint32_t *>([r4_out contents]);
    std::memset(r4_sp, 0, (size_t)r4_test_batch * kRam4Stride * sizeof(uint64_t));
    std::memset(r4_bp, 0, (size_t)r4_test_batch * kRam4Stride * sizeof(uint64_t));
    for (uint32_t b = 0; b < r4_test_batch; ++b) {
        uint64_t *adj = r4_sp + (size_t)b * kRam4Stride;
        for (uint32_t u = 0; u < r4_test_n; ++u) {
            for (uint32_t v = u + 1; v < r4_test_n; ++v) {
                uint32_t c = static_cast<uint32_t>(splitmix64(rng) & 3ULL);
                adj[(size_t)c * 64u + u] |= (1ULL << v);
                adj[(size_t)c * 64u + v] |= (1ULL << u);
            }
        }
        std::memcpy(r4_bp + (size_t)b * kRam4Stride, adj, kRam4Stride * sizeof(uint64_t));
        r4_op[b] = cpu_ramsey_4color_triangles(adj, r4_test_n);
    }
    if (!dispatch_ram4_island(ctx, r4_st, r4_best, r4_out, r4_test_n, 128, 0xCAFE2026ULL, r4_test_batch)) {
        std::fprintf(stderr, "[MATH-METAL ERROR] R3333 island selftest dispatch failed\n");
        return 1;
    }
    for (uint32_t b = 0; b < r4_test_batch; ++b) {
        const uint32_t cpu_r4 = cpu_ramsey_4color_triangles(r4_bp + (size_t)b * kRam4Stride, r4_test_n);
        if (cpu_r4 != r4_op[b]) {
            std::fprintf(stderr, "[MATH-METAL FAIL] R3333 delta parity mismatch idx=%u cpu=%u gpu=%u\n",
                         b, cpu_r4, r4_op[b]);
            return 1;
        }
    }

    // 5. S(6) 6-color island delta-conflict parity check at N=45 (32 islands x 128 steps)
    const uint32_t s6_test_batch = 32;
    const uint32_t s6_test_n = 45;
    id<MTLBuffer> s6_st = [ctx.device newBufferWithLength:(NSUInteger)s6_test_batch * kS6Stride
                                                  options:MTLResourceStorageModeShared];
    id<MTLBuffer> s6_best = [ctx.device newBufferWithLength:(NSUInteger)s6_test_batch * kS6Stride
                                                    options:MTLResourceStorageModeShared];
    id<MTLBuffer> s6_out = [ctx.device newBufferWithLength:(NSUInteger)s6_test_batch * sizeof(uint32_t)
                                                   options:MTLResourceStorageModeShared];
    if (s6_st == nil || s6_best == nil || s6_out == nil) {
        std::fprintf(stderr, "[MATH-METAL ERROR] S6 selftest buffer alloc failed\n");
        return 1;
    }
    auto *s6_sp = static_cast<uint8_t *>([s6_st contents]);
    auto *s6_bp = static_cast<uint8_t *>([s6_best contents]);
    auto *s6_op = static_cast<uint32_t *>([s6_out contents]);
    std::memset(s6_sp, 0, (size_t)s6_test_batch * kS6Stride);
    std::memset(s6_bp, 0, (size_t)s6_test_batch * kS6Stride);
    for (uint32_t b = 0; b < s6_test_batch; ++b) {
        uint8_t *sr = s6_sp + (size_t)b * kS6Stride;
        for (uint32_t x = 2; x <= s6_test_n; ++x) {
            sr[x] = static_cast<uint8_t>(splitmix64(rng) % 6ULL);
        }
        std::memcpy(s6_bp + (size_t)b * kS6Stride, sr, kS6Stride);
        s6_op[b] = cpu_schur_6color_conflicts(sr, s6_test_n);
    }
    if (!dispatch_s6_island(ctx, s6_st, s6_best, s6_out, s6_test_n, 128, 0xFACE2026ULL, s6_test_batch)) {
        std::fprintf(stderr, "[MATH-METAL ERROR] S6 island selftest dispatch failed\n");
        return 1;
    }
    for (uint32_t b = 0; b < s6_test_batch; ++b) {
        const uint32_t cpu_s6 = cpu_schur_6color_conflicts(s6_bp + (size_t)b * kS6Stride, s6_test_n);
        if (cpu_s6 != s6_op[b]) {
            std::fprintf(stderr, "[MATH-METAL FAIL] S6 delta parity mismatch idx=%u cpu=%u gpu=%u\n",
                         b, cpu_s6, s6_op[b]);
            return 1;
        }
    }
    std::printf("MATH_METAL_ISLANDS_PARITY_PASS ws_islands=64 ram4_islands=%u s6_islands=%u\n",
                r4_test_batch, s6_test_batch);
    return 0;
}

int run_bench_ws4(MetalCtx &ctx, uint32_t n, uint32_t batch, uint32_t iters) {
    if (n < 1 || n >= kWsStride || batch == 0 || iters == 0) {
        std::fprintf(stderr, "[MATH-METAL ERROR] Invalid parameters n=%u batch=%u iters=%u\n",
                     n, batch, iters);
        return 2;
    }
    id<MTLBuffer> in_buf = [ctx.device newBufferWithLength:(NSUInteger)batch * kWsStride
                                                  options:MTLResourceStorageModeShared];
    id<MTLBuffer> out_buf = [ctx.device newBufferWithLength:(NSUInteger)batch * sizeof(uint32_t)
                                                   options:MTLResourceStorageModeShared];
    if (in_buf == nil || out_buf == nil) {
        std::fprintf(stderr, "[MATH-METAL ERROR] Buffer alloc failed\n");
        return 1;
    }
    auto *cand = static_cast<uint8_t *>([in_buf contents]);
    auto *res = static_cast<const uint32_t *>([out_buf contents]);
    std::memset(cand, 0, (size_t)batch * kWsStride);

    uint64_t rng = 0xCAFEB0BA2026ULL;
    for (uint32_t b = 0; b < batch; ++b) {
        uint8_t *row = cand + (size_t)b * kWsStride;
        for (uint32_t x = 1; x <= n; ++x) {
            row[x] = static_cast<uint8_t>(splitmix64(rng) & 3ULL);
        }
    }

    const uint32_t elite_cap = (batch < 64u) ? batch : 64u;
    std::vector<uint8_t> elites((size_t)elite_cap * kWsStride, 0);
    std::vector<uint32_t> elite_scores(elite_cap, std::numeric_limits<uint32_t>::max());
    uint32_t global_best = std::numeric_limits<uint32_t>::max();

    const auto t0 = std::chrono::steady_clock::now();
    for (uint32_t it = 0; it < iters; ++it) {
        if (!dispatch_ws(ctx, in_buf, out_buf, n, batch)) {
            std::fprintf(stderr, "[MATH-METAL ERROR] GPU dispatch failed at iter %u\n", it);
            return 1;
        }
        // Keep top elite_cap candidates found so far and mutate across the batch
        std::vector<uint32_t> idx(batch);
        for (uint32_t i = 0; i < batch; ++i) {
            idx[i] = i;
        }
        std::partial_sort(idx.begin(), idx.begin() + elite_cap, idx.end(),
                          [res](uint32_t a, uint32_t b) { return res[a] < res[b]; });
        if (res[idx[0]] < global_best) {
            global_best = res[idx[0]];
        }
        for (uint32_t e = 0; e < elite_cap; ++e) {
            elite_scores[e] = res[idx[e]];
            std::memcpy(&elites[(size_t)e * kWsStride],
                        cand + (size_t)idx[e] * kWsStride, kWsStride);
        }
        for (uint32_t b = 0; b < batch; ++b) {
            const uint32_t parent = b % elite_cap;
            uint8_t *dst = cand + (size_t)b * kWsStride;
            std::memcpy(dst, &elites[(size_t)parent * kWsStride], kWsStride);
            if (b >= elite_cap) {
                const uint32_t flips = 1u + static_cast<uint32_t>(splitmix64(rng) % 3u);
                for (uint32_t f = 0; f < flips; ++f) {
                    const uint32_t pos = 1u + static_cast<uint32_t>(splitmix64(rng) % n);
                    dst[pos] = static_cast<uint8_t>((dst[pos] + 1u + (splitmix64(rng) % 3u)) & 3u);
                }
            }
        }
    }
    const auto t1 = std::chrono::steady_clock::now();
    const double elapsed = std::chrono::duration<double>(t1 - t0).count();
    const double total_evals = static_cast<double>(batch) * static_cast<double>(iters);
    const double eps = (elapsed > 0.0) ? (total_evals / elapsed) : 0.0;

    std::printf(
        "MATH_METAL_WS4_BENCH device=\"%s\" n=%u batch=%u iters=%u total_evals=%.0f elapsed_s=%.4f evals_per_sec=%.1f best_conflicts=%u\n",
        ctx.device_name.c_str(), n, batch, iters, total_evals, elapsed, eps, global_best);
    return 0;
}

int run_hunt_ws4(MetalCtx &ctx, uint32_t n, uint32_t islands, uint32_t total_steps) {
    if (n < 3 || n >= kWsStride || islands == 0 || total_steps == 0) {
        std::fprintf(stderr, "[MATH-METAL ERROR] Invalid hunt params n=%u islands=%u steps=%u\n",
                     n, islands, total_steps);
        return 2;
    }
    id<MTLBuffer> st_buf = [ctx.device newBufferWithLength:(NSUInteger)islands * kWsStride
                                                  options:MTLResourceStorageModeShared];
    id<MTLBuffer> best_buf = [ctx.device newBufferWithLength:(NSUInteger)islands * kWsStride
                                                    options:MTLResourceStorageModeShared];
    id<MTLBuffer> out_buf = [ctx.device newBufferWithLength:(NSUInteger)islands * sizeof(uint32_t)
                                                   options:MTLResourceStorageModeShared];
    if (st_buf == nil || best_buf == nil || out_buf == nil) {
        std::fprintf(stderr, "[MATH-METAL ERROR] Hunt buffer alloc failed\n");
        return 1;
    }
    auto *st_p = static_cast<uint8_t *>([st_buf contents]);
    auto *bst_p = static_cast<uint8_t *>([best_buf contents]);
    auto *out_p = static_cast<uint32_t *>([out_buf contents]);
    std::memset(st_p, 0, (size_t)islands * kWsStride);
    std::memset(bst_p, 0, (size_t)islands * kWsStride);

    uint64_t rng = 0x20261206FACEFEEDULL;
    for (uint32_t b = 0; b < islands; ++b) {
        uint8_t *sr = st_p + (size_t)b * kWsStride;
        uint8_t *br = bst_p + (size_t)b * kWsStride;
        sr[1] = 0;
        br[1] = 0;
        for (uint32_t x = 2; x <= n; ++x) {
            const uint8_t col = static_cast<uint8_t>(splitmix64(rng) & 3ULL);
            sr[x] = col;
            br[x] = col;
        }
        out_p[b] = cpu_weak_schur_conflicts(sr, n);
    }

    const uint32_t chunk_steps = 2048u;
    uint32_t rem = total_steps;
    uint32_t round = 0;
    const auto t0 = std::chrono::steady_clock::now();
    while (rem > 0u) {
        const uint32_t cur_steps = (rem > chunk_steps) ? chunk_steps : rem;
        const uint64_t seed_base = 0xD1B54A32D192ED03ULL + (uint64_t)round * 0x9E3779B97F4A7C15ULL;
        if (!dispatch_ws_island(ctx, st_buf, best_buf, out_buf, n, cur_steps, seed_base, islands)) {
            std::fprintf(stderr, "[MATH-METAL ERROR] Island hunt dispatch failed at round %u\n", round);
            return 1;
        }
        rem -= cur_steps;
        ++round;
    }
    const auto t1 = std::chrono::steady_clock::now();
    const double elapsed = std::chrono::duration<double>(t1 - t0).count();

    uint32_t best_idx = 0;
    uint32_t best_conf = out_p[0];
    for (uint32_t b = 1; b < islands; ++b) {
        if (out_p[b] < best_conf) {
            best_conf = out_p[b];
            best_idx = b;
        }
    }
    const uint32_t cpu_verify = cpu_weak_schur_conflicts(bst_p + (size_t)best_idx * kWsStride, n);
    const double total_moves = static_cast<double>(islands) * static_cast<double>(total_steps);
    const double mps = (elapsed > 0.0) ? (total_moves / elapsed) : 0.0;

    std::printf(
        "MATH_METAL_WS4_HUNT device=\"%s\" n=%u islands=%u steps=%u total_moves=%.0f elapsed_s=%.4f moves_per_sec=%.1f best_conflicts=%u cpu_verified=%u best_island=%u\n",
        ctx.device_name.c_str(), n, islands, total_steps, total_moves, elapsed, mps, best_conf, cpu_verify, best_idx);
    if (cpu_verify == 0u) {
        std::printf("WITNESS_N%u:", n);
        for (uint32_t x = 1; x <= n; ++x) {
            std::printf(" %u", static_cast<unsigned>(bst_p[(size_t)best_idx * kWsStride + x]));
        }
        std::printf("\n");
    }
    return (best_conf == cpu_verify) ? 0 : 1;
}

int run_hunt_r3333(MetalCtx &ctx, uint32_t n, uint32_t islands, uint32_t total_steps) {
    if (n < 3 || n > 64 || islands == 0 || total_steps == 0) {
        std::fprintf(stderr, "[MATH-METAL ERROR] Invalid R3333 params n=%u islands=%u steps=%u\n",
                     n, islands, total_steps);
        return 2;
    }
    id<MTLBuffer> st_buf = [ctx.device newBufferWithLength:(NSUInteger)islands * kRam4Stride * sizeof(uint64_t)
                                                  options:MTLResourceStorageModeShared];
    id<MTLBuffer> best_buf = [ctx.device newBufferWithLength:(NSUInteger)islands * kRam4Stride * sizeof(uint64_t)
                                                    options:MTLResourceStorageModeShared];
    id<MTLBuffer> out_buf = [ctx.device newBufferWithLength:(NSUInteger)islands * sizeof(uint32_t)
                                                   options:MTLResourceStorageModeShared];
    if (st_buf == nil || best_buf == nil || out_buf == nil) {
        std::fprintf(stderr, "[MATH-METAL ERROR] R3333 buffer alloc failed\n");
        return 1;
    }
    auto *st_p = static_cast<uint64_t *>([st_buf contents]);
    auto *bst_p = static_cast<uint64_t *>([best_buf contents]);
    auto *out_p = static_cast<uint32_t *>([out_buf contents]);
    std::memset(st_p, 0, (size_t)islands * kRam4Stride * sizeof(uint64_t));
    std::memset(bst_p, 0, (size_t)islands * kRam4Stride * sizeof(uint64_t));

    uint64_t rng = 0x202612061234ABCDULL;
    for (uint32_t b = 0; b < islands; ++b) {
        uint64_t *adj = st_p + (size_t)b * kRam4Stride;
        for (uint32_t u = 0; u < n; ++u) {
            for (uint32_t v = u + 1; v < n; ++v) {
                uint32_t c = static_cast<uint32_t>(splitmix64(rng) & 3ULL);
                adj[(size_t)c * 64u + u] |= (1ULL << v);
                adj[(size_t)c * 64u + v] |= (1ULL << u);
            }
        }
        std::memcpy(bst_p + (size_t)b * kRam4Stride, adj, kRam4Stride * sizeof(uint64_t));
        out_p[b] = cpu_ramsey_4color_triangles(adj, n);
    }

    const uint32_t chunk_steps = 4096u;
    uint32_t rem = total_steps;
    uint32_t round = 0;
    const auto t0 = std::chrono::steady_clock::now();
    while (rem > 0u) {
        const uint32_t cur_steps = (rem > chunk_steps) ? chunk_steps : rem;
        const uint64_t seed_base = 0xA24BAED4963EE407ULL + (uint64_t)round * 0x9E3779B97F4A7C15ULL;
        if (!dispatch_ram4_island(ctx, st_buf, best_buf, out_buf, n, cur_steps, seed_base, islands)) {
            std::fprintf(stderr, "[MATH-METAL ERROR] R3333 dispatch failed at round %u\n", round);
            return 1;
        }
        rem -= cur_steps;
        ++round;
    }
    const auto t1 = std::chrono::steady_clock::now();
    const double elapsed = std::chrono::duration<double>(t1 - t0).count();

    uint32_t best_idx = 0;
    uint32_t best_conf = out_p[0];
    for (uint32_t b = 1; b < islands; ++b) {
        if (out_p[b] < best_conf) {
            best_conf = out_p[b];
            best_idx = b;
        }
    }
    const uint32_t cpu_verify = cpu_ramsey_4color_triangles(bst_p + (size_t)best_idx * kRam4Stride, n);
    const double total_moves = static_cast<double>(islands) * static_cast<double>(total_steps);
    const double mps = (elapsed > 0.0) ? (total_moves / elapsed) : 0.0;

    std::printf(
        "MATH_METAL_R3333_HUNT device=\"%s\" n=%u islands=%u steps=%u total_moves=%.0f elapsed_s=%.4f moves_per_sec=%.1f best_triangles=%u cpu_verified=%u best_island=%u\n",
        ctx.device_name.c_str(), n, islands, total_steps, total_moves, elapsed, mps, best_conf, cpu_verify, best_idx);
    if (cpu_verify == 0u) {
        const uint64_t *sol = bst_p + (size_t)best_idx * kRam4Stride;
        std::printf("WITNESS_R3333_N%u:", n);
        for (uint32_t u = 0; u < n; ++u) {
            for (uint32_t v = u + 1; v < n; ++v) {
                uint32_t col = 0;
                for (uint32_t c = 0; c < 4u; ++c) {
                    if ((sol[(size_t)c * 64u + u] >> v) & 1ULL) {
                        col = c;
                        break;
                    }
                }
                std::printf("%u", col);
            }
        }
        std::printf("\n");
    }
    return (best_conf == cpu_verify) ? 0 : 1;
}

int run_hunt_s6(MetalCtx &ctx, uint32_t n, uint32_t islands, uint32_t total_steps) {
    if (n < 2 || n >= kS6Stride || islands == 0 || total_steps == 0) {
        std::fprintf(stderr, "[MATH-METAL ERROR] Invalid S6 params n=%u islands=%u steps=%u\n",
                     n, islands, total_steps);
        return 2;
    }
    id<MTLBuffer> st_buf = [ctx.device newBufferWithLength:(NSUInteger)islands * kS6Stride
                                                  options:MTLResourceStorageModeShared];
    id<MTLBuffer> best_buf = [ctx.device newBufferWithLength:(NSUInteger)islands * kS6Stride
                                                    options:MTLResourceStorageModeShared];
    id<MTLBuffer> out_buf = [ctx.device newBufferWithLength:(NSUInteger)islands * sizeof(uint32_t)
                                                   options:MTLResourceStorageModeShared];
    if (st_buf == nil || best_buf == nil || out_buf == nil) {
        std::fprintf(stderr, "[MATH-METAL ERROR] S6 buffer alloc failed\n");
        return 1;
    }
    auto *st_p = static_cast<uint8_t *>([st_buf contents]);
    auto *bst_p = static_cast<uint8_t *>([best_buf contents]);
    auto *out_p = static_cast<uint32_t *>([out_buf contents]);
    std::memset(st_p, 0, (size_t)islands * kS6Stride);
    std::memset(bst_p, 0, (size_t)islands * kS6Stride);

    uint64_t rng = 0x202612065656DEADULL;
    for (uint32_t b = 0; b < islands; ++b) {
        uint8_t *sr = st_p + (size_t)b * kS6Stride;
        sr[1] = 0;
        for (uint32_t x = 2; x <= n; ++x) {
            sr[x] = static_cast<uint8_t>(splitmix64(rng) % 6ULL);
        }
        std::memcpy(bst_p + (size_t)b * kS6Stride, sr, kS6Stride);
        out_p[b] = cpu_schur_6color_conflicts(sr, n);
    }

    const uint32_t chunk_steps = 512u;
    uint32_t rem = total_steps;
    uint32_t round = 0;
    const auto t0 = std::chrono::steady_clock::now();
    while (rem > 0u) {
        const uint32_t cur_steps = (rem > chunk_steps) ? chunk_steps : rem;
        const uint64_t seed_base = 0xE7037ED1A0B428DBULL + (uint64_t)round * 0x9E3779B97F4A7C15ULL;
        if (!dispatch_s6_island(ctx, st_buf, best_buf, out_buf, n, cur_steps, seed_base, islands)) {
            std::fprintf(stderr, "[MATH-METAL ERROR] S6 dispatch failed at round %u\n", round);
            return 1;
        }
        rem -= cur_steps;
        ++round;
    }
    const auto t1 = std::chrono::steady_clock::now();
    const double elapsed = std::chrono::duration<double>(t1 - t0).count();

    uint32_t best_idx = 0;
    uint32_t best_conf = out_p[0];
    for (uint32_t b = 1; b < islands; ++b) {
        if (out_p[b] < best_conf) {
            best_conf = out_p[b];
            best_idx = b;
        }
    }
    const uint32_t cpu_verify = cpu_schur_6color_conflicts(bst_p + (size_t)best_idx * kS6Stride, n);
    const double total_moves = static_cast<double>(islands) * static_cast<double>(total_steps);
    const double mps = (elapsed > 0.0) ? (total_moves / elapsed) : 0.0;

    std::printf(
        "MATH_METAL_S6_HUNT device=\"%s\" n=%u islands=%u steps=%u total_moves=%.0f elapsed_s=%.4f moves_per_sec=%.1f best_conflicts=%u cpu_verified=%u best_island=%u\n",
        ctx.device_name.c_str(), n, islands, total_steps, total_moves, elapsed, mps, best_conf, cpu_verify, best_idx);
    if (cpu_verify == 0u) {
        std::printf("WITNESS_S6_N%u:", n);
        for (uint32_t x = 1; x <= n; ++x) {
            std::printf(" %u", static_cast<unsigned>(bst_p[(size_t)best_idx * kS6Stride + x]));
        }
        std::printf("\n");
    }
    return (best_conf == cpu_verify) ? 0 : 1;
}

} // namespace

int main(int argc, char **argv) {
    @autoreleasepool {
        bool do_selftest = false;
        bool do_bench_ws4 = false;
        bool do_hunt_ws4 = false;
        bool do_hunt_r3333 = false;
        bool do_hunt_s6 = false;
        bool has_n = false;
        uint32_t n = 67;
        uint32_t batch = 4096;
        uint32_t iters = 32;
        uint32_t islands = 4096;
        uint32_t steps = 16384;

        for (int i = 1; i < argc; ++i) {
            if (std::strcmp(argv[i], "--selftest") == 0) {
                do_selftest = true;
            } else if (std::strcmp(argv[i], "--bench-ws4") == 0) {
                do_bench_ws4 = true;
            } else if (std::strcmp(argv[i], "--hunt-ws4") == 0) {
                do_hunt_ws4 = true;
            } else if (std::strcmp(argv[i], "--hunt-r3333") == 0) {
                do_hunt_r3333 = true;
            } else if (std::strcmp(argv[i], "--hunt-s6") == 0) {
                do_hunt_s6 = true;
            } else if (std::strcmp(argv[i], "--n") == 0 && i + 1 < argc) {
                n = static_cast<uint32_t>(std::strtoul(argv[++i], nullptr, 10));
                has_n = true;
            } else if (std::strcmp(argv[i], "--batch") == 0 && i + 1 < argc) {
                batch = static_cast<uint32_t>(std::strtoul(argv[++i], nullptr, 10));
            } else if (std::strcmp(argv[i], "--iters") == 0 && i + 1 < argc) {
                iters = static_cast<uint32_t>(std::strtoul(argv[++i], nullptr, 10));
            } else if (std::strcmp(argv[i], "--islands") == 0 && i + 1 < argc) {
                islands = static_cast<uint32_t>(std::strtoul(argv[++i], nullptr, 10));
            } else if (std::strcmp(argv[i], "--steps") == 0 && i + 1 < argc) {
                steps = static_cast<uint32_t>(std::strtoul(argv[++i], nullptr, 10));
            } else {
                std::fprintf(stderr, "Usage: %s [--selftest | --bench-ws4 | --hunt-ws4 | --hunt-r3333 | --hunt-s6] [--n N] [--islands I] [--steps S]\n",
                             argv[0]);
                return 2;
            }
        }

        if (!do_selftest && !do_bench_ws4 && !do_hunt_ws4 && !do_hunt_r3333 && !do_hunt_s6) {
            do_selftest = true;
        }

        MetalCtx ctx;
        if (!init_metal(argv[0], ctx)) {
            return 1;
        }
        if (do_selftest && run_selftest(ctx) != 0) {
            return 1;
        }
        if (do_bench_ws4 && run_bench_ws4(ctx, n, batch, iters) != 0) {
            return 1;
        }
        if (do_hunt_ws4 && run_hunt_ws4(ctx, n, islands, steps) != 0) {
            return 1;
        }
        if (do_hunt_r3333 && run_hunt_r3333(ctx, has_n ? n : 52u, islands, steps) != 0) {
            return 1;
        }
        if (do_hunt_s6 && run_hunt_s6(ctx, has_n ? n : 537u, islands, steps) != 0) {
            return 1;
        }
        return 0;
    }
}
