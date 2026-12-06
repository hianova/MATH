#include <metal_stdlib>
using namespace metal;

static inline uint popcount64(ulong x) {
    uint lo = static_cast<uint>(x & 0xFFFFFFFFUL);
    uint hi = static_cast<uint>(x >> 32);
    return popcount(lo) + popcount(hi);
}

static inline ulong tail_mask_gt(uint idx, ulong valid_mask) {
    if (idx >= 63u) {
        return 0UL;
    }
    return valid_mask & ((~0UL) << (idx + 1u));
}

kernel void weak_schur_eval_batch(
    device const uchar *colorings [[buffer(0)]],
    device uint *conflicts_out [[buffer(1)]],
    constant uint &n [[buffer(2)]],
    constant uint &stride [[buffer(3)]],
    constant uint &batch_count [[buffer(4)]],
    uint gid [[thread_position_in_grid]])
{
    if (gid >= batch_count) {
        return;
    }
    device const uchar *c = colorings + (ulong)gid * (ulong)stride;
    uint conflicts = 0u;
    for (uint a = 1u; a <= n; ++a) {
        uchar ca = c[a];
        uint bmax = n - a;
        for (uint b = a + 1u; b <= bmax; ++b) {
            if (c[b] == ca && c[a + b] == ca) {
                ++conflicts;
            }
        }
    }
    conflicts_out[gid] = conflicts;
}

kernel void ramsey_graph_eval_batch(
    device const ulong *adj_rows [[buffer(0)]],
    device uint *cliques_out [[buffer(1)]],
    constant uint &n [[buffer(2)]],
    constant uint &row_stride [[buffer(3)]],
    constant uint &clique_k [[buffer(4)]],
    constant uint &batch_count [[buffer(5)]],
    uint gid [[thread_position_in_grid]])
{
    if (gid >= batch_count) {
        return;
    }
    device const ulong *rows = adj_rows + (ulong)gid * (ulong)row_stride;
    ulong valid_mask = (n >= 64u) ? (~0UL) : ((1UL << n) - 1UL);
    uint total = 0u;

    for (uint i = 0u; i < n; ++i) {
        ulong tail_i = tail_mask_gt(i, valid_mask);
        ulong red_i = rows[i] & tail_i;
        ulong blue_i = ((~rows[i]) & tail_i) & ~(1UL << i);

        // Color 1 (red) edges (i, j) with i < j
        ulong tmp = red_i;
        while (tmp != 0UL) {
            uint j = (uint)ctz(tmp);
            tmp &= (tmp - 1UL);
            ulong common = (red_i & rows[j]) & tail_mask_gt(j, valid_mask);
            if (clique_k == 3u) {
                total += popcount64(common);
            } else {
                ulong ctmp = common;
                while (ctmp != 0UL) {
                    uint k = (uint)ctz(ctmp);
                    ctmp &= (ctmp - 1UL);
                    total += popcount64(common & rows[k] & tail_mask_gt(k, valid_mask));
                }
            }
        }

        // Color 0 (blue) edges (i, j) with i < j
        tmp = blue_i;
        while (tmp != 0UL) {
            uint j = (uint)ctz(tmp);
            tmp &= (tmp - 1UL);
            ulong nbr_b_j = (~rows[j]) & valid_mask & ~(1UL << j);
            ulong common = (blue_i & nbr_b_j) & tail_mask_gt(j, valid_mask);
            if (clique_k == 3u) {
                total += popcount64(common);
            } else {
                ulong ctmp = common;
                while (ctmp != 0UL) {
                    uint k = (uint)ctz(ctmp);
                    ctmp &= (ctmp - 1UL);
                    ulong nbr_b_k = (~rows[k]) & valid_mask & ~(1UL << k);
                    total += popcount64(common & nbr_b_k & tail_mask_gt(k, valid_mask));
                }
            }
        }
    }

    cliques_out[gid] = total;
}
