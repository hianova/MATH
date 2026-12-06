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

static inline uint ws_count_for_elem(thread const uchar *c, uint n, uint x, uchar col) {
    uint cnt = 0u;
    uint amax = (x > 2u) ? ((x - 1u) >> 1) : 0u;
    for (uint a = 1u; a <= amax; ++a) {
        if (c[a] == col && c[x - a] == col) {
            ++cnt;
        }
    }
    uint bmax = (n > x) ? (n - x) : 0u;
    for (uint b = x + 1u; b <= bmax; ++b) {
        if (c[b] == col && c[x + b] == col) {
            ++cnt;
        }
    }
    uint amax2 = min(x - 1u, bmax);
    for (uint a = 1u; a <= amax2; ++a) {
        if (c[a] == col && c[a + x] == col) {
            ++cnt;
        }
    }
    return cnt;
}

static inline uint ws_full_conflicts(thread const uchar *c, uint n) {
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
    return conflicts;
}

static inline ulong xorshift64(thread ulong &s) {
    s ^= (s << 13);
    s ^= (s >> 7);
    s ^= (s << 17);
    return s;
}

kernel void weak_schur_sa_island(
    device uchar *state_colorings [[buffer(0)]],
    device uchar *best_colorings [[buffer(1)]],
    device uint *best_conflicts_out [[buffer(2)]],
    constant uint &n [[buffer(3)]],
    constant uint &stride [[buffer(4)]],
    constant uint &steps_per_launch [[buffer(5)]],
    constant ulong &seed_base [[buffer(6)]],
    constant uint &batch_count [[buffer(7)]],
    uint gid [[thread_position_in_grid]])
{
    if (gid >= batch_count || n > 127u || n < 3u) {
        return;
    }
    device uchar *st_ptr = state_colorings + (ulong)gid * (ulong)stride;
    device uchar *best_ptr = best_colorings + (ulong)gid * (ulong)stride;

    uchar loc[128];
    uchar best_loc[128];
    loc[0] = 0u;
    best_loc[0] = 0u;
    for (uint x = 1u; x <= n; ++x) {
        uchar v = st_ptr[x];
        loc[x] = v;
        best_loc[x] = best_ptr[x];
    }

    uint cur_conf = ws_full_conflicts(loc, n);
    uint best_conf = best_conflicts_out[gid];
    if (cur_conf < best_conf) {
        best_conf = cur_conf;
        for (uint x = 1u; x <= n; ++x) {
            best_loc[x] = loc[x];
        }
    }

    ulong rng = seed_base ^ (((ulong)gid + 1UL) * 0x9E3779B97F4A7C15UL);
    if (rng == 0UL) {
        rng = 0xCAFEBABE12345678UL;
    }

    for (uint step = 0u; step < steps_per_launch; ++step) {
        if (cur_conf == 0u) {
            break;
        }
        ulong r1 = xorshift64(rng);
        ulong r2 = xorshift64(rng);
        /* Keep c[1] fixed at 0 by S4 symmetry; mutate x in [2..n] */
        uint x = 2u + (uint)(r1 % (ulong)(n - 1u));
        uchar old_col = loc[x];
        uchar new_col = (uchar)((old_col + 1u + (uint)((r1 >> 16) % 3UL)) & 3u);

        uint old_cnt = ws_count_for_elem(loc, n, x, old_col);
        uint new_cnt = ws_count_for_elem(loc, n, x, new_col);
        int delta = (int)new_cnt - (int)old_cnt;

        bool accept = (delta <= 0);
        if (!accept && delta == 1) {
            /* Annealed acceptance of +1 moves: 1/32 early -> 1/256 late */
            uint mask = (step < (steps_per_launch >> 1)) ? 31u : 255u;
            accept = (((uint)r2 & mask) == 0u);
        } else if (!accept && delta == 2 && step < (steps_per_launch >> 2)) {
            accept = (((uint)r2 & 127u) == 0u);
        }

        if (accept) {
            loc[x] = new_col;
            cur_conf = (uint)((int)cur_conf + delta);
            if (cur_conf < best_conf) {
                best_conf = cur_conf;
                for (uint i = 1u; i <= n; ++i) {
                    best_loc[i] = loc[i];
                }
            }
        }
    }

    for (uint x = 1u; x <= n; ++x) {
        st_ptr[x] = loc[x];
        best_ptr[x] = best_loc[x];
    }
    best_conflicts_out[gid] = best_conf;
}

static inline uint ram4_full_triangles(device const ulong *adj, uint n, ulong valid_mask) {
    uint total = 0u;
    for (uint c = 0u; c < 4u; ++c) {
        device const ulong *rows = adj + (ulong)c * 64UL;
        for (uint u = 0u; u < n; ++u) {
            ulong edges = rows[u] & tail_mask_gt(u, valid_mask);
            while (edges != 0UL) {
                uint v = (uint)ctz(edges);
                edges &= (edges - 1UL);
                total += popcount64(rows[u] & rows[v] & tail_mask_gt(v, valid_mask));
            }
        }
    }
    return total;
}

kernel void ramsey_4color_sa_island(
    device ulong *adj_buf [[buffer(0)]],
    device ulong *best_adj_buf [[buffer(1)]],
    device uint *best_conflicts_out [[buffer(2)]],
    constant uint &n [[buffer(3)]],
    constant uint &steps_per_launch [[buffer(4)]],
    constant ulong &seed_base [[buffer(5)]],
    constant uint &batch_count [[buffer(6)]],
    uint gid [[thread_position_in_grid]])
{
    if (gid >= batch_count || n < 3u || n > 64u) {
        return;
    }
    device ulong *adj = adj_buf + (ulong)gid * 256UL;
    device ulong *best_adj = best_adj_buf + (ulong)gid * 256UL;
    ulong valid_mask = (n >= 64u) ? (~0UL) : ((1UL << n) - 1UL);

    uint cur_conf = ram4_full_triangles(adj, n, valid_mask);
    uint best_conf = best_conflicts_out[gid];
    if (cur_conf < best_conf) {
        best_conf = cur_conf;
        for (uint c = 0u; c < 4u; ++c) {
            for (uint i = 0u; i < n; ++i) {
                best_adj[c * 64u + i] = adj[c * 64u + i];
            }
        }
    }

    ulong rng = seed_base ^ (((ulong)gid + 1UL) * 0x9E3779B97F4A7C15UL);
    if (rng == 0UL) {
        rng = 0xBEEF20261206CAFEUL;
    }

    for (uint step = 0u; step < steps_per_launch; ++step) {
        if (cur_conf == 0u) {
            break;
        }
        ulong r1 = xorshift64(rng);
        ulong r2 = xorshift64(rng);
        uint a = (uint)(r1 % (ulong)n);
        uint b = (a + 1u + (uint)((r1 >> 16) % (ulong)(n - 1u))) % n;
        uint u = (a < b) ? a : b;
        uint v = (a < b) ? b : a;

        uint old_c = 0u;
        ulong bit_v = 1UL << v;
        for (uint c = 0u; c < 4u; ++c) {
            if ((adj[c * 64u + u] & bit_v) != 0UL) {
                old_c = c;
                break;
            }
        }
        uint new_c = (old_c + 1u + (uint)((r1 >> 32) % 3UL)) & 3u;

        uint old_tri = popcount64(adj[old_c * 64u + u] & adj[old_c * 64u + v]);
        uint new_tri = popcount64(adj[new_c * 64u + u] & adj[new_c * 64u + v]);
        int delta = (int)new_tri - (int)old_tri;

        bool accept = (delta <= 0);
        if (!accept && delta == 1) {
            uint mask = (step < (steps_per_launch >> 1)) ? 31u : 255u;
            accept = (((uint)r2 & mask) == 0u);
        } else if (!accept && delta == 2 && step < (steps_per_launch >> 2)) {
            accept = (((uint)r2 & 127u) == 0u);
        }

        if (accept) {
            ulong bit_u = 1UL << u;
            adj[old_c * 64u + u] &= ~bit_v;
            adj[old_c * 64u + v] &= ~bit_u;
            adj[new_c * 64u + u] |= bit_v;
            adj[new_c * 64u + v] |= bit_u;
            cur_conf = (uint)((int)cur_conf + delta);
            if (cur_conf < best_conf) {
                best_conf = cur_conf;
                for (uint c = 0u; c < 4u; ++c) {
                    for (uint i = 0u; i < n; ++i) {
                        best_adj[c * 64u + i] = adj[c * 64u + i];
                    }
                }
            }
        }
    }

    best_conflicts_out[gid] = best_conf;
}

static inline uint s6_count_for_elem(device const uchar *c, uint n, uint x, uchar col) {
    uint cnt = 0u;
    uint amax = x >> 1;
    for (uint a = 1u; a <= amax; ++a) {
        if (c[a] == col && c[x - a] == col) {
            ++cnt;
        }
    }
    if (2u * x <= n && c[2u * x] == col) {
        ++cnt;
    }
    uint max_rhs = (n >= x) ? (n - x) : 0u;
    uint lim1 = (max_rhs < (x - 1u)) ? max_rhs : (x - 1u);
    for (uint a = 1u; a <= lim1; ++a) {
        if (c[a] == col && c[x + a] == col) {
            ++cnt;
        }
    }
    for (uint b = x + 1u; b <= max_rhs; ++b) {
        if (c[b] == col && c[x + b] == col) {
            ++cnt;
        }
    }
    return cnt;
}

static inline uint s6_full_conflicts(device const uchar *c, uint n) {
    uint cnt = 0u;
    for (uint a = 1u; a <= n; ++a) {
        uchar ca = c[a];
        uint bmax = n - a;
        for (uint b = a; b <= bmax; ++b) {
            if (c[b] == ca && c[a + b] == ca) {
                ++cnt;
            }
        }
    }
    return cnt;
}

kernel void schur_6color_sa_island(
    device uchar *state_colorings [[buffer(0)]],
    device uchar *best_colorings [[buffer(1)]],
    device uint *best_conflicts_out [[buffer(2)]],
    constant uint &n [[buffer(3)]],
    constant uint &stride [[buffer(4)]],
    constant uint &steps_per_launch [[buffer(5)]],
    constant ulong &seed_base [[buffer(6)]],
    constant uint &batch_count [[buffer(7)]],
    uint gid [[thread_position_in_grid]])
{
    if (gid >= batch_count || n < 2u || n >= stride) {
        return;
    }
    device uchar *st_ptr = state_colorings + (ulong)gid * (ulong)stride;
    device uchar *best_ptr = best_colorings + (ulong)gid * (ulong)stride;

    uint cur_conf = s6_full_conflicts(st_ptr, n);
    uint best_conf = best_conflicts_out[gid];
    if (cur_conf < best_conf) {
        best_conf = cur_conf;
        for (uint x = 1u; x <= n; ++x) {
            best_ptr[x] = st_ptr[x];
        }
    }

    ulong rng = seed_base ^ (((ulong)gid + 1UL) * 0x9E3779B97F4A7C15UL);
    if (rng == 0UL) {
        rng = 0xDEADBEEF12345678UL;
    }

    for (uint step = 0u; step < steps_per_launch; ++step) {
        if (cur_conf == 0u) {
            break;
        }
        ulong r1 = xorshift64(rng);
        ulong r2 = xorshift64(rng);
        uint x = 2u + (uint)(r1 % (ulong)(n - 1u));
        uchar old_col = st_ptr[x];
        uchar new_col = (uchar)((old_col + 1u + (uint)((r1 >> 16) % 5UL)) % 6u);

        uint old_cnt = s6_count_for_elem(st_ptr, n, x, old_col);
        uint new_cnt = s6_count_for_elem(st_ptr, n, x, new_col);
        int delta = (int)new_cnt - (int)old_cnt;

        bool accept = (delta <= 0);
        if (!accept && delta == 1) {
            uint mask = (step < (steps_per_launch >> 1)) ? 31u : 255u;
            accept = (((uint)r2 & mask) == 0u);
        } else if (!accept && delta == 2 && step < (steps_per_launch >> 2)) {
            accept = (((uint)r2 & 127u) == 0u);
        }

        if (accept) {
            st_ptr[x] = new_col;
            cur_conf = (uint)((int)cur_conf + delta);
            if (cur_conf < best_conf) {
                best_conf = cur_conf;
                for (uint i = 1u; i <= n; ++i) {
                    best_ptr[i] = st_ptr[i];
                }
            }
        }
    }

    best_conflicts_out[gid] = best_conf;
}
