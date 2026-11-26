/*
 * Stage 0C: High-throughput 16-thread C11 search for counterexamples and dense
 * G_2(M) / chi(H(M)) = 4 obstructions to Leopardi's pair-correlation conjectures.
 *
 * Zero external dependencies beyond POSIX pthreads and libc.
 * Compile:
 *   gcc -O3 -march=native -pthread -Wall -Wextra scripts/stage0c_search.c -o scripts/stage0c_search.out
 */

#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <pthread.h>

#define MAX_M 24
#define MAX_N (2 * MAX_M)
#define MAX_CLAUSES (4 * MAX_M)
#define MAX_K 4

typedef struct {
    int m;
    int num_comp;
    int comp_of[MAX_N];
    uint64_t g2_adj[MAX_N];
    int g2_edges;
    int degen;
    int core3_size;
    int core3_edges;
    int core4_size;
    int max_clique;
    int is_3col;
    int is_4col;
    int xy_zero;
    int yx_zero;
    int diag_zero;
    uint32_t xx_mask, xy_mask, yx_mask, yy_mask;
} Metrics;

typedef struct {
    int n_pairs;
    uint8_t u[MAX_M];
    uint8_t v[MAX_M];
} Clause;

/* Deterministic splitmix64 PRNG per thread */
static inline uint64_t rng_next(uint64_t *s) {
    uint64_t z = (*s += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static inline uint32_t rng_bound(uint64_t *s, uint32_t bound) {
    return (uint32_t)(rng_next(s) % bound);
}

static int uf_find(int *par, int x) {
    while (par[x] != x) {
        par[x] = par[par[x]];
        x = par[x];
    }
    return x;
}

static void uf_unite(int *par, int a, int b) {
    int ra = uf_find(par, a);
    int rb = uf_find(par, b);
    if (ra != rb) {
        if (ra < rb) par[rb] = ra;
        else par[ra] = rb;
    }
}

/* Exact k-colourability solver on component hypergraph clauses via bitmask backtracking */
typedef struct {
    int num_comp;
    int num_clauses;
    Clause clauses[MAX_CLAUSES];
    uint64_t g2_adj[MAX_N];
    int k_colors;
    int color[MAX_N];
    int order[MAX_N];
} ColorSolver;

static int cs_check_partial(const ColorSolver *cs) {
    for (int ci = 0; ci < cs->num_clauses; ci++) {
        const Clause *cl = &cs->clauses[ci];
        int satisfied = 0;
        int uncolored = 0;
        for (int p = 0; p < cl->n_pairs; p++) {
            int cu = cs->color[cl->u[p]];
            int cv = cs->color[cl->v[p]];
            if (cu >= 0 && cv >= 0) {
                if (cu != cv) {
                    satisfied = 1;
                    break;
                }
            } else {
                uncolored = 1;
            }
        }
        if (!satisfied && !uncolored) return 0;
    }
    return 1;
}

static int cs_dfs(ColorSolver *cs, int depth, int max_used) {
    if (depth == cs->num_comp) {
        return 1;
    }
    int v = cs->order[depth];
    uint64_t used_mask = 0;
    uint64_t nbrs = cs->g2_adj[v];
    for (int u = 0; u < cs->num_comp; u++) {
        if ((nbrs & (1ULL << u)) && cs->color[u] >= 0) {
            used_mask |= (1ULL << cs->color[u]);
        }
    }
    int lim = max_used + 1;
    if (lim >= cs->k_colors) lim = cs->k_colors - 1;
    for (int c = 0; c <= lim; c++) {
        if (used_mask & (1ULL << c)) continue;
        cs->color[v] = c;
        if (cs_check_partial(cs)) {
            int next_max = (c > max_used) ? c : max_used;
            if (cs_dfs(cs, depth + 1, next_max)) return 1;
        }
        cs->color[v] = -1;
    }
    return 0;
}

static int check_hypergraph_colorable(int num_comp, const uint64_t g2_adj[MAX_N],
                                      const Clause clauses[MAX_CLAUSES], int num_clauses,
                                      int k_colors) {
    for (int i = 0; i < num_clauses; i++) {
        if (clauses[i].n_pairs == 0) return 0;
    }
    ColorSolver cs;
    cs.num_comp = num_comp;
    cs.num_clauses = num_clauses;
    memcpy(cs.clauses, clauses, (size_t)num_clauses * sizeof(Clause));
    memcpy(cs.g2_adj, g2_adj, (size_t)num_comp * sizeof(uint64_t));
    cs.k_colors = k_colors;
    for (int i = 0; i < num_comp; i++) {
        cs.color[i] = -1;
        cs.order[i] = i;
    }
    /* Order vertices by descending G_2 degree */
    for (int i = 0; i < num_comp; i++) {
        int best = i;
        int best_deg = __builtin_popcountll(g2_adj[cs.order[i]]);
        for (int j = i + 1; j < num_comp; j++) {
            int d = __builtin_popcountll(g2_adj[cs.order[j]]);
            if (d > best_deg) {
                best = j;
                best_deg = d;
            }
        }
        int tmp = cs.order[i];
        cs.order[i] = cs.order[best];
        cs.order[best] = tmp;
    }
    return cs_dfs(&cs, 0, -1);
}

static void evaluate_pair(int m, const int *X, const int *Y, Metrics *out, int check_colors) {
    int n = 2 * m;
    int par[MAX_N];
    for (int i = 0; i < n; i++) par[i] = i;

    memset(out, 0, sizeof(*out));
    out->m = m;
    out->xy_zero = 1;
    out->yx_zero = 1;
    out->diag_zero = 1;

    /* Compute exact correlation matrix bits and union-find components */
    uint8_t bit[4][MAX_M];
    for (int E = 0; E < 4; E++) {
        const int *U = (E == 0 || E == 1) ? X : Y;
        const int *V = (E == 0 || E == 2) ? X : Y;
        int u_off = (E == 0 || E == 1) ? 0 : m;
        int v_off = (E == 0 || E == 2) ? 0 : m;
        for (int s = 0; s < m; s++) {
            int ok = 1;
            for (int j = 0; j < m - s; j++) {
                if (U[s + j] != V[j]) {
                    ok = 0;
                    break;
                }
            }
            bit[E][s] = (uint8_t)ok;
            if (ok) {
                if (E == 0) out->xx_mask |= (1U << s);
                else if (E == 1) out->xy_mask |= (1U << s);
                else if (E == 2) out->yx_mask |= (1U << s);
                else out->yy_mask |= (1U << s);

                if (s > 0 && (E == 0 || E == 3)) out->diag_zero = 0;
                if (E == 1) out->xy_zero = 0;
                if (E == 2) out->yx_zero = 0;

                for (int j = 0; j < m - s; j++) {
                    uf_unite(par, u_off + s + j, v_off + j);
                }
            }
        }
    }

    int root_to_id[MAX_N];
    for (int i = 0; i < n; i++) root_to_id[i] = -1;
    int nc = 0;
    for (int i = 0; i < n; i++) {
        int r = uf_find(par, i);
        if (root_to_id[r] < 0) root_to_id[r] = nc++;
        out->comp_of[i] = root_to_id[r];
    }
    out->num_comp = nc;

    Clause clauses[MAX_CLAUSES];
    int n_clauses = 0;

    for (int E = 0; E < 4; E++) {
        int u_off = (E == 0 || E == 1) ? 0 : m;
        int v_off = (E == 0 || E == 2) ? 0 : m;
        for (int s = 0; s < m; s++) {
            if (bit[E][s]) continue;
            Clause cl;
            cl.n_pairs = 0;
            for (int j = 0; j < m - s; j++) {
                int cu = out->comp_of[u_off + s + j];
                int cv = out->comp_of[v_off + j];
                if (cu == cv) continue;
                uint8_t a = (uint8_t)(cu < cv ? cu : cv);
                uint8_t b = (uint8_t)(cu < cv ? cv : cu);
                int dup = 0;
                for (int p = 0; p < cl.n_pairs; p++) {
                    if (cl.u[p] == a && cl.v[p] == b) {
                        dup = 1;
                        break;
                    }
                }
                if (!dup) {
                    cl.u[cl.n_pairs] = a;
                    cl.v[cl.n_pairs] = b;
                    cl.n_pairs++;
                }
            }
            if (cl.n_pairs == 1) {
                int a = cl.u[0], b = cl.v[0];
                out->g2_adj[a] |= (1ULL << b);
                out->g2_adj[b] |= (1ULL << a);
            }
            if (check_colors) {
                clauses[n_clauses++] = cl;
            }
        }
    }

    int edge_cnt = 0;
    for (int i = 0; i < nc; i++) {
        edge_cnt += __builtin_popcountll(out->g2_adj[i]);
    }
    out->g2_edges = edge_cnt / 2;

    /* Exact k-core / degeneracy computation */
    uint64_t active = (nc == 64) ? ~0ULL : ((1ULL << nc) - 1ULL);
    int max_degen = 0;
    uint64_t rem = active;
    for (int step = 0; step < nc; step++) {
        int best_v = -1, best_d = 1000;
        for (int v = 0; v < nc; v++) {
            if (!(rem & (1ULL << v))) continue;
            int d = __builtin_popcountll(out->g2_adj[v] & rem);
            if (d < best_d) {
                best_d = d;
                best_v = v;
            }
        }
        if (best_d > max_degen) max_degen = best_d;
        rem &= ~(1ULL << best_v);
    }
    out->degen = max_degen;

    /* 3-core mask */
    uint64_t c3 = active;
    int changed = 1;
    while (changed) {
        changed = 0;
        for (int v = 0; v < nc; v++) {
            if ((c3 & (1ULL << v)) && __builtin_popcountll(out->g2_adj[v] & c3) < 3) {
                c3 &= ~(1ULL << v);
                changed = 1;
            }
        }
    }
    out->core3_size = __builtin_popcountll(c3);
    int c3_edges2 = 0;
    for (int v = 0; v < nc; v++) {
        if (c3 & (1ULL << v)) c3_edges2 += __builtin_popcountll(out->g2_adj[v] & c3);
    }
    out->core3_edges = c3_edges2 / 2;

    /* 4-core mask */
    uint64_t c4 = c3;
    changed = 1;
    while (changed) {
        changed = 0;
        for (int v = 0; v < nc; v++) {
            if ((c4 & (1ULL << v)) && __builtin_popcountll(out->g2_adj[v] & c4) < 4) {
                c4 &= ~(1ULL << v);
                changed = 1;
            }
        }
    }
    out->core4_size = __builtin_popcountll(c4);

    if (check_colors) {
        out->is_4col = check_hypergraph_colorable(nc, out->g2_adj, clauses, n_clauses, 4);
        out->is_3col = out->is_4col ? check_hypergraph_colorable(nc, out->g2_adj, clauses, n_clauses, 3) : 0;
    } else {
        out->is_4col = 1;
        out->is_3col = 1;
    }
}

static void print_word(const char *label, const int *W, int m) {
    printf("%s=", label);
    for (int i = 0; i < m; i++) printf("%d", W[i]);
}

static int self_test(void) {
    struct Case {
        const char *name;
        int m;
        const char *X;
        const char *Y;
        int exp_comp;
        int exp_core3;
        int exp_core3_edges;
        int exp_core4;
        int exp_3col;
        int exp_4col;
    } cases[] = {
        {"m=4 extremal",       4, "0121",      "1213",      4, 4, 6, 0, 0, 1},
        {"m=6 Class 2",        6, "011211",    "112113",    4, 4, 6, 0, 0, 1},
        {"m=7 Class 2",        7, "0010020",   "0300100",   4, 4, 6, 0, 0, 1},
        {"m=8 Zimin a Z_2 d",  8, "01214121",  "12141213",  5, 5, 9, 0, 0, 1},
        {"m=9 K5 merge cex",   9, "030124301", "243043423", 18, 0, 0, 0, 1, 1},
    };
    int ncases = (int)(sizeof(cases) / sizeof(cases[0]));
    for (int c = 0; c < ncases; c++) {
        int X[MAX_M], Y[MAX_M];
        for (int i = 0; i < cases[c].m; i++) {
            X[i] = cases[c].X[i] - '0';
            Y[i] = cases[c].Y[i] - '0';
        }
        Metrics mt;
        evaluate_pair(cases[c].m, X, Y, &mt, 1);
        printf("[self-test] %-18s comp=%d g2=%d degen=%d core3=%d(e=%d) core4=%d 3col=%d 4col=%d\n",
               cases[c].name, mt.num_comp, mt.g2_edges, mt.degen,
               mt.core3_size, mt.core3_edges, mt.core4_size, mt.is_3col, mt.is_4col);
        if (mt.num_comp != cases[c].exp_comp ||
            mt.core3_size != cases[c].exp_core3 ||
            mt.core3_edges != cases[c].exp_core3_edges ||
            mt.core4_size != cases[c].exp_core4 ||
            mt.is_3col != cases[c].exp_3col ||
            mt.is_4col != cases[c].exp_4col) {
            fprintf(stderr, "SELF-TEST MISMATCH on %s!\n", cases[c].name);
            return 1;
        }
    }
    printf("All Stage 0C self-tests PASSED.\n");
    return 0;
}

typedef struct {
    int tid;
    int m;
    double deadline_sec;
    uint64_t seed;
    uint64_t evals;
    int best_core4;
    int best_degen;
    int best_core3_size;
    int best_core3_edges;
    int best_excess;
    int q4_witnesses;
    int both_sided_q4;
    int non4col_found;
    int best_X[MAX_M], best_Y[MAX_M];
    int cex_X[MAX_M], cex_Y[MAX_M];
    int q4_X[MAX_M], q4_Y[MAX_M];
} WorkerArg;

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}

static void init_seed(uint64_t *rng, int m, int mode, int *X, int *Y) {
    int q = 5 + (int)rng_bound(rng, 4);
    if (mode == 0) {
        for (int i = 0; i < m; i++) {
            X[i] = (int)rng_bound(rng, (uint32_t)q);
            Y[i] = (int)rng_bound(rng, (uint32_t)q);
        }
    } else if (mode == 1) {
        /* Shift-overlap seed: X = a W, Y = W b with random periods in W */
        int W[MAX_M];
        for (int i = 0; i < m - 1; i++) W[i] = (int)rng_bound(rng, 4);
        int per = 2 + (int)rng_bound(rng, (uint32_t)(m > 4 ? m / 2 : 2));
        for (int i = per; i < m - 1; i++) {
            if (rng_bound(rng, 4) != 0) W[i] = W[i - per];
        }
        X[0] = (int)rng_bound(rng, (uint32_t)q);
        for (int i = 1; i < m; i++) X[i] = W[i - 1];
        for (int i = 0; i < m - 1; i++) Y[i] = W[i];
        Y[m - 1] = (int)rng_bound(rng, (uint32_t)q);
    } else {
        /* Double-sided coupled seed: force small XY and YX overlap */
        int s1 = 1 + (int)rng_bound(rng, (uint32_t)(m / 2));
        int s2 = 1 + (int)rng_bound(rng, (uint32_t)(m / 2));
        for (int i = 0; i < m; i++) {
            X[i] = (int)rng_bound(rng, 5);
            Y[i] = (int)rng_bound(rng, 5);
        }
        for (int j = 0; j < m - s1; j++) X[s1 + j] = Y[j];
        for (int j = 0; j < m - s2; j++) {
            if (rng_bound(rng, 3) != 0) Y[s2 + j] = X[j];
        }
    }
    int same = 1;
    for (int i = 0; i < m; i++) if (X[i] != Y[i]) { same = 0; break; }
    if (same) Y[m - 1] = (Y[m - 1] + 1) % q;
}

static int score_metrics(const Metrics *mt) {
    /* Primary goal: maximize 4-core size, then degeneracy, then 3-core excess over 3n-6, then G2 edges */
    int excess = (mt->core3_size >= 4) ? (mt->core3_edges - (3 * mt->core3_size - 6)) : -10;
    return mt->core4_size * 100000 + mt->degen * 5000 + excess * 400 + mt->core3_edges * 25 + mt->g2_edges * 4;
}

static void *worker_run(void *arg_p) {
    WorkerArg *wa = (WorkerArg *)arg_p;
    int m = wa->m;
    uint64_t rng = wa->seed;
    int X[MAX_M], Y[MAX_M], nX[MAX_M], nY[MAX_M];
    Metrics cur, cand;

    wa->best_core4 = 0;
    wa->best_degen = 0;
    wa->best_core3_size = 0;
    wa->best_core3_edges = 0;
    wa->best_excess = -100;

    init_seed(&rng, m, wa->tid % 3, X, Y);
    evaluate_pair(m, X, Y, &cur, 0);
    int cur_score = score_metrics(&cur);

    for (;;) {
        if ((wa->evals & 1023ULL) == 0ULL && now_sec() >= wa->deadline_sec) {
            break;
        }
        if ((wa->evals % 2500ULL) == 2499ULL) {
            init_seed(&rng, m, (int)rng_bound(&rng, 3), X, Y);
            evaluate_pair(m, X, Y, &cur, 0);
            cur_score = score_metrics(&cur);
        }

        memcpy(nX, X, (size_t)m * sizeof(int));
        memcpy(nY, Y, (size_t)m * sizeof(int));
        uint32_t mv = rng_bound(&rng, 100);
        int q = 6 + (int)rng_bound(&rng, 4);
        if (mv < 65) {
            /* Single character edit */
            if (rng_bound(&rng, 2)) nX[rng_bound(&rng, (uint32_t)m)] = (int)rng_bound(&rng, (uint32_t)q);
            else nY[rng_bound(&rng, (uint32_t)m)] = (int)rng_bound(&rng, (uint32_t)q);
        } else if (mv < 90) {
            /* Force a random alignment bit (E, s) */
            int E = (int)rng_bound(&rng, 4);
            int s = 1 + (int)rng_bound(&rng, (uint32_t)(m - 1));
            int *U = (E == 0 || E == 1) ? nX : nY;
            int *V = (E == 0 || E == 2) ? nX : nY;
            int len = m - s;
            int step_ok = 0;
            for (int j = 0; j < len; j++) {
                if (rng_bound(&rng, 4) != 0) {
                    U[s + j] = V[j];
                    step_ok = 1;
                }
            }
            if (!step_ok && len > 0) U[s] = V[0];
        } else {
            /* Merge two alphabet letters globally */
            int a = (int)rng_bound(&rng, (uint32_t)q);
            int b = (int)rng_bound(&rng, (uint32_t)q);
            for (int i = 0; i < m; i++) {
                if (nX[i] == a) nX[i] = b;
                if (nY[i] == a) nY[i] = b;
            }
        }

        int equal = 1;
        for (int i = 0; i < m; i++) if (nX[i] != nY[i]) { equal = 0; break; }
        if (equal) continue;

        /* Only run exact hypergraph colouring when interesting (core3 >= 4 or every 16th candidate) */
        evaluate_pair(m, nX, nY, &cand, 0);
        wa->evals++;

        int check_col_now = (cand.core4_size > 0) ||
                            (cand.core3_size >= 4 && !cand.xy_zero && !cand.yx_zero) ||
                            ((wa->evals & 63ULL) == 0ULL && cand.num_comp >= 4 && cand.num_comp <= 12);
        if (check_col_now) {
            evaluate_pair(m, nX, nY, &cand, 1);
            if (!cand.is_4col && !wa->non4col_found) {
                wa->non4col_found = 1;
                memcpy(wa->cex_X, nX, (size_t)m * sizeof(int));
                memcpy(wa->cex_Y, nY, (size_t)m * sizeof(int));
            }
            if (!cand.is_3col && cand.is_4col) {
                wa->q4_witnesses++;
                if (!cand.xy_zero && !cand.yx_zero) {
                    wa->both_sided_q4++;
                    memcpy(wa->q4_X, nX, (size_t)m * sizeof(int));
                    memcpy(wa->q4_Y, nY, (size_t)m * sizeof(int));
                } else if (wa->q4_witnesses == 1) {
                    memcpy(wa->q4_X, nX, (size_t)m * sizeof(int));
                    memcpy(wa->q4_Y, nY, (size_t)m * sizeof(int));
                }
            }
        }

        if (cand.core4_size > wa->best_core4) {
            wa->best_core4 = cand.core4_size;
            memcpy(wa->cex_X, nX, (size_t)m * sizeof(int));
            memcpy(wa->cex_Y, nY, (size_t)m * sizeof(int));
        }
        int excess = (cand.core3_size >= 4) ? (cand.core3_edges - (3 * cand.core3_size - 6)) : -100;
        if (cand.degen > wa->best_degen ||
            (cand.degen == wa->best_degen && excess > wa->best_excess) ||
            (cand.degen == wa->best_degen && excess == wa->best_excess && cand.core3_size > wa->best_core3_size)) {
            wa->best_degen = cand.degen;
            wa->best_core3_size = cand.core3_size;
            wa->best_core3_edges = cand.core3_edges;
            wa->best_excess = excess;
            memcpy(wa->best_X, nX, (size_t)m * sizeof(int));
            memcpy(wa->best_Y, nY, (size_t)m * sizeof(int));
        }

        int new_score = score_metrics(&cand);
        if (new_score >= cur_score || rng_bound(&rng, 100) < 12) {
            memcpy(X, nX, (size_t)m * sizeof(int));
            memcpy(Y, nY, (size_t)m * sizeof(int));
            cur = cand;
            cur_score = new_score;
        }
    }
    return NULL;
}

int main(int argc, char **argv) {
    int m_min = 11, m_max = 20, n_threads = 16;
    double seconds_per_m = 4.0;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--self-test") == 0) {
            return self_test();
        } else if (strcmp(argv[i], "--m-min") == 0 && i + 1 < argc) {
            m_min = atoi(argv[++i]);
        } else if (strcmp(argv[i], "--m-max") == 0 && i + 1 < argc) {
            m_max = atoi(argv[++i]);
        } else if (strcmp(argv[i], "--seconds") == 0 && i + 1 < argc) {
            seconds_per_m = atof(argv[++i]);
        } else if (strcmp(argv[i], "--threads") == 0 && i + 1 < argc) {
            n_threads = atoi(argv[++i]);
        }
    }
    if (m_max > MAX_M) m_max = MAX_M;

    printf("Stage 0C heuristic search: m=%d..%d, %.1fs per m, %d threads\n",
           m_min, m_max, seconds_per_m, n_threads);
    fflush(stdout);

    for (int m = m_min; m <= m_max; m++) {
        double t0 = now_sec();
        double deadline = t0 + seconds_per_m;
        WorkerArg *args = calloc((size_t)n_threads, sizeof(WorkerArg));
        pthread_t *tids = calloc((size_t)n_threads, sizeof(pthread_t));
        for (int t = 0; t < n_threads; t++) {
            args[t].tid = t;
            args[t].m = m;
            args[t].deadline_sec = deadline;
            args[t].seed = 0x123456789abcdef0ULL ^ ((uint64_t)m * 1000003ULL + (uint64_t)t * 7919ULL);
            pthread_create(&tids[t], NULL, worker_run, &args[t]);
        }
        uint64_t tot_evals = 0;
        int best_c4 = 0, best_deg = 0, best_c3s = 0, best_c3e = 0, best_exc = -100;
        int tot_q4 = 0, tot_both_q4 = 0, non4col = 0;
        int bX[MAX_M], bY[MAX_M], qX[MAX_M], qY[MAX_M], cX[MAX_M], cY[MAX_M];
        int has_both_q4 = 0, has_any_q4 = 0;
        for (int t = 0; t < n_threads; t++) {
            pthread_join(tids[t], NULL);
            tot_evals += args[t].evals;
            tot_q4 += args[t].q4_witnesses;
            tot_both_q4 += args[t].both_sided_q4;
            if (args[t].non4col_found && !non4col) {
                non4col = 1;
                memcpy(cX, args[t].cex_X, (size_t)m * sizeof(int));
                memcpy(cY, args[t].cex_Y, (size_t)m * sizeof(int));
            }
            if (args[t].best_core4 > best_c4) {
                best_c4 = args[t].best_core4;
                memcpy(cX, args[t].cex_X, (size_t)m * sizeof(int));
                memcpy(cY, args[t].cex_Y, (size_t)m * sizeof(int));
            }
            if (args[t].best_degen > best_deg ||
                (args[t].best_degen == best_deg && args[t].best_excess > best_exc) ||
                (args[t].best_degen == best_deg && args[t].best_excess == best_exc && args[t].best_core3_size > best_c3s)) {
                best_deg = args[t].best_degen;
                best_c3s = args[t].best_core3_size;
                best_c3e = args[t].best_core3_edges;
                best_exc = args[t].best_excess;
                memcpy(bX, args[t].best_X, (size_t)m * sizeof(int));
                memcpy(bY, args[t].best_Y, (size_t)m * sizeof(int));
            }
            if (args[t].both_sided_q4 > 0 && !has_both_q4) {
                has_both_q4 = 1;
                memcpy(qX, args[t].q4_X, (size_t)m * sizeof(int));
                memcpy(qY, args[t].q4_Y, (size_t)m * sizeof(int));
            } else if (args[t].q4_witnesses > 0 && !has_both_q4 && !has_any_q4) {
                has_any_q4 = 1;
                memcpy(qX, args[t].q4_X, (size_t)m * sizeof(int));
                memcpy(qY, args[t].q4_Y, (size_t)m * sizeof(int));
            }
        }
        double elapsed = now_sec() - t0;
        printf("m=%2d (%5.2fs, %9llu evals): max_degen=%d best_3core=(n=%2d, e=%2d, e-(3n-6)=%2d) max_4core=%d q4_obs=%d (both_sided=%d) non4col=%d\n",
               m, elapsed, (unsigned long long)tot_evals, best_deg, best_c3s, best_c3e,
               best_c3s >= 4 ? best_exc : 0, best_c4, tot_q4, tot_both_q4, non4col);
        if (best_c4 > 0) {
            printf("  *** 4-CORE COUNTEREXAMPLE FOUND at m=%d: ", m);
            print_word("X", cX, m); printf(" "); print_word("Y", cY, m); printf("\n");
        }
        if (non4col) {
            printf("  *** NON-4-COLOURABLE MATRIX FOUND at m=%d: ", m);
            print_word("X", cX, m); printf(" "); print_word("Y", cY, m); printf("\n");
        }
        if (has_both_q4) {
            printf("  sample both-sided q=4 obstruction: ");
            print_word("X", qX, m); printf(" "); print_word("Y", qY, m); printf("\n");
        }
        fflush(stdout);
        free(args);
        free(tids);
    }
    return 0;
}
