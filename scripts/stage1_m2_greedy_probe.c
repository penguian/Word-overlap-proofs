/*
 * Phase 1, Test 2: High-throughput C probe for M2_strong, M2_simplicial, and
 * reverse-M2 greedy 4-colouring across:
 *   1. Exhaustive all-q RGS pairs for m = 2..6 (4,333,653 pairs), and
 *   2. 8-thread heuristic search for m = 14..24 hunting for M2_strong violations,
 *      non-simplicial 3-cores, or reverse-M2 greedy 4-colouring failures.
 *
 * Compile:
 *   gcc -O3 -march=native -pthread -Wall -Wextra scripts/stage1_m2_greedy_probe.c -o scripts/stage1_m2_greedy_probe.out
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

typedef struct {
    int n_pairs;
    uint8_t u[MAX_M];
    uint8_t v[MAX_M];
} Clause;

static inline uint64_t rng_next(uint64_t *s) {
    uint64_t z = (*s += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static int uf_find(int *par, int x) {
    while (par[x] != x) {
        par[x] = par[par[x]];
        x = par[x];
    }
    return x;
}

static void uf_unite(int *par, int a, int b) {
    int ra = uf_find(par, a), rb = uf_find(par, b);
    if (ra != rb) {
        if (ra < rb) par[rb] = ra;
        else par[ra] = rb;
    }
}

typedef struct {
    int num_comp;
    int max_m2_deg;
    int core3_size;
    int non_simp;
    int greedy_fail_id;
    int greedy_fail_deg;
} ProbeRes;

static int try_reverse_m2_greedy(int nc, const int min_dist[MAX_N], const uint64_t g2_adj[MAX_N],
                                 const Clause clauses[MAX_CLAUSES], int ncl, int tie_by_deg) {
    int order[MAX_N];
    for (int i = 0; i < nc; i++) order[i] = i;
    /* Sort by ascending min_dist (reverse M2 order: boundary first, interior last) */
    for (int i = 0; i < nc; i++) {
        for (int j = i + 1; j < nc; j++) {
            int a = order[i], b = order[j];
            int swap = 0;
            if (min_dist[b] < min_dist[a]) swap = 1;
            else if (min_dist[b] == min_dist[a]) {
                if (tie_by_deg) {
                    int da = __builtin_popcountll(g2_adj[a]);
                    int db = __builtin_popcountll(g2_adj[b]);
                    if (db > da || (db == da && b < a)) swap = 1;
                } else if (b < a) {
                    swap = 1;
                }
            }
            if (swap) {
                order[i] = b; order[j] = a;
            }
        }
    }

    int col[MAX_N];
    for (int i = 0; i < nc; i++) col[i] = -1;

    for (int step = 0; step < nc; step++) {
        int v = order[step];
        uint64_t nbrs = g2_adj[v];
        int forbidden = 0;
        for (int u = 0; u < nc; u++) {
            if ((nbrs & (1ULL << u)) && col[u] >= 0) forbidden |= (1 << col[u]);
        }
        int chosen = -1;
        for (int c = 0; c < 4; c++) {
            if (forbidden & (1 << c)) continue;
            col[v] = c;
            int ok = 1;
            for (int ci = 0; ci < ncl; ci++) {
                const Clause *cl = &clauses[ci];
                if (cl->n_pairs <= 1) continue; /* already checked by g2_adj */
                int sat = 0, uncol = 0;
                for (int p = 0; p < cl->n_pairs; p++) {
                    int ca = col[cl->u[p]], cb = col[cl->v[p]];
                    if (ca >= 0 && cb >= 0) {
                        if (ca != cb) { sat = 1; break; }
                    } else {
                        uncol = 1;
                    }
                }
                if (!sat && !uncol) { ok = 0; break; }
            }
            if (ok) { chosen = c; break; }
            col[v] = -1;
        }
        if (chosen < 0) return 0;
    }
    return 1;
}

static void probe_pair(int m, const int *X, const int *Y, ProbeRes *out, int check_greedy) {
    int n = 2 * m;
    int par[MAX_N];
    for (int i = 0; i < n; i++) par[i] = i;

    uint8_t bit[4][MAX_M];
    for (int E = 0; E < 4; E++) {
        const int *U = (E == 0 || E == 1) ? X : Y;
        const int *V = (E == 0 || E == 2) ? X : Y;
        int u_off = (E == 0 || E == 1) ? 0 : m;
        int v_off = (E == 0 || E == 2) ? 0 : m;
        for (int s = 0; s < m; s++) {
            int ok = 1;
            for (int j = 0; j < m - s; j++) {
                if (U[s + j] != V[j]) { ok = 0; break; }
            }
            bit[E][s] = (uint8_t)ok;
            if (ok) {
                for (int j = 0; j < m - s; j++) uf_unite(par, u_off + s + j, v_off + j);
            }
        }
    }

    int r2id[MAX_N];
    for (int i = 0; i < n; i++) r2id[i] = -1;
    int comp_of[MAX_N], nc = 0;
    for (int i = 0; i < n; i++) {
        int r = uf_find(par, i);
        if (r2id[r] < 0) r2id[r] = nc++;
        comp_of[i] = r2id[r];
    }

    int min_dist[MAX_N];
    for (int i = 0; i < nc; i++) min_dist[i] = m;
    for (int i = 0; i < n; i++) {
        int pos = i % m;
        int d = pos < (m - 1 - pos) ? pos : (m - 1 - pos);
        int c = comp_of[i];
        if (d < min_dist[c]) min_dist[c] = d;
    }

    uint64_t g2_adj[MAX_N];
    memset(g2_adj, 0, (size_t)nc * sizeof(uint64_t));
    Clause clauses[MAX_CLAUSES];
    int ncl = 0;

    for (int E = 0; E < 4; E++) {
        int u_off = (E == 0 || E == 1) ? 0 : m;
        int v_off = (E == 0 || E == 2) ? 0 : m;
        for (int s = 0; s < m; s++) {
            if (bit[E][s]) continue;
            Clause cl;
            cl.n_pairs = 0;
            for (int j = 0; j < m - s; j++) {
                int cu = comp_of[u_off + s + j], cv = comp_of[v_off + j];
                if (cu == cv) continue;
                uint8_t a = (uint8_t)(cu < cv ? cu : cv);
                uint8_t b = (uint8_t)(cu < cv ? cv : cu);
                int dup = 0;
                for (int p = 0; p < cl.n_pairs; p++) {
                    if (cl.u[p] == a && cl.v[p] == b) { dup = 1; break; }
                }
                if (!dup) { cl.u[cl.n_pairs] = a; cl.v[cl.n_pairs] = b; cl.n_pairs++; }
            }
            if (cl.n_pairs == 1) {
                g2_adj[cl.u[0]] |= (1ULL << cl.v[0]);
                g2_adj[cl.v[0]] |= (1ULL << cl.u[0]);
            }
            if (check_greedy && cl.n_pairs > 1) clauses[ncl++] = cl;
        }
    }

    out->num_comp = nc;
    /* Subset-free exact equivalence of M2_strong: max_v |{u in G2(v) : minDist(u) <= minDist(v)}| */
    int max_m2 = 0;
    for (int v = 0; v < nc; v++) {
        int dv = min_dist[v], cnt = 0;
        uint64_t mask = g2_adj[v];
        while (mask) {
            int u = __builtin_ctzll(mask);
            mask &= mask - 1ULL;
            if (min_dist[u] <= dv) cnt++;
        }
        if (cnt > max_m2) max_m2 = cnt;
    }
    out->max_m2_deg = max_m2;

    /* 3-core & M2 simplicial check */
    uint64_t c3 = (nc == 64) ? ~0ULL : ((1ULL << nc) - 1ULL);
    int changed = 1;
    while (changed) {
        changed = 0;
        for (int v = 0; v < nc; v++) {
            if ((c3 & (1ULL << v)) && __builtin_popcountll(g2_adj[v] & c3) < 3) {
                c3 &= ~(1ULL << v);
                changed = 1;
            }
        }
    }
    out->core3_size = __builtin_popcountll(c3);
    out->non_simp = 0;
    if (c3) {
        int dmax = -1;
        for (int v = 0; v < nc; v++) if ((c3 & (1ULL << v)) && min_dist[v] > dmax) dmax = min_dist[v];
        for (int v = 0; v < nc; v++) {
            if ((c3 & (1ULL << v)) && min_dist[v] == dmax) {
                uint64_t nb_mask = g2_adj[v] & c3;
                int nb[MAX_N], k = 0;
                while (nb_mask) {
                    int u = __builtin_ctzll(nb_mask);
                    nb_mask &= nb_mask - 1ULL;
                    nb[k++] = u;
                }
                for (int i = 0; i < k; i++) {
                    for (int j = i + 1; j < k; j++) {
                        if (!(g2_adj[nb[i]] & (1ULL << nb[j]))) out->non_simp = 1;
                    }
                }
            }
        }
    }

    if (check_greedy) {
        out->greedy_fail_id = !try_reverse_m2_greedy(nc, min_dist, g2_adj, clauses, ncl, 0);
        out->greedy_fail_deg = !try_reverse_m2_greedy(nc, min_dist, g2_adj, clauses, ncl, 1);
    } else {
        out->greedy_fail_id = 0;
        out->greedy_fail_deg = 0;
    }
}

static void print_pair(const char *tag, int m, const int *X, const int *Y) {
    printf("  %s X=", tag);
    for (int i = 0; i < m; i++) printf("%d", X[i]);
    printf(" Y=");
    for (int i = 0; i < m; i++) printf("%d", Y[i]);
    printf("\n");
}

typedef struct {
    int tid, n_threads, m;
    uint64_t tot, m2_vio, core3_cnt, non_simp_cnt, gfail_id, gfail_deg;
    int max_m2;
    int has_gfail, gX[MAX_M], gY[MAX_M];
    int has_nsimp, nsX[MAX_M], nsY[MAX_M];
} ExhArg;

static const int PREFS[15][4] = {
    {0,0,0,0},{0,0,0,1},{0,0,1,0},{0,0,1,1},{0,0,1,2},
    {0,1,0,0},{0,1,0,1},{0,1,0,2},{0,1,1,0},{0,1,1,1},
    {0,1,1,2},{0,1,2,0},{0,1,2,1},{0,1,2,2},{0,1,2,3}
};

static void exh_dfs(ExhArg *ea, int pos, int mx, int *W) {
    int m = ea->m;
    if (pos == 2 * m) {
        int same = 1;
        for (int i = 0; i < m; i++) if (W[i] != W[m + i]) { same = 0; break; }
        if (same) return;
        ea->tot++;
        ProbeRes pr;
        probe_pair(m, W, W + m, &pr, 1);
        if (pr.max_m2_deg > ea->max_m2) ea->max_m2 = pr.max_m2_deg;
        if (pr.max_m2_deg >= 4) ea->m2_vio++;
        if (pr.core3_size > 0) ea->core3_cnt++;
        if (pr.non_simp) {
            ea->non_simp_cnt++;
            if (!ea->has_nsimp) {
                ea->has_nsimp = 1;
                memcpy(ea->nsX, W, (size_t)m * sizeof(int));
                memcpy(ea->nsY, W + m, (size_t)m * sizeof(int));
            }
        }
        if (pr.greedy_fail_id) ea->gfail_id++;
        if (pr.greedy_fail_deg) {
            ea->gfail_deg++;
            if (!ea->has_gfail) {
                ea->has_gfail = 1;
                memcpy(ea->gX, W, (size_t)m * sizeof(int));
                memcpy(ea->gY, W + m, (size_t)m * sizeof(int));
            }
        }
        return;
    }
    for (int c = 0; c <= mx; c++) {
        W[pos] = c;
        exh_dfs(ea, pos + 1, c == mx ? mx + 1 : mx, W);
    }
}

static void *exh_worker(void *p) {
    ExhArg *ea = (ExhArg *)p;
    int W[MAX_N];
    for (int pid = ea->tid; pid < 15; pid += ea->n_threads) {
        int mx = 0;
        for (int i = 0; i < 4; i++) {
            W[i] = PREFS[pid][i];
            if (W[i] + 1 > mx) mx = W[i] + 1;
        }
        exh_dfs(ea, 4, mx, W);
    }
    return NULL;
}

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}

typedef struct {
    int tid, m;
    double deadline;
    uint64_t seed, evals;
    int max_m2, best_c3, m2_vios, non_simps, gf_id, gf_deg;
    int m2X[MAX_M], m2Y[MAX_M], gfX[MAX_M], gfY[MAX_M], nsX[MAX_M], nsY[MAX_M];
} HeurArg;

static void *heur_worker(void *p) {
    HeurArg *ha = (HeurArg *)p;
    int m = ha->m;
    uint64_t rng = ha->seed;
    int X[MAX_M], Y[MAX_M], nX[MAX_M], nY[MAX_M];
    ProbeRes pr;

    for (;;) {
        int q = 5 + (int)(rng_next(&rng) % 5);
        for (int i = 0; i < m; i++) {
            X[i] = (int)(rng_next(&rng) % (uint32_t)q);
            Y[i] = (int)(rng_next(&rng) % (uint32_t)q);
        }
        int cur_score = -100;
        for (int step = 0; step < 1200; step++) {
            if ((ha->evals & 1023ULL) == 0ULL && now_sec() >= ha->deadline) return NULL;
            memcpy(nX, X, (size_t)m * sizeof(int));
            memcpy(nY, Y, (size_t)m * sizeof(int));
            uint32_t mv = (uint32_t)(rng_next(&rng) % 100);
            if (mv < 65) {
                if (rng_next(&rng) & 1) nX[rng_next(&rng) % (uint32_t)m] = (int)(rng_next(&rng) % (uint32_t)q);
                else nY[rng_next(&rng) % (uint32_t)m] = (int)(rng_next(&rng) % (uint32_t)q);
            } else {
                int s = 1 + (int)(rng_next(&rng) % (uint32_t)(m - 1));
                int E = (int)(rng_next(&rng) % 4);
                int *U = (E == 0 || E == 1) ? nX : nY;
                int *V = (E == 0 || E == 2) ? nX : nY;
                for (int j = 0; j < m - s; j++) {
                    if ((rng_next(&rng) % 4) != 0) U[s + j] = V[j];
                }
            }
            int eq = 1;
            for (int i = 0; i < m; i++) if (nX[i] != nY[i]) { eq = 0; break; }
            if (eq) continue;

            int check_g = ((ha->evals & 15ULL) == 0ULL);
            probe_pair(m, nX, nY, &pr, check_g);
            ha->evals++;
            if (pr.max_m2_deg > ha->max_m2) ha->max_m2 = pr.max_m2_deg;
            if (pr.max_m2_deg >= 4 && !ha->m2_vios) {
                ha->m2_vios = 1;
                memcpy(ha->m2X, nX, (size_t)m * sizeof(int));
                memcpy(ha->m2Y, nY, (size_t)m * sizeof(int));
            }
            if (pr.core3_size > ha->best_c3) ha->best_c3 = pr.core3_size;
            if (pr.non_simp && !ha->non_simps) {
                ha->non_simps = 1;
                memcpy(ha->nsX, nX, (size_t)m * sizeof(int));
                memcpy(ha->nsY, nY, (size_t)m * sizeof(int));
            }
            if (pr.greedy_fail_id) ha->gf_id++;
            if (pr.greedy_fail_deg) {
                ha->gf_deg++;
                if (ha->gf_deg == 1) {
                    memcpy(ha->gfX, nX, (size_t)m * sizeof(int));
                    memcpy(ha->gfY, nY, (size_t)m * sizeof(int));
                }
            }
            int ns = pr.max_m2_deg * 1000 + pr.core3_size * 50 + pr.non_simp * 500;
            if (ns >= cur_score || (rng_next(&rng) % 100) < 15) {
                memcpy(X, nX, (size_t)m * sizeof(int));
                memcpy(Y, nY, (size_t)m * sizeof(int));
                cur_score = ns;
            }
        }
    }
}

int main(void) {
    printf("Stage 1 Test 2a: Exhaustive all-q check (M2_strong, M2_simplicial, reverse-M2 greedy), m=2..6\n");
    fflush(stdout);
    for (int m = 2; m <= 6; m++) {
        int nt = 4;
        ExhArg *args = calloc((size_t)nt, sizeof(ExhArg));
        pthread_t *tids = calloc((size_t)nt, sizeof(pthread_t));
        for (int t = 0; t < nt; t++) {
            args[t].tid = t; args[t].n_threads = nt; args[t].m = m;
            pthread_create(&tids[t], NULL, exh_worker, &args[t]);
        }
        uint64_t tot = 0, m2v = 0, c3c = 0, nsc = 0, gfi = 0, gfd = 0;
        int mm2 = 0, hg = 0, hns = 0, gX[MAX_M], gY[MAX_M], nsX[MAX_M], nsY[MAX_M];
        for (int t = 0; t < nt; t++) {
            pthread_join(tids[t], NULL);
            tot += args[t].tot; m2v += args[t].m2_vio; c3c += args[t].core3_cnt;
            nsc += args[t].non_simp_cnt; gfi += args[t].gfail_id; gfd += args[t].gfail_deg;
            if (args[t].max_m2 > mm2) mm2 = args[t].max_m2;
            if (args[t].has_gfail && !hg) { hg = 1; memcpy(gX, args[t].gX, (size_t)m*sizeof(int)); memcpy(gY, args[t].gY, (size_t)m*sizeof(int)); }
            if (args[t].has_nsimp && !hns) { hns = 1; memcpy(nsX, args[t].nsX, (size_t)m*sizeof(int)); memcpy(nsY, args[t].nsY, (size_t)m*sizeof(int)); }
        }
        printf("m=%d (pairs=%7llu): max_M2=%d (vios=%llu), core3=%5llu (non_simp=%llu), greedy_fail=(id:%llu, deg:%llu)\n",
               m, (unsigned long long)tot, mm2, (unsigned long long)m2v, (unsigned long long)c3c,
               (unsigned long long)nsc, (unsigned long long)gfi, (unsigned long long)gfd);
        if (hns) print_pair("non_simplicial:", m, nsX, nsY);
        if (hg) print_pair("greedy_fail_deg:", m, gX, gY);
        fflush(stdout);
        free(args); free(tids);
    }

    printf("\nStage 1 Test 2b: 8-thread heuristic search (m=14..24, 3.0s/m)\n");
    for (int m = 14; m <= 24; m++) {
        int nt = 8;
        double deadline = now_sec() + 3.0;
        HeurArg *args = calloc((size_t)nt, sizeof(HeurArg));
        pthread_t *tids = calloc((size_t)nt, sizeof(pthread_t));
        for (int t = 0; t < nt; t++) {
            args[t].tid = t; args[t].m = m; args[t].deadline = deadline;
            args[t].seed = 0x9988776655443322ULL ^ ((uint64_t)m * 1000033ULL + (uint64_t)t * 7919ULL);
            pthread_create(&tids[t], NULL, heur_worker, &args[t]);
        }
        uint64_t evals = 0;
        int mm2 = 0, bc3 = 0, m2v = 0, nsv = 0, gfi = 0, gfd = 0;
        int m2X[MAX_M], m2Y[MAX_M], nsX[MAX_M], nsY[MAX_M], gfX[MAX_M], gfY[MAX_M];
        for (int t = 0; t < nt; t++) {
            pthread_join(tids[t], NULL);
            evals += args[t].evals;
            if (args[t].max_m2 > mm2) mm2 = args[t].max_m2;
            if (args[t].best_c3 > bc3) bc3 = args[t].best_c3;
            if (args[t].m2_vios && !m2v) { m2v = 1; memcpy(m2X, args[t].m2X, (size_t)m*sizeof(int)); memcpy(m2Y, args[t].m2Y, (size_t)m*sizeof(int)); }
            if (args[t].non_simps && !nsv) { nsv = 1; memcpy(nsX, args[t].nsX, (size_t)m*sizeof(int)); memcpy(nsY, args[t].nsY, (size_t)m*sizeof(int)); }
            gfi += args[t].gf_id; gfd += args[t].gf_deg;
            if (args[t].gf_deg > 0 && gfd == args[t].gf_deg) { memcpy(gfX, args[t].gfX, (size_t)m*sizeof(int)); memcpy(gfY, args[t].gfY, (size_t)m*sizeof(int)); }
        }
        printf("m=%2d (%9llu evals): max_M2=%d (vios=%d) best_core3=%d non_simp=%d greedy_fail=(id:%d, deg:%d)\n",
               m, (unsigned long long)evals, mm2, m2v, bc3, nsv, gfi, gfd);
        if (m2v) print_pair("*** M2_strong CEX:", m, m2X, m2Y);
        if (nsv) print_pair("non_simplicial:", m, nsX, nsY);
        if (gfd > 0) print_pair("greedy_fail_deg:", m, gfX, gfY);
        fflush(stdout);
        free(args); free(tids);
    }
    return 0;
}
