/*
 * Stage 0 hypergraph gap search: compare chi(G_2(M)) vs chi(H(M)) across
 * (1) exhaustive all-q RGS enumeration for m = 2..6 (up to Bell(12) = 4,213,597), and
 * (2) 4-thread heuristic search for m = 7..18 hunting for chi(G_2(M)) < chi(H(M)),
 *     especially any chi(G_2(M)) <= 3 < 4 <= chi(H(M)).
 *
 * Compile:
 *   gcc -O3 -march=native -pthread -Wall -Wextra scripts/stage0_gap_search.c -o scripts/stage0_gap_search.out
 */

#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <pthread.h>

#define MAX_M 20
#define MAX_N (2 * MAX_M)
#define MAX_CLAUSES (4 * MAX_M)

typedef struct {
    int n_pairs;
    uint8_t u[MAX_M];
    uint8_t v[MAX_M];
} Clause;

typedef struct {
    int num_comp;
    int num_clauses;
    Clause clauses[MAX_CLAUSES];
    uint64_t g2_adj[MAX_N];
    int color[MAX_N];
    int order[MAX_N];
    int k_colors;
    int check_clauses;
} Solver;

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

static int check_partial_clauses(const Solver *sv) {
    for (int ci = 0; ci < sv->num_clauses; ci++) {
        const Clause *cl = &sv->clauses[ci];
        int sat = 0, uncol = 0;
        for (int p = 0; p < cl->n_pairs; p++) {
            int cu = sv->color[cl->u[p]];
            int cv = sv->color[cl->v[p]];
            if (cu >= 0 && cv >= 0) {
                if (cu != cv) { sat = 1; break; }
            } else {
                uncol = 1;
            }
        }
        if (!sat && !uncol) return 0;
    }
    return 1;
}

static int dfs_color(Solver *sv, int depth, int max_used) {
    if (depth == sv->num_comp) return 1;
    int v = sv->order[depth];
    uint64_t used = 0, nbrs = sv->g2_adj[v];
    for (int u = 0; u < sv->num_comp; u++) {
        if ((nbrs & (1ULL << u)) && sv->color[u] >= 0) {
            used |= (1ULL << sv->color[u]);
        }
    }
    int lim = max_used + 1;
    if (lim >= sv->k_colors) lim = sv->k_colors - 1;
    for (int c = 0; c <= lim; c++) {
        if (used & (1ULL << c)) continue;
        sv->color[v] = c;
        if (!sv->check_clauses || check_partial_clauses(sv)) {
            int nm = (c > max_used) ? c : max_used;
            if (dfs_color(sv, depth + 1, nm)) return 1;
        }
        sv->color[v] = -1;
    }
    return 0;
}

static int is_k_colorable(int nc, const uint64_t g2_adj[MAX_N],
                          const Clause clauses[MAX_CLAUSES], int ncl,
                          int k, int with_clauses) {
    if (with_clauses) {
        for (int i = 0; i < ncl; i++) if (clauses[i].n_pairs == 0) return 0;
    }
    Solver sv;
    sv.num_comp = nc;
    sv.num_clauses = with_clauses ? ncl : 0;
    if (with_clauses) memcpy(sv.clauses, clauses, (size_t)ncl * sizeof(Clause));
    memcpy(sv.g2_adj, g2_adj, (size_t)nc * sizeof(uint64_t));
    sv.k_colors = k;
    sv.check_clauses = with_clauses;
    for (int i = 0; i < nc; i++) {
        sv.color[i] = -1;
        sv.order[i] = i;
    }
    for (int i = 0; i < nc; i++) {
        int best = i, best_d = __builtin_popcountll(g2_adj[sv.order[i]]);
        for (int j = i + 1; j < nc; j++) {
            int d = __builtin_popcountll(g2_adj[sv.order[j]]);
            if (d > best_d) { best = j; best_d = d; }
        }
        int tmp = sv.order[i]; sv.order[i] = sv.order[best]; sv.order[best] = tmp;
    }
    return dfs_color(&sv, 0, -1);
}

static void eval_chi_pair(int m, const int *X, const int *Y, int *out_chi_g2, int *out_chi_h, int *out_nc, int *out_g2e) {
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
            clauses[ncl++] = cl;
        }
    }

    int edge2 = 0;
    for (int i = 0; i < nc; i++) edge2 += __builtin_popcountll(g2_adj[i]);

    int cg2 = 5;
    for (int k = 1; k <= 4; k++) {
        if (is_k_colorable(nc, g2_adj, clauses, ncl, k, 0)) { cg2 = k; break; }
    }
    int ch = 5;
    for (int k = cg2; k <= 4; k++) {
        if (is_k_colorable(nc, g2_adj, clauses, ncl, k, 1)) { ch = k; break; }
    }

    *out_chi_g2 = cg2;
    *out_chi_h = ch;
    *out_nc = nc;
    *out_g2e = edge2 / 2;
}

typedef struct {
    int tid;
    int n_threads;
    int m;
    uint64_t total;
    uint64_t grid[6][6];
    int has_gap[6][6];
    int ex_X[6][6][MAX_M], ex_Y[6][6][MAX_M];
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
        ea->total++;
        int cg2, ch, nc, g2e;
        eval_chi_pair(m, W, W + m, &cg2, &ch, &nc, &g2e);
        ea->grid[cg2][ch]++;
        if (ch > cg2 && !ea->has_gap[cg2][ch]) {
            ea->has_gap[cg2][ch] = 1;
            memcpy(ea->ex_X[cg2][ch], W, (size_t)m * sizeof(int));
            memcpy(ea->ex_Y[cg2][ch], W + m, (size_t)m * sizeof(int));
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

static void run_exhaustive(int m_min, int m_max, int n_threads) {
    printf("Stage 0 exhaustive all-q gap check (chi(G_2) vs chi(H)), m=%d..%d\n", m_min, m_max);
    for (int m = m_min; m <= m_max; m++) {
        ExhArg *args = calloc((size_t)n_threads, sizeof(ExhArg));
        pthread_t *tids = calloc((size_t)n_threads, sizeof(pthread_t));
        for (int t = 0; t < n_threads; t++) {
            args[t].tid = t; args[t].n_threads = n_threads; args[t].m = m;
            pthread_create(&tids[t], NULL, exh_worker, &args[t]);
        }
        uint64_t tot = 0, grid[6][6] = {{0}};
        int has_gap[6][6] = {{0}}, ex_X[6][6][MAX_M], ex_Y[6][6][MAX_M];
        for (int t = 0; t < n_threads; t++) {
            pthread_join(tids[t], NULL);
            tot += args[t].total;
            for (int a = 1; a <= 5; a++) {
                for (int b = 1; b <= 5; b++) {
                    grid[a][b] += args[t].grid[a][b];
                    if (args[t].has_gap[a][b] && !has_gap[a][b]) {
                        has_gap[a][b] = 1;
                        memcpy(ex_X[a][b], args[t].ex_X[a][b], (size_t)m * sizeof(int));
                        memcpy(ex_Y[a][b], args[t].ex_Y[a][b], (size_t)m * sizeof(int));
                    }
                }
            }
        }
        printf("m=%d (valid RGS pairs=%llu): eq=%llu, gap(H>G2)={",
               m, (unsigned long long)tot,
               (unsigned long long)(grid[1][1] + grid[2][2] + grid[3][3] + grid[4][4]));
        int first = 1;
        for (int a = 1; a <= 5; a++) {
            for (int b = a + 1; b <= 5; b++) {
                if (grid[a][b] > 0) {
                    if (!first) printf(", ");
                    printf("(%d->%d): %llu", a, b, (unsigned long long)grid[a][b]);
                    first = 0;
                }
            }
        }
        printf("}\n");
        for (int a = 1; a <= 4; a++) {
            for (int b = a + 1; b <= 5; b++) {
                if (has_gap[a][b]) {
                    printf("  example (chi(G2)=%d, chi(H)=%d): X=", a, b);
                    for (int i = 0; i < m; i++) printf("%d", ex_X[a][b][i]);
                    printf(" Y=");
                    for (int i = 0; i < m; i++) printf("%d", ex_Y[a][b][i]);
                    printf("\n");
                }
            }
        }
        fflush(stdout);
        free(args); free(tids);
    }
}

typedef struct {
    int tid, m, evals, gap_3_4, gap_2_4, gap_any, non4;
    double deadline;
    uint64_t seed;
    int best_X[MAX_M], best_Y[MAX_M], best_cg2, best_ch;
} HeurArg;

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}

static void *heur_worker(void *p) {
    HeurArg *ha = (HeurArg *)p;
    int m = ha->m;
    uint64_t rng = ha->seed;
    int X[MAX_M], Y[MAX_M], nX[MAX_M], nY[MAX_M];
    ha->best_cg2 = 4; ha->best_ch = 1;

    for (;;) {
        int q = 3 + (int)(rng_next(&rng) % 5);
        for (int i = 0; i < m; i++) {
            X[i] = (int)(rng_next(&rng) % (uint32_t)q);
            Y[i] = (int)(rng_next(&rng) % (uint32_t)q);
        }
        int cur_score = -100;
        for (int step = 0; step < 600; step++) {
            if ((ha->evals & 255) == 0 && now_sec() >= ha->deadline) return NULL;
            memcpy(nX, X, (size_t)m * sizeof(int));
            memcpy(nY, Y, (size_t)m * sizeof(int));
            if ((rng_next(&rng) % 4) == 0) {
                int s = 1 + (int)(rng_next(&rng) % (uint32_t)(m - 1));
                int E = (int)(rng_next(&rng) % 4);
                int *U = (E == 0 || E == 1) ? nX : nY;
                int *V = (E == 0 || E == 2) ? nX : nY;
                for (int j = 0; j < m - s; j++) {
                    if ((rng_next(&rng) % 3) != 0) U[s + j] = V[j];
                }
            } else {
                if (rng_next(&rng) & 1) nX[rng_next(&rng) % (uint32_t)m] = (int)(rng_next(&rng) % (uint32_t)q);
                else nY[rng_next(&rng) % (uint32_t)m] = (int)(rng_next(&rng) % (uint32_t)q);
            }
            int eq = 1;
            for (int i = 0; i < m; i++) if (nX[i] != nY[i]) { eq = 0; break; }
            if (eq) continue;
            int cg2, ch, nc, g2e;
            eval_chi_pair(m, nX, nY, &cg2, &ch, &nc, &g2e);
            ha->evals++;
            if (ch >= 5) ha->non4++;
            if (ch > cg2) {
                ha->gap_any++;
                if (ch == 4 && cg2 <= 3) ha->gap_3_4++;
                if (ch == 4 && cg2 <= 2) ha->gap_2_4++;
                if ((ch - cg2) > (ha->best_ch - ha->best_cg2) ||
                    ((ch - cg2) == (ha->best_ch - ha->best_cg2) && ch > ha->best_ch)) {
                    ha->best_ch = ch; ha->best_cg2 = cg2;
                    memcpy(ha->best_X, nX, (size_t)m * sizeof(int));
                    memcpy(ha->best_Y, nY, (size_t)m * sizeof(int));
                }
            }
            int ns = (ch - cg2) * 100 + ch * 10 - g2e;
            if (ns >= cur_score || (rng_next(&rng) % 100) < 15) {
                memcpy(X, nX, (size_t)m * sizeof(int));
                memcpy(Y, nY, (size_t)m * sizeof(int));
                cur_score = ns;
            }
        }
    }
}

static void run_heuristic(int m_min, int m_max, double sec_per_m, int n_threads) {
    printf("Stage 0 heuristic gap hunt: m=%d..%d, %.1fs/m, %d threads\n", m_min, m_max, sec_per_m, n_threads);
    for (int m = m_min; m <= m_max; m++) {
        double deadline = now_sec() + sec_per_m;
        HeurArg *args = calloc((size_t)n_threads, sizeof(HeurArg));
        pthread_t *tids = calloc((size_t)n_threads, sizeof(pthread_t));
        for (int t = 0; t < n_threads; t++) {
            args[t].tid = t; args[t].m = m; args[t].deadline = deadline;
            args[t].seed = 0xabcdef1234567890ULL ^ ((uint64_t)m * 100003ULL + (uint64_t)t * 9973ULL);
            pthread_create(&tids[t], NULL, heur_worker, &args[t]);
        }
        int tot_evals = 0, tot_gap = 0, g34 = 0, g24 = 0, n4 = 0;
        int bc2 = 4, bch = 1, bX[MAX_M], bY[MAX_M];
        for (int t = 0; t < n_threads; t++) {
            pthread_join(tids[t], NULL);
            tot_evals += args[t].evals;
            tot_gap += args[t].gap_any;
            g34 += args[t].gap_3_4;
            g24 += args[t].gap_2_4;
            n4 += args[t].non4;
            if ((args[t].best_ch - args[t].best_cg2) > (bch - bc2) ||
                ((args[t].best_ch - args[t].best_cg2) == (bch - bc2) && args[t].best_ch > bch)) {
                bch = args[t].best_ch; bc2 = args[t].best_cg2;
                memcpy(bX, args[t].best_X, (size_t)m * sizeof(int));
                memcpy(bY, args[t].best_Y, (size_t)m * sizeof(int));
            }
        }
        printf("m=%2d (%7d evals): gap_hits=%5d, (G2<=3,H=4)=%4d, (G2<=2,H=4)=%3d, non4=%d",
               m, tot_evals, tot_gap, g34, g24, n4);
        if (bch > bc2) {
            printf(" | best (%d->%d): X=", bc2, bch);
            for (int i = 0; i < m; i++) printf("%d", bX[i]);
            printf(" Y=");
            for (int i = 0; i < m; i++) printf("%d", bY[i]);
        }
        printf("\n");
        fflush(stdout);
        free(args); free(tids);
    }
}

int main(int argc, char **argv) {
    int mode_exh = 0, mode_heur = 0, threads = 4;
    int m_min = 2, m_max = 6;
    double secs = 2.0;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--exhaustive") == 0) mode_exh = 1;
        else if (strcmp(argv[i], "--heuristic") == 0) mode_heur = 1;
        else if (strcmp(argv[i], "--m-min") == 0 && i + 1 < argc) m_min = atoi(argv[++i]);
        else if (strcmp(argv[i], "--m-max") == 0 && i + 1 < argc) m_max = atoi(argv[++i]);
        else if (strcmp(argv[i], "--seconds") == 0 && i + 1 < argc) secs = atof(argv[++i]);
        else if (strcmp(argv[i], "--threads") == 0 && i + 1 < argc) threads = atoi(argv[++i]);
    }
    if (!mode_exh && !mode_heur) {
        run_exhaustive(2, 6, threads);
        run_heuristic(7, 16, secs, threads);
    } else {
        if (mode_exh) run_exhaustive(m_min, m_max, threads);
        if (mode_heur) run_heuristic(m_min, m_max, secs, threads);
    }
    return 0;
}
