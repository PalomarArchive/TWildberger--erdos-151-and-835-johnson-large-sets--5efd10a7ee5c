# Erdős Problems #151 and #835: Clique-Transversal Bounds & Complement-Invariant Johnson Large-Set Obstructions

**Authors:** Tyler Wildberger (ORCID: `0009-0004-8896-0539`) & Anugya Sood (Department of Philosophy, The Hebrew University of Jerusalem; ORCID: `0009-0007-0497-5998`)

Unconditional **Lean `v4.36.0`** formalization over stock **Mathlib** (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
with `0 sorry`, `0 admit`, `0 native_decide`, and strictly standard axioms `[propext, Classical.choice, Quot.sound]`:

1. **Erdős Problem #835 (`FormalConjectures/ErdosProblems/835.lean`):**
   - `Erdos835.johnsonGraph_2k_k_chromaticNumber_known_cases` & `Erdos835.chromaticNumber_johnson_2k_k_lower_bound` (`3 ≤ k ≤ 8 → k + 1 < χ(J(2k, k))`)
   - `Erdos835.johnson_chromaticNumber_composite` & `Erdos835.johnson_chromaticNumber_odd`
   - Proved via the universal integer inclusion-exclusion equation $(k + 1) x_0 = k(-1)^k + 1$ (forcing complement-invariance $C(B^c) = C(B)$ and Large-Set Steiner partition $LS(k-1, k, 2k)$), a `0 decide` $4$-cycle sign-parity argument at $k = 4$, and a `Fin 6` syntheme-total $1$-factorization correspondence reduction at $k = 6$.
2. **Erdős Problem #151 (`FormalConjectures/ErdosProblems/151.lean`):**
   - `Erdos151.erdos_151.variants.cliqueFree_three` & `Erdos151.erdos_151.variants.sqrt_bound`
   - `Erdos151.erdos_151_erdos_gallai_tuza_triangular` ($k(k+1) \le 2n \implies \tau(G) \le n - k$), `Erdos151.erdos_151_sharp_cliqueFree_three`, and `Erdos151.erdos_151_small_regimes` ($n \le 8$ and $10 \le n \le 13$).

## Build & Verification

```bash
lake build Challenge Solution Audit
lake env leanchecker --fresh Solution
```
