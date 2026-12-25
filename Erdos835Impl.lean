/-
Copyright 2026 The Formal Conjectures Authors, Tyler Wildberger, and Anugya Sood.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos835Impl.Defs
public import Erdos835Impl.Structure
public import Erdos835Impl.CompositeOdd
public import Erdos835Impl.CaseK4
public import Erdos835Impl.CaseK6

/-!
# Erdős Problem 835 — Universal Complement-Invariance & Known Small Cases (`Erdos835Impl.lean`)

Combines:
1. Universal Complement-Invariance & Large-Set Steiner Partition (`Erdos835Impl.Structure`):
   for all $k \ge 2$, every proper $(k+1)$-coloring $C$ of $J(2k, k)$ forces $k$ even,
   $C(B^c) = C(B)$ for all $k$-subsets $B$, and partitions $\binom{[2k]}{k}$ into $k+1$
   complement-closed Steiner systems $S(k-1, k, 2k)$ with $x_0 = 1, x_1 = 0, x_{k-1} = 0, x_k = 1$.
2. Composite & Odd Divisibility Obstructions (`Erdos835Impl.CompositeOdd`):
   $\chi(J(2k, k)) > k + 1$ whenever $k > 2$ and $k + 1$ is composite (or $k$ is odd),
   resolving $k \in \{3, 5, 7, 8, 9, \dots\}$ with `0 decide` and `0 native_decide`.
3. Even Prime-Minus-One Cases $k = 4$ (`Erdos835Impl.CaseK4`, 3-leaf $4$-cycle parity contradiction)
   and $k = 6$ (`Erdos835Impl.CaseK6`, $B_0 / B_0^c$ $1$-factorization reduction in pure kernel),
   proving the two uncontested theorems in `FormalConjectures/ErdosProblems/835.lean`:
   - `chromaticNumber_johnson_2k_k_lower_bound` (`3 ≤ k ≤ 8 → k + 1 < χ(J(2k, k))`)
   - `johnsonGraph_2k_k_chromaticNumber_known_cases` (`3 ≤ k ≤ 8 → χ(J(2k, k)) > k + 1`)
   with `0 sorry` and `0 native_decide`.
-/

@[expose] public section

namespace Erdos835Impl

open Finset SimpleGraph SimpleGraphImpl
open scoped Nat

/-- It is known that for $3 \le k \le 8$, the chromatic number of $J(2k, k)$ is greater than
$k + 1$ (`FormalConjectures/ErdosProblems/835.lean`, `0 sorry`, `0 native_decide`). -/
theorem chromaticNumber_johnson_2k_k_lower_bound {k : ℕ} (hk : 3 ≤ k) (hk' : k ≤ 8) :
    (k + 1 : ℕ∞) < J(2 * k, k).chromaticNumber := by
  have hkcases : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
  rcases hkcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact johnson_chromaticNumber_odd 3 (by omega) ⟨1, by omega⟩
  · exact chromaticNumber_johnson_8_4
  · exact johnson_chromaticNumber_odd 5 (by omega) ⟨2, by omega⟩
  · exact chromaticNumber_johnson_12_6
  · exact johnson_chromaticNumber_odd 7 (by omega) ⟨3, by omega⟩
  · refine johnson_chromaticNumber_composite 8 (by omega) ⟨by omega, ?_⟩
    intro h9
    have hdvd : 3 ∣ 9 := ⟨3, by norm_num⟩
    rcases h9.eq_one_or_self_of_dvd 3 hdvd with h | h <;> omega

/-- Explicit-`k` variant in `FormalConjectures/ErdosProblems/835.lean` (`0 sorry`, `0 native_decide`). -/
theorem johnsonGraph_2k_k_chromaticNumber_known_cases (k : ℕ) (hk : 3 ≤ k) (hk' : k ≤ 8) :
    J(2 * k, k).chromaticNumber > k + 1 :=
  chromaticNumber_johnson_2k_k_lower_bound hk hk'

/-- Corollary: `¬ Property k` for all $3 \le k \le 8$. -/
theorem not_property_of_three_le_le_eight {k : ℕ} (hk : 3 ≤ k) (hk' : k ≤ 8) :
    ¬ Property k := by
  intro hp
  have heq := (property_iff_chromaticNumber k (by omega)).2 hp
  have hlt := chromaticNumber_johnson_2k_k_lower_bound hk hk'
  rw [heq] at hlt
  exact lt_irrefl _ hlt

end Erdos835Impl
