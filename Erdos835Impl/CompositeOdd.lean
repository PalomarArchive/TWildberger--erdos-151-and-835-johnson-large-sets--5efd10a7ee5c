/-
Copyright 2026 The Formal Conjectures Authors, Tyler Wildberger, and Anugya Sood.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos835Impl.Structure
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Composite & Odd Obstructions (`Erdos835Impl/CompositeOdd.lean`)

Zero-computation (`0 decide`, `0 native_decide`, `0 sorry`) proofs of:
- `johnson_chromaticNumber_composite`: $\forall k > 2, (k+1)\text{ composite} \implies k+1 < \chi(J(2k, k))$
- `johnson_chromaticNumber_odd`: $\forall k > 2, \mathrm{Odd}\ k \implies k+1 < \chi(J(2k, k))$
- `johnsonGraph_18_9_chromaticNumber`: $9 + 1 < \chi(J(18, 9))$
-/

@[expose] public section

namespace Erdos835Impl

open Finset SimpleGraph SimpleGraphImpl
open scoped Nat

/-- DescFactorial divisibility helper: if prime $p \mid N$ and $p < N$, then
$p \nmid \binom{N - 1 + p}{p - 1}$. -/
lemma not_prime_dvd_choose_of_dvd {N p : ℕ} (hN : 0 < N) (hp : p.Prime) (hdvd : p ∣ N) :
    ¬ p ∣ (N - 1 + p).choose (p - 1) := by
  intro hch
  have hp2 : 2 ≤ p := hp.two_le
  have hNpos : 1 ≤ N := hN
  -- (N - 1 + p).descFactorial (p - 1) = (p - 1)! * (N - 1 + p).choose (p - 1)
  have hdesc : (N - 1 + p).descFactorial (p - 1) =
      (p - 1).factorial * (N - 1 + p).choose (p - 1) :=
    Nat.descFactorial_eq_factorial_mul_choose (N - 1 + p) (p - 1)
  have hdvd_desc : p ∣ (N - 1 + p).descFactorial (p - 1) := by
    rw [hdesc]
    exact dvd_mul_of_dvd_right hch _
  -- Show p cannot divide (N - 1 + p).descFactorial m for any m ≤ p - 1 by induction on m!
  have hnot : ∀ m : ℕ, m ≤ p - 1 → ¬ p ∣ (N - 1 + p).descFactorial m := by
    intro m
    induction m with
    | zero =>
      intro _ hd
      rw [Nat.descFactorial_zero] at hd
      have := Nat.le_of_dvd Nat.one_pos hd
      omega
    | succ m ihm =>
      intro hm hd
      rw [Nat.descFactorial_succ] at hd
      rcases hp.dvd_mul.1 hd with hfac | hrest
      · -- p ∣ (N - 1 + p - m) = N + (p - 1 - m)
        have heq : N - 1 + p - m = N + (p - 1 - m) := by omega
        rw [heq] at hfac
        have hrem : p ∣ (p - 1 - m) := (Nat.dvd_add_right hdvd).1 hfac
        have hpos : 0 < p - 1 - m := by omega
        have hle := Nat.le_of_dvd hpos hrem
        omega
      · exact ihm (by omega) hrest
  exact hnot (p - 1) (le_refl _) hdvd_desc

/-- Ma & Tang's theorem: $\chi(J(2k, k)) > k + 1$ for all $k > 2$ with $k + 1$ composite. -/
theorem johnson_chromaticNumber_composite (k : ℕ) (hk : 2 < k) (h : CompositeImpl (k + 1)) :
    (k + 1 : ℕ∞) < J(2 * k, k).chromaticNumber := by
  refine lt_chromaticNumber_of_not_colorable (by omega) ?_
  rintro ⟨C⟩
  let N := k + 1
  let p := N.minFac
  have hp_prime : p.Prime := Nat.minFac_prime (by dsimp [N]; omega)
  have hp_dvd : p ∣ N := Nat.minFac_dvd N
  have hp_lt : p < N := by
    rcases lt_or_eq_of_le (Nat.le_of_dvd (by dsimp [N]; omega) hp_dvd) with hlt | heq
    · exact hlt
    · exfalso
      apply h.2
      dsimp [N] at heq
      rw [← heq]
      exact hp_prime
  have hp_le_k : p ≤ k := by dsimp [N] at hp_lt; omega
  have hj_lt : k - p < k := by
    have := hp_prime.two_le
    omega
  obtain ⟨J, -, hJ⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (2 * k))))
    (n := k - p) (by simp; omega)
  have hdeg := sub_mul_card_superset_color C 0 hj_lt J hJ
  have hsub1 : k - (k - p) = p := by omega
  have hsub2 : 2 * k - (k - p) = N - 1 + p := by dsimp [N]; omega
  have hsub3 : k - 1 - (k - p) = p - 1 := by
    have := hp_prime.two_le
    omega
  rw [hsub1, hsub2, hsub3] at hdeg
  have hdvd_ch : p ∣ (N - 1 + p).choose (p - 1) := ⟨_, hdeg.symm⟩
  exact not_prime_dvd_choose_of_dvd (by dsimp [N]; omega) hp_prime hp_dvd hdvd_ch

/-- Odd $k > 2$ theorem: $\chi(J(2k, k)) > k + 1$ for all odd $k > 2$. -/
theorem johnson_chromaticNumber_odd (k : ℕ) (hk : 2 < k) (h : Odd k) :
    (k + 1 : ℕ∞) < J(2 * k, k).chromaticNumber := by
  refine lt_chromaticNumber_of_not_colorable (by omega) ?_
  rintro ⟨C⟩
  have heven := even_of_coloring (by omega) C
  exact (Nat.not_even_iff_odd.2 h) heven

/-- $k = 9$ (`FormalConjectures/ErdosProblems/835.lean`): $\chi(J(18, 9)) > 9 + 1$. -/
theorem johnsonGraph_18_9_chromaticNumber : J(18, 9).chromaticNumber > 9 + 1 := by
  have h9 : 2 * 9 = 18 := by norm_num
  rw [← h9]
  exact johnson_chromaticNumber_odd 9 (by omega) ⟨4, by omega⟩

end Erdos835Impl
