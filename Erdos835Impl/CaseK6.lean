/-
Copyright 2026 Tyler Wildberger and Anugya Sood.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos835Impl.Structure
public import Erdos835Impl.CaseK6Kernel

/-!
# Deductive Soundness Bridge for $k = 6$: $\chi(J(12, 6)) > 7$ (`Erdos835Impl/CaseK6.lean`)

Connects any proper $7$-coloring of $J(12, 6)$ to the pure-kernel `Fin 6` refutation
certificate `Erdos835Impl.K6.checkAllK6_eq_true`.
-/

@[expose] public section

namespace Erdos835Impl

open Finset SimpleGraph SimpleGraphImpl Erdos835Impl.K6

namespace K6Bridge

lemma mem_fin6List (x : Fin 6) : x ∈ fin6List := by
  fin_cases x <;> decide

lemma mem_fin15List (e : Fin 15) : e ∈ fin15List := by
  fin_cases e <;> decide

lemma edgeU_lt_edgeV (e : Fin 15) : edgeU e < edgeV e := by
  fin_cases e <;> decide

lemma edgeU_ne_edgeV (e : Fin 15) : edgeU e ≠ edgeV e :=
  (edgeU_lt_edgeV e).ne

lemma pairIdx_edgeU_edgeV (e : Fin 15) : pairIdx (edgeU e) (edgeV e) = e := by
  fin_cases e <;> decide

lemma ofFn_mem_permsWithHead {f : Fin 6 → Fin 6} (hf : Function.Injective f) :
    [f 0, f 1, f 2, f 3, f 4, f 5] ∈ permsWithHead (f 0) := by
  have hne : ∀ (i j : Fin 6), i ≠ j → (f i == f j) = false := fun i j hij ↦
    beq_false_of_ne (hf.ne hij)
  dsimp [permsWithHead]
  rw [List.mem_flatMap]
  refine ⟨f 1, mem_fin6List _, ?_⟩
  simp only [hne 1 0 (by decide), Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
  refine ⟨f 2, mem_fin6List _, ?_⟩
  simp only [hne 2 0 (by decide), hne 2 1 (by decide), Bool.or_self, Bool.false_eq_true,
    ↓reduceIte, List.mem_flatMap]
  refine ⟨f 3, mem_fin6List _, ?_⟩
  simp only [hne 3 0 (by decide), hne 3 1 (by decide), hne 3 2 (by decide), Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
  refine ⟨f 4, mem_fin6List _, ?_⟩
  simp only [hne 4 0 (by decide), hne 4 1 (by decide), hne 4 2 (by decide), hne 4 3 (by decide),
    Bool.or_self, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
  refine ⟨f 5, mem_fin6List _, ?_⟩
  simp only [hne 5 0 (by decide), hne 5 1 (by decide), hne 5 2 (by decide), hne 5 3 (by decide),
    hne 5 4 (by decide), Bool.or_self, Bool.false_eq_true, ↓reduceIte, List.mem_singleton]

lemma mask3_spec_of_inj {f : Fin 6 → Fin 6} (hf : Function.Injective f) :
    let m := mask3 (f 0) (f 1) (f 2) (f 3) (f 4) (f 5)
    m ∈ all1Factors ∧ m < 32768 ∧
    ∀ e : Fin 15, m.testBit e.1 = isEdgeOf3 (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (edgeU e) (edgeV e) := by
  have h1 := List.all_eq_true.1 checkMask3Spec_eq_true (f 0) (mem_fin6List _)
  have h2 := List.all_eq_true.1 h1 [f 0, f 1, f 2, f 3, f 4, f 5] (ofFn_mem_permsWithHead hf)
  dsimp only at h2
  simp only [Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at h2
  refine ⟨h2.1.1, h2.1.2, fun e ↦ ?_⟩
  exact beq_iff_eq.1 (List.all_eq_true.1 h2.2 e (mem_fin15List e))

lemma mask2_spec_of_inj {f : Fin 6 → Fin 6} (hf : Function.Injective f) :
    let m := mask2 (f 2) (f 3) (f 4) (f 5)
    m ∈ k4Matchings (pairIdx (f 0) (f 1)) ∧ m < 32768 ∧
    ∀ e : Fin 15, m.testBit e.1 = isEdgeOf2 (f 2) (f 3) (f 4) (f 5) (edgeU e) (edgeV e) := by
  have h1 := List.all_eq_true.1 checkMask2Spec_eq_true (f 0) (mem_fin6List _)
  have h2 := List.all_eq_true.1 h1 [f 0, f 1, f 2, f 3, f 4, f 5] (ofFn_mem_permsWithHead hf)
  dsimp only at h2
  simp only [Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at h2
  refine ⟨h2.1.1, h2.1.2, fun e ↦ ?_⟩
  exact beq_iff_eq.1 (List.all_eq_true.1 h2.2 e (mem_fin15List e))

lemma triMask3_spec_of_inj {f : Fin 6 → Fin 6} (hf : Function.Injective f) :
    let m := triMask3 (f 0) (f 1) (f 2)
    m ∈ triMasks ∧ m < 32768 ∧
    ∀ e : Fin 15, m.testBit e.1 = isTriEdge (f 0) (f 1) (f 2) (edgeU e) (edgeV e) := by
  have h1 := List.all_eq_true.1 checkTriMask3Spec_eq_true (f 0) (mem_fin6List _)
  have h2 := List.all_eq_true.1 h1 [f 0, f 1, f 2, f 3, f 4, f 5] (ofFn_mem_permsWithHead hf)
  dsimp only at h2
  simp only [Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at h2
  refine ⟨h2.1.1, h2.1.2, fun e ↦ ?_⟩
  exact beq_iff_eq.1 (List.all_eq_true.1 h2.2 e (mem_fin15List e))

/-- Opaque-to-elaborator propositional wrapper around `checkAllK6_eq_true` (zero WHNF unfolding). -/
theorem no_compatible_k6_pair
    {revM0 : List Nat} (hm0 : revM0 ∈ validM0RevTables)
    {pi0 pi1 : List (Fin 6)} {mc0 mc1 : List Nat}
    (hb0 : (pi0, mc0) ∈ findBucket revM0.reverse 0)
    (hb1 : (pi1, mc1) ∈ findBucket revM0.reverse 1)
    (hder : listsDeranged pi0 pi1 = true)
    (hdisj : masksDisjointList mc0 mc1 = true) : False := by
  have h1 : (let m0 := revM0.reverse
    let b0 := findBucket m0 0
    let b1 := findBucket m0 1
    b0.all fun (pi0, mc0) =>
      b1.all fun (pi1, mc1) =>
        !(listsDeranged pi0 pi1 && masksDisjointList mc0 mc1)) = true :=
    List.all_eq_true.1 checkAllK6_eq_true revM0 hm0
  have h2 := List.all_eq_true.1 h1 (pi0, mc0) hb0
  have h3 := List.all_eq_true.1 h2 (pi1, mc1) hb1
  dsimp only at h3
  rw [hder, hdisj] at h3
  cases h3

theorem exists_free_edge_of_three_1factors
    {f0 f1 f2 : Nat} (h0 : f0 ∈ all1Factors) (h1 : f1 ∈ all1Factors) (h2 : f2 ∈ all1Factors) :
    ∃ e : Fin 15, (f0.testBit e.1 = false ∧ f1.testBit e.1 = false) ∧ f2.testBit e.1 = false := by
  have ha0 := List.all_eq_true.1 checkThree1FactorsLeaveFreeEdge_eq_true f0 h0
  have ha1 := List.all_eq_true.1 ha0 f1 h1
  have ha2 := List.all_eq_true.1 ha1 f2 h2
  obtain ⟨e, -, he⟩ := List.any_eq_true.1 ha2
  simp only [Bool.not_eq_true', Nat.testBit_or, Bool.or_eq_false_iff] at he
  exact ⟨e, he⟩

lemma and_eq_zero_of_no_common_bit {m1 m2 : Nat} (h1 : m1 < 32768)
    (h : ∀ e : Fin 15, ¬ (m1.testBit e.1 = true ∧ m2.testBit e.1 = true)) :
    (m1 &&& m2 == 0) = true := by
  rw [beq_iff_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases hi : i < 15
  · cases hm1 : m1.testBit i <;> cases hm2 : m2.testBit i
    · rfl
    · rfl
    · rfl
    · exfalso; exact h ⟨i, hi⟩ ⟨hm1, hm2⟩
  · have hpow : (32768 : Nat) ≤ 2 ^ i := by
      have h15 : (32768 : Nat) = 2 ^ 15 := by norm_num
      rw [h15]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 hpow)]
    rfl

lemma exists_notMem_of_card_lt_six {S : Finset (Fin 6)} (hS : #S < 6) :
    ∃ x : Fin 6, x ∉ S := by
  have hne : Sᶜ.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro hemp
    have hsu : S = univ := by rw [← compl_compl S, hemp, compl_empty]
    rw [hsu, card_univ, Fintype.card_fin] at hS
    omega
  obtain ⟨x, hx⟩ := hne
  exact ⟨x, mem_compl.1 hx⟩

lemma inj_vec6_of_pairwise_ne {x0 x1 x2 x3 x4 x5 : Fin 6}
    (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h03 : x0 ≠ x3) (h04 : x0 ≠ x4) (h05 : x0 ≠ x5)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h14 : x1 ≠ x4) (h15 : x1 ≠ x5)
    (h23 : x2 ≠ x3) (h24 : x2 ≠ x4) (h25 : x2 ≠ x5)
    (h34 : x3 ≠ x4) (h35 : x3 ≠ x5) (h45 : x4 ≠ x5) :
    Function.Injective ![x0, x1, x2, x3, x4, x5] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

lemma exists_k4Matching_mask {y1 y2 : Fin 6} (hy12 : y1 ≠ y2)
    (R : Fin 6 → Fin 6 → Prop)
    (hsym : ∀ u v, R u v → R v u)
    (hirr : ∀ u, ¬ R u u)
    (hvan1 : ∀ z, ¬ R y1 z)
    (hvan2 : ∀ z, ¬ R y2 z)
    (huniq : ∀ x, x ≠ y1 → x ≠ y2 → ∃! y, R x y) :
    ∃ m ∈ k4Matchings (pairIdx y1 y2), m < 32768 ∧
      ∀ e : Fin 15, (m.testBit e.1 = true ↔ R (edgeU e) (edgeV e)) := by
  have hc2 : #({y1, y2} : Finset (Fin 6)) < 6 := by
    rw [card_insert_of_notMem (by simp [hy12]), card_singleton]; omega
  obtain ⟨a1, ha1⟩ := exists_notMem_of_card_lt_six hc2
  simp only [mem_insert, mem_singleton, not_or] at ha1
  obtain ⟨b1, hb1R, hb1U⟩ := huniq a1 ha1.1 ha1.2
  have hb1_ne_y1 : b1 ≠ y1 := fun h ↦ hvan1 a1 (hsym _ _ (h ▸ hb1R))
  have hb1_ne_y2 : b1 ≠ y2 := fun h ↦ hvan2 a1 (hsym _ _ (h ▸ hb1R))
  have hb1_ne_a1 : b1 ≠ a1 := fun h ↦ hirr a1 (h ▸ hb1R)
  have hc4 : #({y1, y2, a1, b1} : Finset (Fin 6)) < 6 := by
    have h1 : #({y1, y2, a1, b1} : Finset (Fin 6)) ≤ 4 :=
      le_trans (card_insert_le _ _) (Nat.add_le_add_right
        (le_trans (card_insert_le _ _) (Nat.add_le_add_right card_le_two 1)) 1)
    omega
  obtain ⟨a2, ha2⟩ := exists_notMem_of_card_lt_six hc4
  simp only [mem_insert, mem_singleton, not_or] at ha2
  obtain ⟨ha2_y1, ha2_y2, ha2_a1, ha2_b1⟩ := ha2
  obtain ⟨b2, hb2R, hb2U⟩ := huniq a2 ha2_y1 ha2_y2
  have hb2_ne_y1 : b2 ≠ y1 := fun h ↦ hvan1 a2 (hsym _ _ (h ▸ hb2R))
  have hb2_ne_y2 : b2 ≠ y2 := fun h ↦ hvan2 a2 (hsym _ _ (h ▸ hb2R))
  have hb2_ne_a2 : b2 ≠ a2 := fun h ↦ hirr a2 (h ▸ hb2R)
  have hb2_ne_a1 : b2 ≠ a1 := fun h ↦ ha2_b1 (hb1U a2 (hsym _ _ (h ▸ hb2R)))
  have hb2_ne_b1 : b2 ≠ b1 := fun h ↦ by
    obtain ⟨_, _, hUb1⟩ := huniq b1 hb1_ne_y1 hb1_ne_y2
    have h1 := hUb1 a1 (hsym _ _ hb1R)
    have h2 := hUb1 a2 (hsym _ _ (h ▸ hb2R))
    exact ha2_a1 (h2.trans h1.symm)
  let f : Fin 6 → Fin 6 := ![y1, y2, a1, b1, a2, b2]
  have hfinj : Function.Injective f := inj_vec6_of_pairwise_ne
    hy12 (Ne.symm ha1.1) (Ne.symm hb1_ne_y1) (Ne.symm ha2_y1) (Ne.symm hb2_ne_y1)
    (Ne.symm ha1.2) (Ne.symm hb1_ne_y2) (Ne.symm ha2_y2) (Ne.symm hb2_ne_y2)
    (Ne.symm hb1_ne_a1) (Ne.symm ha2_a1) (Ne.symm hb2_ne_a1)
    (Ne.symm ha2_b1) (Ne.symm hb2_ne_b1) (Ne.symm hb2_ne_a2)
  have hf_surj : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).2 ⟨hfinj, rfl⟩).2
  obtain ⟨hm_mem, hm_lt, hm_bits⟩ := mask2_spec_of_inj hfinj
  refine ⟨mask2 a1 b1 a2 b2, hm_mem, hm_lt, fun e ↦ ?_⟩
  have hbit_eq : (mask2 a1 b1 a2 b2).testBit e.1 =
      isEdgeOf2 a1 b1 a2 b2 (edgeU e) (edgeV e) := hm_bits e
  rw [hbit_eq]
  dsimp [isEdgeOf2]
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro (((⟨hu, hv⟩ | ⟨hu, hv⟩) | ⟨hu, hv⟩) | ⟨hu, hv⟩)
    · rw [hu, hv]; exact hb1R
    · rw [hu, hv]; exact hsym _ _ hb1R
    · rw [hu, hv]; exact hb2R
    · rw [hu, hv]; exact hsym _ _ hb2R
  · intro hR
    obtain ⟨idx, hidx⟩ := hf_surj (edgeU e)
    fin_cases idx
    · dsimp [f] at hidx; rw [← hidx] at hR; exact (hvan1 _ hR).elim
    · dsimp [f] at hidx; rw [← hidx] at hR; exact (hvan2 _ hR).elim
    · dsimp [f] at hidx
      exact Or.inl (Or.inl (Or.inl ⟨hidx.symm, hb1U _ (hidx ▸ hR)⟩))
    · dsimp [f] at hidx
      obtain ⟨_, _, hUb1⟩ := huniq b1 hb1_ne_y1 hb1_ne_y2
      have hv : edgeV e = a1 := (hUb1 _ (hidx ▸ hR)).trans (hUb1 a1 (hsym _ _ hb1R)).symm
      exact Or.inl (Or.inl (Or.inr ⟨hidx.symm, hv⟩))
    · dsimp [f] at hidx
      exact Or.inl (Or.inr ⟨hidx.symm, hb2U _ (hidx ▸ hR)⟩)
    · dsimp [f] at hidx
      obtain ⟨_, _, hUb2⟩ := huniq b2 hb2_ne_y1 hb2_ne_y2
      have hv : edgeV e = a2 := (hUb2 _ (hidx ▸ hR)).trans (hUb2 a2 (hsym _ _ hb2R)).symm
      exact Or.inr ⟨hidx.symm, hv⟩

lemma exists_oneFactor_mask
    (R : Fin 6 → Fin 6 → Prop)
    (hsym : ∀ u v, R u v → R v u)
    (hirr : ∀ u, ¬ R u u)
    (huniq : ∀ x, ∃! y, R x y) :
    ∃ m ∈ all1Factors, m < 32768 ∧
      ∀ e : Fin 15, (m.testBit e.1 = true ↔ R (edgeU e) (edgeV e)) := by
  let a0 : Fin 6 := 0
  obtain ⟨b0, hb0R, hb0U⟩ := huniq a0
  have ha0b0 : a0 ≠ b0 := fun h ↦ hirr a0 (h ▸ hb0R)
  have hc2 : #({a0, b0} : Finset (Fin 6)) < 6 := by
    rw [card_insert_of_notMem (by simp [ha0b0]), card_singleton]; omega
  obtain ⟨a1, ha1⟩ := exists_notMem_of_card_lt_six hc2
  simp only [mem_insert, mem_singleton, not_or] at ha1
  obtain ⟨b1, hb1R, hb1U⟩ := huniq a1
  have hb1_a0 : b1 ≠ a0 := fun h ↦ ha1.2 (hb0U a1 (hsym _ _ (h ▸ hb1R)))
  have hb1_b0 : b1 ≠ b0 := fun h ↦
    ha1.1 ((huniq b0).unique (hsym _ _ (h ▸ hb1R)) (hsym _ _ hb0R))
  have hb1_a1 : b1 ≠ a1 := fun h ↦ hirr a1 (h ▸ hb1R)
  have hc4 : #({a0, b0, a1, b1} : Finset (Fin 6)) < 6 := by
    have h1 : #({a0, b0, a1, b1} : Finset (Fin 6)) ≤ 4 :=
      le_trans (card_insert_le _ _) (Nat.add_le_add_right
        (le_trans (card_insert_le _ _) (Nat.add_le_add_right card_le_two 1)) 1)
    omega
  obtain ⟨a2, ha2⟩ := exists_notMem_of_card_lt_six hc4
  simp only [mem_insert, mem_singleton, not_or] at ha2
  obtain ⟨ha2_a0, ha2_b0, ha2_a1, ha2_b1⟩ := ha2
  obtain ⟨b2, hb2R, hb2U⟩ := huniq a2
  have hb2_a0 : b2 ≠ a0 := fun h ↦ ha2_b0 (hb0U a2 (hsym _ _ (h ▸ hb2R)))
  have hb2_b0 : b2 ≠ b0 := fun h ↦
    ha2_a0 ((huniq b0).unique (hsym _ _ (h ▸ hb2R)) (hsym _ _ hb0R))
  have hb2_a1 : b2 ≠ a1 := fun h ↦ ha2_b1 (hb1U a2 (hsym _ _ (h ▸ hb2R)))
  have hb2_b1 : b2 ≠ b1 := fun h ↦
    ha2_a1 ((huniq b1).unique (hsym _ _ (h ▸ hb2R)) (hsym _ _ hb1R))
  have hb2_a2 : b2 ≠ a2 := fun h ↦ hirr a2 (h ▸ hb2R)
  let f : Fin 6 → Fin 6 := ![a0, b0, a1, b1, a2, b2]
  have hfinj : Function.Injective f := inj_vec6_of_pairwise_ne
    ha0b0 (Ne.symm ha1.1) (Ne.symm hb1_a0) (Ne.symm ha2_a0) (Ne.symm hb2_a0)
    (Ne.symm ha1.2) (Ne.symm hb1_b0) (Ne.symm ha2_b0) (Ne.symm hb2_b0)
    (Ne.symm hb1_a1) (Ne.symm ha2_a1) (Ne.symm hb2_a1)
    (Ne.symm ha2_b1) (Ne.symm hb2_b1) (Ne.symm hb2_a2)
  have hf_surj : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).2 ⟨hfinj, rfl⟩).2
  obtain ⟨hm_mem, hm_lt, hm_bits⟩ := mask3_spec_of_inj hfinj
  refine ⟨mask3 a0 b0 a1 b1 a2 b2, hm_mem, hm_lt, fun e ↦ ?_⟩
  have hbit_eq : (mask3 a0 b0 a1 b1 a2 b2).testBit e.1 =
      isEdgeOf3 a0 b0 a1 b1 a2 b2 (edgeU e) (edgeV e) := hm_bits e
  rw [hbit_eq]
  dsimp [isEdgeOf3]
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro (((((⟨hu, hv⟩ | ⟨hu, hv⟩) | ⟨hu, hv⟩) | ⟨hu, hv⟩) | ⟨hu, hv⟩) | ⟨hu, hv⟩)
    · rw [hu, hv]; exact hb0R
    · rw [hu, hv]; exact hsym _ _ hb0R
    · rw [hu, hv]; exact hb1R
    · rw [hu, hv]; exact hsym _ _ hb1R
    · rw [hu, hv]; exact hb2R
    · rw [hu, hv]; exact hsym _ _ hb2R
  · intro hR
    obtain ⟨idx, hidx⟩ := hf_surj (edgeU e)
    fin_cases idx
    · dsimp [f] at hidx
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hidx.symm, hb0U _ (hidx ▸ hR)⟩))))
    · dsimp [f] at hidx
      have hv : edgeV e = a0 := (huniq b0).unique (hidx ▸ hR) (hsym _ _ hb0R)
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hidx.symm, hv⟩))))
    · dsimp [f] at hidx
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hidx.symm, hb1U _ (hidx ▸ hR)⟩)))
    · dsimp [f] at hidx
      have hv : edgeV e = a1 := (huniq b1).unique (hidx ▸ hR) (hsym _ _ hb1R)
      exact Or.inl (Or.inl (Or.inr ⟨hidx.symm, hv⟩))
    · dsimp [f] at hidx
      exact Or.inl (Or.inr ⟨hidx.symm, hb2U _ (hidx ▸ hR)⟩)
    · dsimp [f] at hidx
      have hv : edgeV e = a2 := (huniq b2).unique (hidx ▸ hR) (hsym _ _ hb2R)
      exact Or.inr ⟨hidx.symm, hv⟩

lemma exists_triMask {y1 y2 y3 : Fin 6} (h12 : y1 ≠ y2) (h13 : y1 ≠ y3) (h23 : y2 ≠ y3) :
    ∃ tm ∈ triMasks, tm < 32768 ∧
      ∀ e : Fin 15, (tm.testBit e.1 = true ↔ isTriEdge y1 y2 y3 (edgeU e) (edgeV e) = true) := by
  have hc3 : #({y1, y2, y3} : Finset (Fin 6)) < 6 := by
    have hle : #({y1, y2, y3} : Finset (Fin 6)) ≤ 3 :=
      le_trans (card_insert_le _ _) (Nat.add_le_add_right card_le_two 1)
    omega
  obtain ⟨y4, hy4⟩ := exists_notMem_of_card_lt_six hc3
  simp only [mem_insert, mem_singleton, not_or] at hy4
  have hc4 : #({y1, y2, y3, y4} : Finset (Fin 6)) < 6 := by
    have hle : #({y1, y2, y3, y4} : Finset (Fin 6)) ≤ 4 :=
      le_trans (card_insert_le _ _) (Nat.add_le_add_right
        (le_trans (card_insert_le _ _) (Nat.add_le_add_right card_le_two 1)) 1)
    omega
  obtain ⟨y5, hy5⟩ := exists_notMem_of_card_lt_six hc4
  simp only [mem_insert, mem_singleton, not_or] at hy5
  have hc5 : #({y1, y2, y3, y4, y5} : Finset (Fin 6)) < 6 := by
    have hle : #({y1, y2, y3, y4, y5} : Finset (Fin 6)) ≤ 5 :=
      le_trans (card_insert_le _ _) (Nat.add_le_add_right
        (le_trans (card_insert_le _ _) (Nat.add_le_add_right
          (le_trans (card_insert_le _ _) (Nat.add_le_add_right card_le_two 1)) 1)) 1)
    omega
  obtain ⟨y6, hy6⟩ := exists_notMem_of_card_lt_six hc5
  simp only [mem_insert, mem_singleton, not_or] at hy6
  let f : Fin 6 → Fin 6 := ![y1, y2, y3, y4, y5, y6]
  have hfinj : Function.Injective f := inj_vec6_of_pairwise_ne
    h12 h13 (Ne.symm hy4.1) (Ne.symm hy5.1) (Ne.symm hy6.1)
    h23 (Ne.symm hy4.2.1) (Ne.symm hy5.2.1) (Ne.symm hy6.2.1)
    (Ne.symm hy4.2.2) (Ne.symm hy5.2.2.1) (Ne.symm hy6.2.2.1)
    (Ne.symm hy5.2.2.2) (Ne.symm hy6.2.2.2.1) (Ne.symm hy6.2.2.2.2)
  obtain ⟨hm_mem, hm_lt, hm_bits⟩ := triMask3_spec_of_inj hfinj
  refine ⟨triMask3 y1 y2 y3, hm_mem, hm_lt, fun e ↦ ?_⟩
  have hbit_eq : (triMask3 y1 y2 y3).testBit e.1 =
      isTriEdge y1 y2 y3 (edgeU e) (edgeV e) := hm_bits e
  rw [hbit_eq]

def revPrefix (g : Fin 15 → Nat) : (n : Nat) → n ≤ 15 → List Nat
  | 0, _ => []
  | n + 1, hn => g ⟨n, hn⟩ :: revPrefix g n (Nat.le_of_succ_le hn)

lemma testBit_usedMaskRev (idx : Nat) (g : Fin 15 → Nat) :
    ∀ (n : Nat) (hn : n ≤ 15) (b : Nat),
      (usedMaskRev idx n (revPrefix g n hn)).testBit b = true ↔
      ∃ (j : Nat) (hj : j < n),
        shareOneNat j idx = true ∧ (g ⟨j, Nat.lt_of_lt_of_le hj hn⟩).testBit b = true
  | 0, _, b => by simp [usedMaskRev]
  | n + 1, hn, b => by
    dsimp [revPrefix, usedMaskRev]
    by_cases hs : shareOneNat n idx = true
    · simp only [hs, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true,
        testBit_usedMaskRev idx g n (Nat.le_of_succ_le hn) b]
      constructor
      · rintro (hgn | ⟨j, hj, hsj, hgj⟩)
        · exact ⟨n, Nat.lt_succ_self n, hs, hgn⟩
        · exact ⟨j, Nat.lt_succ_of_lt hj, hsj, hgj⟩
      · rintro ⟨j, hj, hsj, hgj⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | rfl
        · exact Or.inr ⟨j, hlt, hsj, hgj⟩
        · exact Or.inl hgj
    · have hsf : shareOneNat n idx = false := Bool.eq_false_iff.2 hs
      simp only [hsf, Bool.false_eq_true, ↓reduceIte,
        testBit_usedMaskRev idx g n (Nat.le_of_succ_le hn) b]
      constructor
      · rintro ⟨j, hj, hsj, hgj⟩
        exact ⟨j, Nat.lt_succ_of_lt hj, hsj, hgj⟩
      · rintro ⟨j, hj, hsj, hgj⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | rfl
        · exact ⟨j, hlt, hsj, hgj⟩
        · exact (hs hsj).elim

lemma getRev01_revPrefix5 (g : Fin 15 → Nat) :
    getRev01 (revPrefix g 5 (by omega)) = (g 0, g 1) := rfl

lemma getMaskAt_revPrefix15_reverse (g : Fin 15 → Nat) (e : Fin 15) :
    getMaskAt (revPrefix g 15 (le_refl 15)).reverse e.1 = g e := by
  fin_cases e <;> rfl

lemma getFin6At_vec6 (π : Fin 6 → Fin 6) (a : Fin 6) :
    getFin6At [π 0, π 1, π 2, π 3, π 4, π 5] a = π a := by
  fin_cases a <;> rfl

lemma mem_buildM0Aux_of_valid (m0 : Fin 15 → Nat)
    (hmem : ∀ e : Fin 15, m0 e ∈ all1Factors ∧ m0 e < 32768)
    (hnorm : ∀ (idx : Nat) (h : idx < 5), (m0 ⟨idx, by omega⟩).testBit idx = true)
    (hdisj : ∀ (i j : Fin 15), shareOne j i = true →
      ∀ e : Fin 15, ¬ ((m0 i).testBit e.1 = true ∧ (m0 j).testBit e.1 = true))
    (htri : hasFreeTriangle (m0 0 ||| m0 1 ||| m0 5) = true) :
    ∀ (n : Nat) (hn : n ≤ 15), revPrefix m0 n hn ∈ buildM0Aux n [[]]
  | 0, _ => by simp [revPrefix, buildM0Aux]
  | n + 1, hn => by
    dsimp [buildM0Aux, stepM0]
    rw [List.mem_flatMap]
    refine ⟨revPrefix m0 n (Nat.le_of_succ_le hn),
      mem_buildM0Aux_of_valid m0 hmem hnorm hdisj htri n (Nat.le_of_succ_le hn), ?_⟩
    rw [List.mem_filterMap]
    refine ⟨m0 ⟨n, hn⟩, (hmem ⟨n, hn⟩).1, ?_⟩
    have hc0 : (if n < 5 then (m0 ⟨n, hn⟩).testBit n else true) = true := by
      by_cases h5 : n < 5
      · simp only [h5, ↓reduceIte]; exact hnorm n h5
      · simp [h5]
    have hcU : ((m0 ⟨n, hn⟩ &&& usedMaskRev n n (revPrefix m0 n (Nat.le_of_succ_le hn))) == 0) = true := by
      refine and_eq_zero_of_no_common_bit (hmem ⟨n, hn⟩).2 fun e ⟨h1, h2⟩ ↦ ?_
      rw [testBit_usedMaskRev] at h2
      obtain ⟨j, hj, hsj, hgj⟩ := h2
      have hj15 : j < 15 := by omega
      have hn15 : n < 15 := hn
      have hshare : shareOne ⟨j, hj15⟩ ⟨n, hn15⟩ = true := by
        simpa [shareOneNat, hj15, hn15] using hsj
      exact hdisj ⟨n, hn15⟩ ⟨j, hj15⟩ hshare e ⟨h1, hgj⟩
    have hcT : n = 5 →
        hasFreeTriangle ((getRev01 (revPrefix m0 n (Nat.le_of_succ_le hn))).1 |||
          (getRev01 (revPrefix m0 n (Nat.le_of_succ_le hn))).2 ||| m0 ⟨n, hn⟩) = true := by
      rintro rfl
      exact htri
    simp [hc0, hcU, revPrefix]
    exact hcT

lemma mem_buildMCAux_of_valid (m0 : Fin 15 → Nat) (π : Fin 6 → Fin 6) (mc : Fin 15 → Nat)
    (hmem : ∀ e : Fin 15,
      mc e ∈ k4Matchings (pairIdx (π (edgeU e)) (π (edgeV e))) ∧ mc e < 32768)
    (hdisj0 : ∀ e b : Fin 15, ¬ ((mc e).testBit b.1 = true ∧ (m0 e).testBit b.1 = true))
    (hdisjS : ∀ i j : Fin 15, shareOne j i = true →
      ∀ b : Fin 15, ¬ ((mc i).testBit b.1 = true ∧ (mc j).testBit b.1 = true)) :
    ∀ (n : Nat) (hn : n ≤ 15),
      revPrefix mc n hn ∈
        buildMCAux (revPrefix m0 15 (le_refl 15)).reverse [π 0, π 1, π 2, π 3, π 4, π 5] n
  | 0, _ => by simp [revPrefix, buildMCAux]
  | n + 1, hn => by
    have ih := mem_buildMCAux_of_valid m0 π mc hmem hdisj0 hdisjS n (Nat.le_of_succ_le hn)
    have hn15 : n < 15 := hn
    dsimp [buildMCAux, stepMC]
    simp only [hn15, ↓reduceDIte]
    have hne : (buildMCAux (revPrefix m0 15 (le_refl 15)).reverse
        [π 0, π 1, π 2, π 3, π 4, π 5] n).isEmpty = false := by
      cases hlist : buildMCAux (revPrefix m0 15 (le_refl 15)).reverse
        [π 0, π 1, π 2, π 3, π 4, π 5] n with
      | nil => rw [hlist] at ih; cases ih
      | cons _ _ => rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
    refine ⟨revPrefix mc n (Nat.le_of_succ_le hn), ih, ?_⟩
    rw [List.mem_filterMap]
    have hqi : pairIdx (getFin6At [π 0, π 1, π 2, π 3, π 4, π 5] (edgeU ⟨n, hn15⟩))
        (getFin6At [π 0, π 1, π 2, π 3, π 4, π 5] (edgeV ⟨n, hn15⟩)) =
        pairIdx (π (edgeU ⟨n, hn15⟩)) (π (edgeV ⟨n, hn15⟩)) := by
      rw [getFin6At_vec6, getFin6At_vec6]
    have hm0e : getMaskAt (revPrefix m0 15 (le_refl 15)).reverse n = m0 ⟨n, hn15⟩ :=
      getMaskAt_revPrefix15_reverse m0 ⟨n, hn15⟩
    rw [hqi, hm0e]
    refine ⟨mc ⟨n, hn15⟩, (hmem ⟨n, hn15⟩).1, ?_⟩
    have hcU : ((mc ⟨n, hn15⟩ &&&
        (m0 ⟨n, hn15⟩ ||| usedMaskRev n n (revPrefix mc n (Nat.le_of_succ_le hn)))) == 0) = true := by
      refine and_eq_zero_of_no_common_bit (hmem ⟨n, hn15⟩).2 fun b ⟨h1, h2⟩ ↦ ?_
      rw [Nat.testBit_or, Bool.or_eq_true] at h2
      rcases h2 with hm0b | hused
      · exact hdisj0 ⟨n, hn15⟩ b ⟨h1, hm0b⟩
      · rw [testBit_usedMaskRev] at hused
        obtain ⟨j, hj, hsj, hgj⟩ := hused
        have hj15 : j < 15 := by omega
        have hshare : shareOne ⟨j, hj15⟩ ⟨n, hn15⟩ = true := by
          simpa [shareOneNat, hj15, hn15] using hsj
        exact hdisjS ⟨n, hn15⟩ ⟨j, hj15⟩ hshare b ⟨h1, hgj⟩
    simp [hcU, revPrefix]

lemma masksDisjointList_revPrefix (mc0 mc1 : Fin 15 → Nat)
    (hlt : ∀ e : Fin 15, mc0 e < 32768)
    (hdisj : ∀ e b : Fin 15, ¬ ((mc0 e).testBit b.1 = true ∧ (mc1 e).testBit b.1 = true)) :
    ∀ (n : Nat) (hn : n ≤ 15),
      masksDisjointList (revPrefix mc0 n hn) (revPrefix mc1 n hn) = true
  | 0, _ => rfl
  | n + 1, hn => by
    dsimp [revPrefix, masksDisjointList]
    rw [Bool.and_eq_true]
    exact ⟨and_eq_zero_of_no_common_bit (hlt ⟨n, hn⟩) (hdisj ⟨n, hn⟩),
      masksDisjointList_revPrefix mc0 mc1 hlt hdisj n (Nat.le_of_succ_le hn)⟩

end K6Bridge

open K6Bridge

def inl6 (i : Fin 6) : Fin (2 * 6) := ⟨i.1, by omega⟩
def inr6_raw (j : Fin 6) : Fin (2 * 6) := ⟨j.1 + 6, by omega⟩

lemma inl6_injective : Function.Injective inl6 := fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
lemma inr6_raw_injective : Function.Injective inr6_raw := fun _ _ h ↦ Fin.ext (by
  have := Fin.mk.inj h; omega)
lemma inl6_ne_inr6_raw (i j : Fin 6) : inl6 i ≠ inr6_raw j := by
  intro h; have := Fin.mk.inj h; omega

def baseBlock6 : JVert 6 :=
  ⟨univ.image inl6, by rw [card_image_of_injective _ inl6_injective, card_univ, Fintype.card_fin]⟩

lemma mem_baseBlock6_iff (x : Fin (2 * 6)) :
    x ∈ baseBlock6.val ↔ ∃ i : Fin 6, inl6 i = x := by
  simp [baseBlock6]

lemma notMem_baseBlock6_iff (x : Fin (2 * 6)) :
    x ∉ baseBlock6.val ↔ ∃ j : Fin 6, inr6_raw j = x := by
  rw [mem_baseBlock6_iff]
  constructor
  · intro h
    by_cases hlt : x.1 < 6
    · exfalso; exact h ⟨⟨x.1, hlt⟩, Fin.ext rfl⟩
    · refine ⟨⟨x.1 - 6, by omega⟩, Fin.ext (by dsimp [inr6_raw]; omega)⟩
  · rintro ⟨j, rfl⟩ ⟨i, hi⟩
    exact inl6_ne_inr6_raw i j hi

/-- **Theorem ($k = 6$)**: $\chi(J(12, 6)) > 7$. -/
theorem chromaticNumber_johnson_12_6 : (6 + 1 : ℕ∞) < J(2 * 6, 6).chromaticNumber := by
  refine @lt_chromaticNumber_of_not_colorable 6 (by decide) ?_
  rintro ⟨C⟩
  let r₀ := C baseBlock6
  let rawBlock (inr : Fin 6 → Fin (2 * 6)) (a1 a2 y1 y2 : Fin 6) : Finset (Fin (2 * 6)) :=
    insert (inr y2) (insert (inr y1) ((baseBlock6.val.erase (inl6 a1)).erase (inl6 a2)))
  let relOfColor (inr : Fin 6 → Fin (2 * 6)) (r : Fin 7) (a1 a2 y1 y2 : Fin 6) : Prop :=
    y1 ≠ y2 ∧ ∃ B : JVert 6, B.val = rawBlock inr a1 a2 y1 y2 ∧ C B = r
  have hrel_sym : ∀ (inr : Fin 6 → Fin (2 * 6)) (r : Fin 7) (a1 a2 y1 y2 : Fin 6),
      relOfColor inr r a1 a2 y1 y2 → relOfColor inr r a1 a2 y2 y1 := by
    rintro inr r a1 a2 y1 y2 ⟨hy12, B, hB, hCB⟩
    refine ⟨hy12.symm, B, ?_, hCB⟩
    rw [hB]; dsimp [rawBlock]; ext w; simp only [mem_insert]; tauto
  have hrel_pair_sym : ∀ (inr : Fin 6 → Fin (2 * 6)) (r : Fin 7) (a1 a2 y1 y2 : Fin 6),
      relOfColor inr r a1 a2 y1 y2 → relOfColor inr r a2 a1 y1 y2 := by
    rintro inr r a1 a2 y1 y2 ⟨hy12, B, hB, hCB⟩
    refine ⟨hy12, B, ?_, hCB⟩
    rw [hB]; dsimp [rawBlock]; ext w; simp only [mem_insert, mem_erase]; tauto
  have hraw0_uniq : ∀ (a1 a2 : Fin 6), a1 ≠ a2 → ∀ y1 : Fin 6,
      ∃! y2 : Fin 6, relOfColor inr6_raw r₀ a1 a2 y1 y2 := by
    intro a1 a2 ha12 y1
    let Pleft := (baseBlock6.val.erase (inl6 a1)).erase (inl6 a2)
    have ha1m : inl6 a1 ∈ baseBlock6.val := (mem_baseBlock6_iff _).2 ⟨a1, rfl⟩
    have ha2m : inl6 a2 ∈ baseBlock6.val.erase (inl6 a1) :=
      mem_erase.2 ⟨inl6_injective.ne ha12.symm, (mem_baseBlock6_iff _).2 ⟨a2, rfl⟩⟩
    have hPl_card : #Pleft = 4 := by
      dsimp [Pleft]; rw [card_erase_of_mem ha2m, card_erase_of_mem ha1m, baseBlock6.2]
    have hy1_not : inr6_raw y1 ∉ Pleft := by
      intro h; obtain ⟨i, hi⟩ := (mem_baseBlock6_iff _).1 (erase_subset _ _ (erase_subset _ _ h))
      exact inl6_ne_inr6_raw i y1 hi
    let T := insert (inr6_raw y1) Pleft
    have hTcard : #T = 6 - 1 := by dsimp [T]; rw [card_insert_of_notMem hy1_not, hPl_card]
    obtain ⟨B, ⟨hTB, hCB⟩, hBuniq⟩ := @existsUnique_superset_of_color 6 (by decide) C r₀ T hTcard
    have hdiff : #(B.val \ T) = 1 := by rw [card_sdiff, inter_eq_left.2 hTB, B.2, hTcard]
    obtain ⟨z, hz⟩ := card_eq_one.1 hdiff
    have hzm : z ∈ B.val \ T := by rw [hz]; simp
    have hzB : z ∈ B.val := (mem_sdiff.1 hzm).1
    have hzT : z ∉ T := (mem_sdiff.1 hzm).2
    have hBval : B.val = insert z T := by
      ext w; simp only [mem_insert]
      refine ⟨fun hw ↦ ?_, fun h ↦ h.elim (fun e ↦ e ▸ hzB) (fun hwT ↦ hTB hwT)⟩
      by_cases hwT : w ∈ T
      · exact Or.inr hwT
      · left; have : w ∈ B.val \ T := mem_sdiff.2 ⟨hw, hwT⟩; rw [hz, mem_singleton] at this; exact this
    have hz_not_base : z ∉ baseBlock6.val := by
      intro hzb
      have hadj : J(2 * 6, 6).Adj B baseBlock6 := by
        rw [johnson_adj]
        have hinter : B.val ∩ baseBlock6.val = insert z Pleft := by
          ext w; rw [hBval]
          simp only [T, mem_inter, mem_insert]
          constructor
          · rintro ⟨rfl | rfl | hwPl, hwb⟩
            · exact Or.inl rfl
            · exfalso; obtain ⟨i, hi⟩ := (mem_baseBlock6_iff _).1 hwb; exact inl6_ne_inr6_raw i y1 hi
            · exact Or.inr hwPl
          · rintro (rfl | hwPl)
            · exact ⟨Or.inl rfl, hzb⟩
            · exact ⟨Or.inr (Or.inr hwPl), erase_subset _ _ (erase_subset _ _ hwPl)⟩
        have hzPl : z ∉ Pleft := fun h ↦ hzT (mem_insert_of_mem h)
        rw [hinter, card_insert_of_notMem hzPl, hPl_card]
      exact C.valid hadj hCB
    obtain ⟨y2, rfl⟩ := (notMem_baseBlock6_iff z).1 hz_not_base
    have hy12 : y1 ≠ y2 := fun h ↦ hzT (by rw [← h]; exact mem_insert_self _ _)
    refine ⟨y2, ⟨hy12, B, hBval, hCB⟩, ?_⟩
    rintro y2' ⟨hy12', B', hB', hCB'⟩
    have hBB' : B' = B := hBuniq B' ⟨by rw [hB']; exact subset_insert _ _, hCB'⟩
    have hin : inr6_raw y2' ∈ insert (inr6_raw y2) T := by
      rw [← hBval, ← hBB', hB']; exact mem_insert_self _ _
    rcases mem_insert.1 hin with heq | hinT
    · exact inr6_raw_injective heq
    · rcases mem_insert.1 hinT with heq1 | hinPl
      · exfalso; exact hy12' (inr6_raw_injective heq1).symm
      · exfalso
        obtain ⟨i, hi⟩ := (mem_baseBlock6_iff _).1 (erase_subset _ _ (erase_subset _ _ hinPl))
        exact inl6_ne_inr6_raw i y2' hi
  have hrel_star_disj : ∀ (inr : Fin 6 → Fin (2 * 6)),
      Function.Injective inr → (∀ i j, inl6 i ≠ inr j) →
      ∀ (r : Fin 7) (a a' a'' y1 y2 : Fin 6),
        a' ≠ a → a'' ≠ a → a' ≠ a'' →
        relOfColor inr r a a' y1 y2 → ¬ relOfColor inr r a a'' y1 y2 := by
    rintro inr hinr_inj hdisj_lr r a a' a'' y1 y2 ha' ha'' ha'a'' ⟨hy12, B1, hB1, hCB1⟩ ⟨_, B2, hB2, hCB2⟩
    have hadj : J(2 * 6, 6).Adj B1 B2 := by
      rw [johnson_adj]
      let P3 := ((baseBlock6.val.erase (inl6 a)).erase (inl6 a')).erase (inl6 a'')
      have hinter : B1.val ∩ B2.val = insert (inr y2) (insert (inr y1) P3) := by
        ext w; rw [hB1, hB2]
        by_cases hwy2 : w = inr y2
        · subst hwy2; simp [rawBlock]
        · by_cases hwy1 : w = inr y1
          · subst hwy1; simp [rawBlock]
          · simp only [rawBlock, mem_inter, mem_insert, hwy2, hwy1, false_or, P3, mem_erase]
            tauto
      have ha_m : inl6 a ∈ baseBlock6.val := (mem_baseBlock6_iff _).2 ⟨a, rfl⟩
      have ha'_m : inl6 a' ∈ baseBlock6.val.erase (inl6 a) :=
        mem_erase.2 ⟨inl6_injective.ne ha', (mem_baseBlock6_iff _).2 ⟨a', rfl⟩⟩
      have ha''_m : inl6 a'' ∈ (baseBlock6.val.erase (inl6 a)).erase (inl6 a') :=
        mem_erase.2 ⟨inl6_injective.ne ha'a''.symm,
          mem_erase.2 ⟨inl6_injective.ne ha'', (mem_baseBlock6_iff _).2 ⟨a'', rfl⟩⟩⟩
      have hP3c : #P3 = 3 := by
        dsimp [P3]; rw [card_erase_of_mem ha''_m, card_erase_of_mem ha'_m, card_erase_of_mem ha_m, baseBlock6.2]
      have hy1_not : inr y1 ∉ P3 := by
        intro h; obtain ⟨i, hi⟩ := (mem_baseBlock6_iff _).1 (erase_subset _ _ (erase_subset _ _ (erase_subset _ _ h)))
        exact hdisj_lr i y1 hi
      have hy2_not : inr y2 ∉ insert (inr y1) P3 := by
        rw [mem_insert, not_or]
        refine ⟨hinr_inj.ne hy12.symm, fun h ↦ ?_⟩
        obtain ⟨i, hi⟩ := (mem_baseBlock6_iff _).1 (erase_subset _ _ (erase_subset _ _ (erase_subset _ _ h)))
        exact hdisj_lr i y2 hi
      rw [hinter, card_insert_of_notMem hy2_not, card_insert_of_notMem hy1_not, hP3c]
    exact C.valid hadj (hCB1.trans hCB2.symm)
  -- Package `inr6` as an opaque existential witness so elaborator WHNF never unfolds `σEquiv`!
  have hex_inr6 : ∃ inr6 : Fin 6 → Fin (2 * 6),
      Function.Injective inr6 ∧
      (∀ i j : Fin 6, inl6 i ≠ inr6 j) ∧
      (∀ x : Fin (2 * 6), x ∉ baseBlock6.val ↔ ∃ j : Fin 6, inr6 j = x) ∧
      (∀ (a1 a2 : Fin 6), a1 ≠ a2 → ∀ y1 : Fin 6, ∃! y2 : Fin 6, relOfColor inr6 r₀ a1 a2 y1 y2) ∧
      (∀ (j : Fin 6), j ≠ 0 → relOfColor inr6 r₀ 0 j 0 j) := by
    let σ : Fin 6 → Fin 6 := fun j ↦
      if hj : j = 0 then 0 else (hraw0_uniq 0 j (Ne.symm hj) 0).choose
    have hσ0 : σ 0 = 0 := by simp [σ]
    have hσ_spec : ∀ (j : Fin 6) (hj : j ≠ 0), relOfColor inr6_raw r₀ 0 j 0 (σ j) := by
      intro j hj
      have heq : σ j = (hraw0_uniq 0 j (Ne.symm hj) 0).choose := by simp [σ, hj]
      rw [heq]
      exact (hraw0_uniq 0 j (Ne.symm hj) 0).choose_spec.1
    have hσ_inj : Function.Injective σ := by
      intro j1 j2 heq
      by_contra hne
      by_cases hj1 : j1 = 0
      · subst hj1
        have hspec := hσ_spec j2 (Ne.symm hne)
        rw [← heq, hσ0] at hspec
        exact hspec.1 rfl
      · by_cases hj2 : j2 = 0
        · subst hj2
          have hspec := hσ_spec j1 hne
          rw [heq, hσ0] at hspec
          exact hspec.1 rfl
        · have hs1 := hσ_spec j1 hj1
          have hs2 := hσ_spec j2 hj2
          rw [← heq] at hs2
          exact hrel_star_disj inr6_raw inr6_raw_injective inl6_ne_inr6_raw r₀ 0 j1 j2 0 (σ j1)
            hj1 hj2 hne hs1 hs2
    let σEquiv : Fin 6 ≃ Fin 6 :=
      Equiv.ofBijective σ ((Fintype.bijective_iff_injective_and_card σ).2 ⟨hσ_inj, rfl⟩)
    let inr6' : Fin 6 → Fin (2 * 6) := fun y ↦ inr6_raw (σEquiv y)
    refine ⟨inr6', inr6_raw_injective.comp σEquiv.injective,
      fun i j ↦ inl6_ne_inr6_raw i (σEquiv j), ?_, ?_, ?_⟩
    · intro x
      rw [notMem_baseBlock6_iff]
      constructor
      · rintro ⟨j, rfl⟩; exact ⟨σEquiv.symm j, by simp [inr6']⟩
      · rintro ⟨j, rfl⟩; exact ⟨σEquiv j, rfl⟩
    · intro a1 a2 ha12 y1
      obtain ⟨w2, hw2, hw2U⟩ := hraw0_uniq a1 a2 ha12 (σEquiv y1)
      refine ⟨σEquiv.symm w2, ?_, ?_⟩
      · obtain ⟨hne_w, B, hB, hCB⟩ := hw2
        refine ⟨fun h ↦ hne_w (by have := congrArg σEquiv h; simpa using this), B, ?_, hCB⟩
        simpa [rawBlock, inr6'] using hB
      · rintro y2' ⟨hne', B', hB', hCB'⟩
        have hraw' : relOfColor inr6_raw r₀ a1 a2 (σEquiv y1) (σEquiv y2') :=
          ⟨σEquiv.injective.ne hne', B', hB', hCB'⟩
        have heq := hw2U (σEquiv y2') hraw'
        exact σEquiv.injective (by simp [heq])
    · intro j hj
      obtain ⟨_, B, hB, hCB⟩ := hσ_spec j hj
      refine ⟨hj.symm, B, ?_, hCB⟩
      have h0eq : σEquiv 0 = 0 := hσ0
      have hjeq : σEquiv j = σ j := rfl
      simpa [rawBlock, inr6', h0eq, hjeq] using hB
  obtain ⟨inr6, hinr6_inj, hinl_ne_inr6, notMem_baseBlock6_inr6, h0_uniq, h0_norm⟩ := hex_inr6
  obtain ⟨m0, hm0_spec⟩ : ∃ m0 : Fin 15 → Nat, ∀ e : Fin 15,
      m0 e ∈ all1Factors ∧ m0 e < 32768 ∧
      ∀ b : Fin 15, (((m0 e).testBit b.1 = true) ↔
        relOfColor inr6 r₀ (edgeU e) (edgeV e) (edgeU b) (edgeV b)) := by
    have hm0_ex : ∀ e : Fin 15, ∃ m ∈ all1Factors, m < 32768 ∧
        ∀ b : Fin 15, ((m.testBit b.1 = true) ↔ relOfColor inr6 r₀ (edgeU e) (edgeV e) (edgeU b) (edgeV b)) :=
      fun e ↦ exists_oneFactor_mask (relOfColor inr6 r₀ (edgeU e) (edgeV e))
        (hrel_sym inr6 r₀ _ _) (fun _ hu ↦ hu.1 rfl) (h0_uniq _ _ (edgeU_ne_edgeV e))
    exact ⟨fun e ↦ (hm0_ex e).choose, fun e ↦ (hm0_ex e).choose_spec⟩
  have hm0_norm : ∀ (idx : Nat) (h : idx < 5), (m0 ⟨idx, by omega⟩).testBit idx = true := by
    intro idx h
    let e : Fin 15 := ⟨idx, by omega⟩
    rw [(hm0_spec e).2.2 e]
    have heU : edgeU e = 0 := by
      rcases idx with _ | _ | _ | _ | _ | idx
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · omega
    have heV_ne : edgeV e ≠ 0 := by have := edgeU_lt_edgeV e; rw [heU] at this; exact this.ne'
    rw [heU]
    exact h0_norm (edgeV e) heV_ne
  have shareOne_unpack : ∀ {i j : Fin 15}, shareOne j i = true →
      ∀ {R : Fin 6 → Fin 6 → Fin 6 → Fin 6 → Prop},
        (∀ u v y1 y2, R u v y1 y2 → R v u y1 y2) →
        (∀ a a' a'' y1 y2, a' ≠ a → a'' ≠ a → a' ≠ a'' → R a a' y1 y2 → ¬ R a a'' y1 y2) →
        ∀ y1 y2, ¬ (R (edgeU i) (edgeV i) y1 y2 ∧ R (edgeU j) (edgeV j) y1 y2) := by
    intro i j hsh R hsymP hstar y1 y2 ⟨hRi, hRj⟩
    dsimp [shareOne] at hsh
    simp only [Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, beq_iff_eq] at hsh
    obtain ⟨hji, hcases⟩ := hsh
    have hij_pair_ne : ¬ (edgeU j = edgeU i ∧ edgeV j = edgeV i) := by
      rintro ⟨h1, h2⟩
      apply hji
      rw [← pairIdx_edgeU_edgeV j, ← pairIdx_edgeU_edgeV i, h1, h2]
    rcases hcases with ((huu | huv) | hvu) | hvv
    · have hvv_ne : edgeV i ≠ edgeV j := fun h ↦ hij_pair_ne ⟨huu, h.symm⟩
      rw [huu] at hRj
      exact hstar (edgeU i) (edgeV i) (edgeV j) y1 y2
        (edgeU_ne_edgeV i).symm (huu ▸ (edgeU_ne_edgeV j).symm) hvv_ne hRi hRj
    · have hne : edgeU i ≠ edgeV j := by
        have h1 := edgeU_lt_edgeV j; have h2 := edgeU_lt_edgeV i; omega
      have hRi' := hsymP _ _ _ _ hRi
      rw [huv] at hRj
      exact hstar (edgeV i) (edgeU i) (edgeV j) y1 y2
        (edgeU_ne_edgeV i) (huv ▸ (edgeU_ne_edgeV j).symm) hne hRi' hRj
    · have hne : edgeV i ≠ edgeU j := by
        have h1 := edgeU_lt_edgeV j; have h2 := edgeU_lt_edgeV i; omega
      have hRj' := hsymP _ _ _ _ hRj
      rw [hvu] at hRj'
      exact hstar (edgeU i) (edgeV i) (edgeU j) y1 y2
        (edgeU_ne_edgeV i).symm (hvu ▸ edgeU_ne_edgeV j) hne hRi hRj'
    · have huu_ne : edgeU i ≠ edgeU j := fun h ↦ hij_pair_ne ⟨h.symm, hvv⟩
      have hRi' := hsymP _ _ _ _ hRi
      have hRj' := hsymP _ _ _ _ hRj
      rw [hvv] at hRj'
      exact hstar (edgeV i) (edgeU i) (edgeU j) y1 y2
        (edgeU_ne_edgeV i) (hvv ▸ edgeU_ne_edgeV j) huu_ne hRi' hRj'
  have hm0_disj : ∀ (i j : Fin 15), shareOne j i = true →
      ∀ b : Fin 15, ¬ ((m0 i).testBit b.1 = true ∧ (m0 j).testBit b.1 = true) := by
    intro i j hsh b ⟨hb1, hb2⟩
    rw [(hm0_spec i).2.2 b] at hb1
    rw [(hm0_spec j).2.2 b] at hb2
    exact shareOne_unpack hsh (hrel_pair_sym inr6 r₀)
      (hrel_star_disj inr6 hinr6_inj hinl_ne_inr6 r₀) (edgeU b) (edgeV b) ⟨hb1, hb2⟩
  -- Prove `hm0_tri` without any `simp` calls that evaluate DecidableEq on `inr6`!
  have hm0_tri : hasFreeTriangle (m0 0 ||| m0 1 ||| m0 5) = true := by
    obtain ⟨e0, ⟨hn0, hn1⟩, hn5⟩ := exists_free_edge_of_three_1factors
      (hm0_spec 0).1 (hm0_spec 1).1 (hm0_spec 5).1
    obtain ⟨y1, hy1_eq⟩ : ∃ y1, y1 = edgeU e0 := ⟨edgeU e0, rfl⟩
    obtain ⟨y2, hy2_eq⟩ : ∃ y2, y2 = edgeV e0 := ⟨edgeV e0, rfl⟩
    have hy12 : y1 ≠ y2 := by rw [hy1_eq, hy2_eq]; exact edgeU_ne_edgeV e0
    have hnot0 : ¬ relOfColor inr6 r₀ 0 1 y1 y2 := by
      intro h; rw [hy1_eq, hy2_eq] at h; have := ((hm0_spec 0).2.2 e0).2 h; rw [this] at hn0; cases hn0
    have hnot1 : ¬ relOfColor inr6 r₀ 0 2 y1 y2 := by
      intro h; rw [hy1_eq, hy2_eq] at h; have := ((hm0_spec 1).2.2 e0).2 h; rw [this] at hn1; cases hn1
    have hnot5 : ¬ relOfColor inr6 r₀ 1 2 y1 y2 := by
      intro h; rw [hy1_eq, hy2_eq] at h; have := ((hm0_spec 5).2.2 e0).2 h; rw [this] at hn5; cases hn5
    let S3 : Finset (Fin (2 * 6)) := {inl6 3, inl6 4, inl6 5}
    have hS3c : #S3 = 3 := by decide
    let T := insert (inr6 y2) (insert (inr6 y1) S3)
    have hy1_notS3 : inr6 y1 ∉ S3 := by
      change inr6 y1 ∉ ({inl6 3, inl6 4, inl6 5} : Finset _)
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨(hinl_ne_inr6 3 y1).symm, (hinl_ne_inr6 4 y1).symm, (hinl_ne_inr6 5 y1).symm⟩
    have hy2_not : inr6 y2 ∉ insert (inr6 y1) S3 := by
      rw [mem_insert, not_or]
      refine ⟨hinr6_inj.ne hy12.symm, ?_⟩
      change inr6 y2 ∉ ({inl6 3, inl6 4, inl6 5} : Finset _)
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨(hinl_ne_inr6 3 y2).symm, (hinl_ne_inr6 4 y2).symm, (hinl_ne_inr6 5 y2).symm⟩
    have hTcard : #T = 6 - 1 := by
      change #(insert (inr6 y2) (insert (inr6 y1) S3)) = 5
      rw [card_insert_of_notMem hy2_not, card_insert_of_notMem hy1_notS3, hS3c]
    obtain ⟨B, ⟨hTB, hCB⟩, -⟩ := @existsUnique_superset_of_color 6 (by decide) C r₀ T hTcard
    have hdiff : #(B.val \ T) = 1 := by rw [card_sdiff, inter_eq_left.2 hTB, B.2, hTcard]
    obtain ⟨z, hz⟩ := card_eq_one.1 hdiff
    have hzm : z ∈ B.val \ T := by rw [hz]; exact mem_singleton_self z
    have hzB : z ∈ B.val := (mem_sdiff.1 hzm).1
    have hzT : z ∉ T := (mem_sdiff.1 hzm).2
    have hBval : B.val = insert z T := by
      ext w; simp only [mem_insert]
      refine ⟨fun hw ↦ ?_, fun h ↦ h.elim (fun e ↦ e ▸ hzB) (fun hwT ↦ hTB hwT)⟩
      by_cases hwT : w ∈ T
      · exact Or.inr hwT
      · left; have : w ∈ B.val \ T := mem_sdiff.2 ⟨hw, hwT⟩; rw [hz, mem_singleton] at this; exact this
    have hS3_0 : insert (inl6 0) S3 = (baseBlock6.val.erase (inl6 1)).erase (inl6 2) := by
      ext w; simp only [S3, mem_insert, mem_singleton, mem_erase, mem_baseBlock6_iff]
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨inl6_injective.ne (by decide), inl6_injective.ne (by decide), 0, rfl⟩
        · exact ⟨inl6_injective.ne (by decide), inl6_injective.ne (by decide), 3, rfl⟩
        · exact ⟨inl6_injective.ne (by decide), inl6_injective.ne (by decide), 4, rfl⟩
        · exact ⟨inl6_injective.ne (by decide), inl6_injective.ne (by decide), 5, rfl⟩
      · rintro ⟨hne2, hne1, i, rfl⟩
        fin_cases i
        · exact Or.inl rfl
        · exact (hne1 rfl).elim
        · exact (hne2 rfl).elim
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
    have hS3_1 : insert (inl6 1) S3 = (baseBlock6.val.erase (inl6 0)).erase (inl6 2) := by
      ext w; simp only [S3, mem_insert, mem_singleton, mem_erase, mem_baseBlock6_iff]
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨inl6_injective.ne (by decide), inl6_injective.ne (by decide), 1, rfl⟩
        · exact ⟨inl6_injective.ne (by decide), inl6_injective.ne (by decide), 3, rfl⟩
        · exact ⟨inl6_injective.ne (by decide), inl6_injective.ne (by decide), 4, rfl⟩
        · exact ⟨inl6_injective.ne (by decide), inl6_injective.ne (by decide), 5, rfl⟩
      · rintro ⟨hne2, hne0, i, rfl⟩
        fin_cases i
        · exact (hne0 rfl).elim
        · exact Or.inl rfl
        · exact (hne2 rfl).elim
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
    have hS3_2 : insert (inl6 2) S3 = (baseBlock6.val.erase (inl6 0)).erase (inl6 1) := by
      ext w; simp only [S3, mem_insert, mem_singleton, mem_erase, mem_baseBlock6_iff]
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨inl6_injective.ne (by decide), inl6_injective.ne (by decide), 2, rfl⟩
        · exact ⟨inl6_injective.ne (by decide), inl6_injective.ne (by decide), 3, rfl⟩
        · exact ⟨inl6_injective.ne (by decide), inl6_injective.ne (by decide), 4, rfl⟩
        · exact ⟨inl6_injective.ne (by decide), inl6_injective.ne (by decide), 5, rfl⟩
      · rintro ⟨hne1, hne0, i, rfl⟩
        fin_cases i
        · exact (hne0 rfl).elim
        · exact (hne1 rfl).elim
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
    have hz_not_base : z ∉ baseBlock6.val := by
      rw [mem_baseBlock6_iff]
      rintro ⟨i, rfl⟩
      have hswap : insert (inl6 i) T = insert (inr6 y2) (insert (inr6 y1) (insert (inl6 i) S3)) := by
        ext w; simp only [T, mem_insert]; tauto
      fin_cases i
      · apply hnot5; refine ⟨hy12, B, ?_, hCB⟩; rw [hBval, hswap]; change insert (inr6 y2) (insert (inr6 y1) (insert (inl6 0) S3)) = _; rw [hS3_0]
      · apply hnot1; refine ⟨hy12, B, ?_, hCB⟩; rw [hBval, hswap]; change insert (inr6 y2) (insert (inr6 y1) (insert (inl6 1) S3)) = _; rw [hS3_1]
      · apply hnot0; refine ⟨hy12, B, ?_, hCB⟩; rw [hBval, hswap]; change insert (inr6 y2) (insert (inr6 y1) (insert (inl6 2) S3)) = _; rw [hS3_2]
      · exact hzT (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
      · exact hzT (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))
      · exact hzT (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
          (mem_insert_of_mem (mem_singleton_self _)))))
    obtain ⟨y3, rfl⟩ := (notMem_baseBlock6_inr6 z).1 hz_not_base
    have hy13 : y1 ≠ y3 := fun h ↦ hzT (by rw [← h]; exact mem_insert_of_mem (mem_insert_self _ _))
    have hy23 : y2 ≠ y3 := fun h ↦ hzT (by rw [← h]; exact mem_insert_self _ _)
    have hno_tri_rel : ∀ (a1 a2 u v : Fin 6),
        ((a1 = 0 ∧ a2 = 1) ∨ (a1 = 0 ∧ a2 = 2) ∨ (a1 = 1 ∧ a2 = 2)) →
        (u = y1 ∨ u = y2 ∨ u = y3) → (v = y1 ∨ v = y2 ∨ v = y3) →
        ¬ relOfColor inr6 r₀ a1 a2 u v := by
      rintro a1 a2 u v ha hu hv ⟨huv, B', hB', hCB'⟩
      have hS3_sub : S3 ⊆ (baseBlock6.val.erase (inl6 a1)).erase (inl6 a2) := by
        rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [← hS3_2]; exact subset_insert _ _
        · rw [← hS3_1]; exact subset_insert _ _
        · rw [← hS3_0]; exact subset_insert _ _
      let U5 := insert (inr6 v) (insert (inr6 u) S3)
      have hu_not : inr6 u ∉ S3 := by
        change inr6 u ∉ ({inl6 3, inl6 4, inl6 5} : Finset _)
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨(hinl_ne_inr6 3 u).symm, (hinl_ne_inr6 4 u).symm, (hinl_ne_inr6 5 u).symm⟩
      have hv_not : inr6 v ∉ insert (inr6 u) S3 := by
        rw [mem_insert, not_or]
        refine ⟨hinr6_inj.ne huv.symm, ?_⟩
        change inr6 v ∉ ({inl6 3, inl6 4, inl6 5} : Finset _)
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨(hinl_ne_inr6 3 v).symm, (hinl_ne_inr6 4 v).symm, (hinl_ne_inr6 5 v).symm⟩
      have hU5c : #U5 = 6 - 1 := by
        change #(insert (inr6 v) (insert (inr6 u) S3)) = 5
        rw [card_insert_of_notMem hv_not, card_insert_of_notMem hu_not, hS3c]
      have hU5_B : U5 ⊆ B.val := by
        intro w hw; rw [hBval]
        simp only [U5, T, mem_insert] at hw ⊢
        rcases hw with rfl | rfl | hwS
        · rcases hv with hv1 | hv2 | hv3
          · rw [hv1]; exact Or.inr (Or.inr (Or.inl rfl))
          · rw [hv2]; exact Or.inr (Or.inl rfl)
          · rw [hv3]; exact Or.inl rfl
        · rcases hu with hu1 | hu2 | hu3
          · rw [hu1]; exact Or.inr (Or.inr (Or.inl rfl))
          · rw [hu2]; exact Or.inr (Or.inl rfl)
          · rw [hu3]; exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr hwS))
      have hU5_B' : U5 ⊆ B'.val := by
        intro w hw; rw [hB']; dsimp [rawBlock]
        simp only [U5, mem_insert] at hw ⊢
        rcases hw with rfl | rfl | hwS
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (hS3_sub hwS))
      have hBB' : B = B' :=
        (@existsUnique_superset_of_color 6 (by decide) C r₀ U5 hU5c).unique
          ⟨hU5_B, hCB⟩ ⟨hU5_B', hCB'⟩
      have hex_low : ∃ i : Fin 6, (i = 0 ∨ i = 1 ∨ i = 2) ∧ inl6 i ∈ B'.val := by
        rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨2, Or.inr (Or.inr rfl), ?_⟩
          rw [hB']; dsimp [rawBlock]; rw [← hS3_2]
          exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
        · refine ⟨1, Or.inr (Or.inl rfl), ?_⟩
          rw [hB']; dsimp [rawBlock]; rw [← hS3_1]
          exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
        · refine ⟨0, Or.inl rfl, ?_⟩
          rw [hB']; dsimp [rawBlock]; rw [← hS3_0]
          exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
      obtain ⟨i, hi012, hiB'⟩ := hex_low
      rw [← hBB', hBval] at hiB'
      simp only [T, S3, mem_insert, mem_singleton] at hiB'
      rcases hiB' with h | h | h | h | h | h
      · exact hinl_ne_inr6 i y3 h
      · exact hinl_ne_inr6 i y2 h
      · exact hinl_ne_inr6 i y1 h
      · have := inl6_injective h; subst this; rcases hi012 with h | h | h <;> cases h
      · have := inl6_injective h; subst this; rcases hi012 with h | h | h <;> cases h
      · have := inl6_injective h; subst this; rcases hi012 with h | h | h <;> cases h
    obtain ⟨tm, htm_mem, htm_lt, htm_bits⟩ := exists_triMask hy12 hy13 hy23
    dsimp [hasFreeTriangle]
    rw [List.any_eq_true]
    refine ⟨tm, htm_mem, ?_⟩
    rw [Nat.and_comm]
    refine and_eq_zero_of_no_common_bit htm_lt fun b ⟨htmb, horb⟩ ↦ ?_
    rw [htm_bits b] at htmb
    dsimp [isTriEdge] at htmb
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at htmb
    have hub : edgeU b = y1 ∨ edgeU b = y2 ∨ edgeU b = y3 := by
      rcases htmb with ((((h | h) | h) | h) | h) | h
      · exact Or.inl h.1
      · exact Or.inr (Or.inl h.1)
      · exact Or.inl h.1
      · exact Or.inr (Or.inr h.1)
      · exact Or.inr (Or.inl h.1)
      · exact Or.inr (Or.inr h.1)
    have hvb : edgeV b = y1 ∨ edgeV b = y2 ∨ edgeV b = y3 := by
      rcases htmb with ((((h | h) | h) | h) | h) | h
      · exact Or.inr (Or.inl h.2)
      · exact Or.inl h.2
      · exact Or.inr (Or.inr h.2)
      · exact Or.inl h.2
      · exact Or.inr (Or.inr h.2)
      · exact Or.inr (Or.inl h.2)
    simp only [Nat.testBit_or, Bool.or_eq_true] at horb
    rcases horb with (hm00 | hm01) | hm05
    · rw [(hm0_spec 0).2.2 b] at hm00
      exact hno_tri_rel 0 1 _ _ (Or.inl ⟨rfl, rfl⟩) hub hvb hm00
    · rw [(hm0_spec 1).2.2 b] at hm01
      exact hno_tri_rel 0 2 _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩)) hub hvb hm01
    · rw [(hm0_spec 5).2.2 b] at hm05
      exact hno_tri_rel 1 2 _ _ (Or.inr (Or.inr ⟨rfl, rfl⟩)) hub hvb hm05
  have hex_pi : ∀ r : Fin 7, r ≠ r₀ → ∀ i : Fin 6,
      ∃! j : Fin 6, ∃ B : JVert 6,
        B.val = insert (inr6 j) (baseBlock6.val.erase (inl6 i)) ∧ C B = r := by
    intro r hr i
    let T := baseBlock6.val.erase (inl6 i)
    have hi_mem : inl6 i ∈ baseBlock6.val := (mem_baseBlock6_iff _).2 ⟨i, rfl⟩
    have hTcard : #T = 6 - 1 := by rw [card_erase_of_mem hi_mem, baseBlock6.2]
    obtain ⟨B, ⟨hTB, hCB⟩, hBuniq⟩ := @existsUnique_superset_of_color 6 (by decide) C r T hTcard
    have hdiff : #(B.val \ T) = 1 := by rw [card_sdiff, inter_eq_left.2 hTB, B.2, hTcard]
    obtain ⟨z, hz⟩ := card_eq_one.1 hdiff
    have hzm : z ∈ B.val \ T := by rw [hz]; exact mem_singleton_self z
    have hzB : z ∈ B.val := (mem_sdiff.1 hzm).1
    have hzT : z ∉ T := (mem_sdiff.1 hzm).2
    have hBval : B.val = insert z T := by
      ext w; simp only [mem_insert]
      refine ⟨fun hw ↦ ?_, fun h ↦ h.elim (fun e ↦ e ▸ hzB) (fun hwT ↦ hTB hwT)⟩
      by_cases hwT : w ∈ T
      · exact Or.inr hwT
      · left; have : w ∈ B.val \ T := mem_sdiff.2 ⟨hw, hwT⟩; rw [hz, mem_singleton] at this; exact this
    have hzne_i : z ≠ inl6 i := by
      rintro rfl
      have hBeq : B = baseBlock6 := by
        ext w; change w ∈ B.val ↔ w ∈ baseBlock6.val; rw [hBval, insert_erase hi_mem]
      exact hr (hCB.symm.trans (congrArg C hBeq))
    have hz_not_base : z ∉ baseBlock6.val := fun hzb ↦ hzT (mem_erase.2 ⟨hzne_i, hzb⟩)
    obtain ⟨j, rfl⟩ := (notMem_baseBlock6_inr6 z).1 hz_not_base
    refine ⟨j, ⟨B, hBval, hCB⟩, ?_⟩
    rintro j' ⟨B', hB'val, hCB'⟩
    have hBB' : B' = B := hBuniq B' ⟨by rw [hB'val]; exact subset_insert _ _, hCB'⟩
    have hin : inr6 j' ∈ insert (inr6 j) T := by rw [← hBval, ← hBB', hB'val]; exact mem_insert_self _ _
    rcases mem_insert.1 hin with heq | hinT
    · exact hinr6_inj heq
    · exfalso
      obtain ⟨k', hk'⟩ := (mem_baseBlock6_iff _).1 (erase_subset _ _ hinT)
      exact hinl_ne_inr6 k' j' hk'
  let π : (r : Fin 7) → r ≠ r₀ → Fin 6 → Fin 6 := fun r hr i ↦ (hex_pi r hr i).choose
  have hπ_spec : ∀ (r : Fin 7) (hr : r ≠ r₀) (i : Fin 6),
      ∃ B : JVert 6, B.val = insert (inr6 (π r hr i)) (baseBlock6.val.erase (inl6 i)) ∧ C B = r :=
    fun r hr i ↦ (hex_pi r hr i).choose_spec.1
  have hπ_inj : ∀ (r : Fin 7) (hr : r ≠ r₀), Function.Injective (π r hr) := by
    intro r hr i1 i2 heq
    by_contra hne
    have hne' : i1 ≠ i2 := hne
    obtain ⟨B1, hB1, hCB1⟩ := hπ_spec r hr i1
    obtain ⟨B2, hB2, hCB2⟩ := hπ_spec r hr i2
    have hadj : J(2 * 6, 6).Adj B1 B2 := by
      rw [johnson_adj]
      have hinter : B1.val ∩ B2.val =
          insert (inr6 (π r hr i1)) ((baseBlock6.val.erase (inl6 i1)).erase (inl6 i2)) := by
        ext x; rw [hB1, hB2, ← heq]
        by_cases hxr : x = inr6 (π r hr i1)
        · subst hxr; simp
        · simp only [mem_inter, mem_insert, mem_erase, hxr, false_or]; tauto
      have hi1 : inl6 i1 ∈ baseBlock6.val := (mem_baseBlock6_iff _).2 ⟨i1, rfl⟩
      have hi2 : inl6 i2 ∈ baseBlock6.val.erase (inl6 i1) :=
        mem_erase.2 ⟨inl6_injective.ne hne'.symm, (mem_baseBlock6_iff _).2 ⟨i2, rfl⟩⟩
      have hnot : inr6 (π r hr i1) ∉ (baseBlock6.val.erase (inl6 i1)).erase (inl6 i2) := by
        intro hm
        obtain ⟨k', hk'⟩ := (mem_baseBlock6_iff _).1 (erase_subset _ _ (erase_subset _ _ hm))
        exact hinl_ne_inr6 k' _ hk'
      rw [hinter, card_insert_of_notMem hnot, card_erase_of_mem hi2, card_erase_of_mem hi1, baseBlock6.2]
    exact C.valid hadj (hCB1.trans hCB2.symm)
  have hπ_der : ∀ (r s : Fin 7) (hr : r ≠ r₀) (hs : s ≠ r₀), r ≠ s →
      ∀ i : Fin 6, π r hr i ≠ π s hs i := by
    intro r s hr hs hrs i heq
    obtain ⟨B1, hB1, hCB1⟩ := hπ_spec r hr i
    obtain ⟨B2, hB2, hCB2⟩ := hπ_spec s hs i
    have hBeq : B1 = B2 := by ext x; change x ∈ B1.val ↔ x ∈ B2.val; rw [hB1, hB2, heq]
    exact hrs (hCB1.symm.trans (congrArg C hBeq |>.trans hCB2))
  let nonZeroColors : Finset (Fin 7) := (univ : Finset (Fin 7)).erase r₀
  have hcard_nz : Fintype.card {r // r ∈ nonZeroColors} = Fintype.card (Fin 6) := by
    rw [Fintype.card_coe, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Fintype.card_fin]
  let atZero : {r // r ∈ nonZeroColors} → Fin 6 := fun r ↦ π r.1 (mem_erase.1 r.2).1 0
  have hatZero_inj : Function.Injective atZero := by
    intro r1 r2 heq
    by_contra hne
    have hval : r1.1 ≠ r2.1 := fun h ↦ hne (Subtype.ext h)
    exact hπ_der r1.1 r2.1 (mem_erase.1 r1.2).1 (mem_erase.1 r2.2).1 hval 0 heq
  have hatZero_surj : Function.Surjective atZero :=
    ((Fintype.bijective_iff_injective_and_card atZero).2 ⟨hatZero_inj, hcard_nz⟩).2
  obtain ⟨rc0, hrc0⟩ := hatZero_surj 0
  obtain ⟨rc1, hrc1⟩ := hatZero_surj 1
  let r1 := rc0.1
  let hr1 : r1 ≠ r₀ := (mem_erase.1 rc0.2).1
  let r2 := rc1.1
  let hr2 : r2 ≠ r₀ := (mem_erase.1 rc1.2).1
  have hr12 : r1 ≠ r2 := by
    intro h
    have hsub : rc0 = rc1 := Subtype.ext h
    rw [hsub, hrc1] at hrc0
    exact absurd hrc0 (by decide)
  have hrc_van1 : ∀ (r : Fin 7) (hr : r ≠ r₀) (a1 a2 z : Fin 6), a1 ≠ a2 →
      ¬ relOfColor inr6 r a1 a2 (π r hr a1) z := by
    rintro r hr a1 a2 z ha12 ⟨_, B, hB, hCB⟩
    obtain ⟨B1, hB1, hCB1⟩ := hπ_spec r hr a1
    have hadj : J(2 * 6, 6).Adj B B1 := by
      rw [johnson_adj]
      let Pleft := (baseBlock6.val.erase (inl6 a1)).erase (inl6 a2)
      have hinter : B.val ∩ B1.val = insert (inr6 (π r hr a1)) Pleft := by
        ext w; rw [hB, hB1]; dsimp [rawBlock, Pleft]
        by_cases hwp : w = inr6 (π r hr a1)
        · subst hwp; simp
        · by_cases hwz : w = inr6 z
          · subst hwz
            have hzb : inr6 z ∉ baseBlock6.val.erase (inl6 a1) := by
              intro hm; obtain ⟨k', hk'⟩ := (mem_baseBlock6_iff _).1 (erase_subset _ _ hm)
              exact hinl_ne_inr6 k' z hk'
            simp [hwp, hzb]
          · simp only [mem_inter, mem_insert, hwp, hwz, false_or, mem_erase]; tauto
      have ha1m : inl6 a1 ∈ baseBlock6.val := (mem_baseBlock6_iff _).2 ⟨a1, rfl⟩
      have ha2m : inl6 a2 ∈ baseBlock6.val.erase (inl6 a1) :=
        mem_erase.2 ⟨inl6_injective.ne ha12.symm, (mem_baseBlock6_iff _).2 ⟨a2, rfl⟩⟩
      have hPlc : #Pleft = 4 := by
        dsimp [Pleft]; rw [card_erase_of_mem ha2m, card_erase_of_mem ha1m, baseBlock6.2]
      have hnot : inr6 (π r hr a1) ∉ Pleft := by
        intro hm; obtain ⟨k', hk'⟩ := (mem_baseBlock6_iff _).1 (erase_subset _ _ (erase_subset _ _ hm))
        exact hinl_ne_inr6 k' _ hk'
      rw [hinter, card_insert_of_notMem hnot, hPlc]
    exact C.valid hadj (hCB.trans hCB1.symm)
  have hrc_van2 : ∀ (r : Fin 7) (hr : r ≠ r₀) (a1 a2 z : Fin 6), a1 ≠ a2 →
      ¬ relOfColor inr6 r a1 a2 (π r hr a2) z := by
    intro r hr a1 a2 z ha12 hrel
    exact hrc_van1 r hr a2 a1 z ha12.symm (hrel_pair_sym inr6 r a1 a2 _ _ hrel)
  have hrc_uniq : ∀ (r : Fin 7) (hr : r ≠ r₀) (a1 a2 : Fin 6), a1 ≠ a2 →
      ∀ y1 : Fin 6, y1 ≠ π r hr a1 → y1 ≠ π r hr a2 →
        ∃! y2 : Fin 6, relOfColor inr6 r a1 a2 y1 y2 := by
    intro r hr a1 a2 ha12 y1 hy1_1 hy1_2
    let Pleft := (baseBlock6.val.erase (inl6 a1)).erase (inl6 a2)
    have ha1m : inl6 a1 ∈ baseBlock6.val := (mem_baseBlock6_iff _).2 ⟨a1, rfl⟩
    have ha2m : inl6 a2 ∈ baseBlock6.val.erase (inl6 a1) :=
      mem_erase.2 ⟨inl6_injective.ne ha12.symm, (mem_baseBlock6_iff _).2 ⟨a2, rfl⟩⟩
    have hPlc : #Pleft = 4 := by
      dsimp [Pleft]; rw [card_erase_of_mem ha2m, card_erase_of_mem ha1m, baseBlock6.2]
    have hy1_not : inr6 y1 ∉ Pleft := by
      intro hm; obtain ⟨k', hk'⟩ := (mem_baseBlock6_iff _).1 (erase_subset _ _ (erase_subset _ _ hm))
      exact hinl_ne_inr6 k' y1 hk'
    let T := insert (inr6 y1) Pleft
    have hTcard : #T = 6 - 1 := by dsimp [T]; rw [card_insert_of_notMem hy1_not, hPlc]
    obtain ⟨B, ⟨hTB, hCB⟩, hBuniq⟩ := @existsUnique_superset_of_color 6 (by decide) C r T hTcard
    have hdiff : #(B.val \ T) = 1 := by rw [card_sdiff, inter_eq_left.2 hTB, B.2, hTcard]
    obtain ⟨z, hz⟩ := card_eq_one.1 hdiff
    have hzm : z ∈ B.val \ T := by rw [hz]; exact mem_singleton_self z
    have hzB : z ∈ B.val := (mem_sdiff.1 hzm).1
    have hzT : z ∉ T := (mem_sdiff.1 hzm).2
    have hBval : B.val = insert z T := by
      ext w; simp only [mem_insert]
      refine ⟨fun hw ↦ ?_, fun h ↦ h.elim (fun e ↦ e ▸ hzB) (fun hwT ↦ hTB hwT)⟩
      by_cases hwT : w ∈ T
      · exact Or.inr hwT
      · left; have : w ∈ B.val \ T := mem_sdiff.2 ⟨hw, hwT⟩; rw [hz, mem_singleton] at this; exact this
    have hzne_a1 : z ≠ inl6 a1 := by
      rintro rfl
      have hBeq : B.val = insert (inr6 y1) (baseBlock6.val.erase (inl6 a2)) := by
        rw [hBval]; ext w; simp only [T, Pleft, mem_insert, mem_erase]
        constructor
        · rintro (rfl | rfl | ⟨hw2, _, hwb⟩)
          · exact Or.inr ⟨inl6_injective.ne ha12, ha1m⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hw2, hwb⟩
        · rintro (rfl | ⟨hw2, hwb⟩)
          · exact Or.inr (Or.inl rfl)
          · by_cases hw1 : w = inl6 a1
            · exact Or.inl hw1
            · exact Or.inr (Or.inr ⟨hw2, hw1, hwb⟩)
      exact hy1_2 ((hex_pi r hr a2).unique ⟨B, hBeq, hCB⟩ (hex_pi r hr a2).choose_spec.1)
    have hzne_a2 : z ≠ inl6 a2 := by
      rintro rfl
      have hBeq : B.val = insert (inr6 y1) (baseBlock6.val.erase (inl6 a1)) := by
        rw [hBval]; ext w; simp only [T, Pleft, mem_insert, mem_erase]
        constructor
        · rintro (rfl | rfl | ⟨_, hw1, hwb⟩)
          · exact Or.inr ⟨inl6_injective.ne ha12.symm, (mem_baseBlock6_iff _).2 ⟨a2, rfl⟩⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hw1, hwb⟩
        · rintro (rfl | ⟨hw1, hwb⟩)
          · exact Or.inr (Or.inl rfl)
          · by_cases hw2 : w = inl6 a2
            · exact Or.inl hw2
            · exact Or.inr (Or.inr ⟨hw2, hw1, hwb⟩)
      exact hy1_1 ((hex_pi r hr a1).unique ⟨B, hBeq, hCB⟩ (hex_pi r hr a1).choose_spec.1)
    have hz_not_base : z ∉ baseBlock6.val := fun hzb ↦
      hzT (mem_insert_of_mem (mem_erase.2 ⟨hzne_a2, mem_erase.2 ⟨hzne_a1, hzb⟩⟩))
    obtain ⟨y2, rfl⟩ := (notMem_baseBlock6_inr6 z).1 hz_not_base
    have hy12 : y1 ≠ y2 := fun h ↦ hzT (by rw [← h]; exact mem_insert_self _ _)
    refine ⟨y2, ⟨hy12, B, hBval, hCB⟩, ?_⟩
    rintro y2' ⟨hy12', B', hB', hCB'⟩
    have hBB' : B' = B := hBuniq B' ⟨by rw [hB']; exact subset_insert _ _, hCB'⟩
    have hin : inr6 y2' ∈ insert (inr6 y2) T := by rw [← hBval, ← hBB', hB']; exact mem_insert_self _ _
    rcases mem_insert.1 hin with heq | hinT
    · exact hinr6_inj heq
    · rcases mem_insert.1 hinT with heq1 | hinPl
      · exfalso; exact hy12' (hinr6_inj heq1).symm
      · exfalso
        obtain ⟨k', hk'⟩ := (mem_baseBlock6_iff _).1 (erase_subset _ _ (erase_subset _ _ hinPl))
        exact hinl_ne_inr6 k' y2' hk'
  have hrel_color_disj : ∀ (r s : Fin 7), r ≠ s → ∀ a1 a2 y1 y2 : Fin 6,
      ¬ (relOfColor inr6 r a1 a2 y1 y2 ∧ relOfColor inr6 s a1 a2 y1 y2) := by
    rintro r s hrs a1 a2 y1 y2 ⟨⟨_, B1, hB1, hCB1⟩, ⟨_, B2, hB2, hCB2⟩⟩
    have hBeq : B1 = B2 := by ext w; change w ∈ B1.val ↔ w ∈ B2.val; rw [hB1, hB2]
    exact hrs (hCB1.symm.trans (congrArg C hBeq |>.trans hCB2))
  have hmc_ex : ∀ (r : Fin 7) (hr : r ≠ r₀) (e : Fin 15),
      ∃ m ∈ k4Matchings (pairIdx (π r hr (edgeU e)) (π r hr (edgeV e))), m < 32768 ∧
        ∀ b : Fin 15, ((m.testBit b.1 = true) ↔
          relOfColor inr6 r (edgeU e) (edgeV e) (edgeU b) (edgeV b)) :=
    fun r hr e ↦ exists_k4Matching_mask ((hπ_inj r hr).ne (edgeU_ne_edgeV e))
      (relOfColor inr6 r (edgeU e) (edgeV e))
      (hrel_sym inr6 r _ _) (fun _ hu ↦ hu.1 rfl)
      (fun z ↦ hrc_van1 r hr _ _ z (edgeU_ne_edgeV e))
      (fun z ↦ hrc_van2 r hr _ _ z (edgeU_ne_edgeV e))
      (hrc_uniq r hr _ _ (edgeU_ne_edgeV e))
  obtain ⟨mc0, hmc0_spec⟩ : ∃ mc0 : Fin 15 → Nat, ∀ e : Fin 15,
      mc0 e ∈ k4Matchings (pairIdx (π r1 hr1 (edgeU e)) (π r1 hr1 (edgeV e))) ∧ mc0 e < 32768 ∧
      ∀ b : Fin 15, ((mc0 e).testBit b.1 = true ↔
        relOfColor inr6 r1 (edgeU e) (edgeV e) (edgeU b) (edgeV b)) :=
    ⟨fun e ↦ (hmc_ex r1 hr1 e).choose, fun e ↦ (hmc_ex r1 hr1 e).choose_spec⟩
  obtain ⟨mc1, hmc1_spec⟩ : ∃ mc1 : Fin 15 → Nat, ∀ e : Fin 15,
      mc1 e ∈ k4Matchings (pairIdx (π r2 hr2 (edgeU e)) (π r2 hr2 (edgeV e))) ∧ mc1 e < 32768 ∧
      ∀ b : Fin 15, ((mc1 e).testBit b.1 = true ↔
        relOfColor inr6 r2 (edgeU e) (edgeV e) (edgeU b) (edgeV b)) :=
    ⟨fun e ↦ (hmc_ex r2 hr2 e).choose, fun e ↦ (hmc_ex r2 hr2 e).choose_spec⟩
  have hrevM0_mem : revPrefix m0 15 (le_refl 15) ∈ validM0RevTables :=
    mem_buildM0Aux_of_valid m0 (fun e ↦ ⟨(hm0_spec e).1, (hm0_spec e).2.1⟩)
      hm0_norm hm0_disj hm0_tri 15 (le_refl 15)
  let π0 := π r1 hr1
  let π1 := π r2 hr2
  let piList0 : List (Fin 6) := [π0 0, π0 1, π0 2, π0 3, π0 4, π0 5]
  let piList1 : List (Fin 6) := [π1 0, π1 1, π1 2, π1 3, π1 4, π1 5]
  have hpi0_head : π0 0 = 0 := hrc0
  have hpi1_head : π1 0 = 1 := hrc1
  have hpi0_mem : piList0 ∈ permsWithHead 0 := by
    rw [← hpi0_head]; exact ofFn_mem_permsWithHead (hπ_inj r1 hr1)
  have hpi1_mem : piList1 ∈ permsWithHead 1 := by
    rw [← hpi1_head]; exact ofFn_mem_permsWithHead (hπ_inj r2 hr2)
  have hmc0_mem : (piList0, revPrefix mc0 15 (le_refl 15)) ∈
      findBucket (revPrefix m0 15 (le_refl 15)).reverse 0 := by
    dsimp [findBucket]
    rw [List.mem_flatMap]
    refine ⟨piList0, hpi0_mem, List.mem_map.2 ⟨revPrefix mc0 15 (le_refl 15), ?_, rfl⟩⟩
    exact mem_buildMCAux_of_valid m0 π0 mc0
      (fun e ↦ ⟨(hmc0_spec e).1, (hmc0_spec e).2.1⟩)
      (fun e b ⟨h1, h2⟩ ↦ hrel_color_disj r1 r₀ hr1 _ _ _ _
        ⟨((hmc0_spec e).2.2 b).1 h1, ((hm0_spec e).2.2 b).1 h2⟩)
      (fun i j hsh b ⟨h1, h2⟩ ↦ shareOne_unpack hsh (hrel_pair_sym inr6 r1)
        (hrel_star_disj inr6 hinr6_inj hinl_ne_inr6 r1) (edgeU b) (edgeV b)
        ⟨((hmc0_spec i).2.2 b).1 h1, ((hmc0_spec j).2.2 b).1 h2⟩)
      15 (le_refl 15)
  have hmc1_mem : (piList1, revPrefix mc1 15 (le_refl 15)) ∈
      findBucket (revPrefix m0 15 (le_refl 15)).reverse 1 := by
    dsimp [findBucket]
    rw [List.mem_flatMap]
    refine ⟨piList1, hpi1_mem, List.mem_map.2 ⟨revPrefix mc1 15 (le_refl 15), ?_, rfl⟩⟩
    exact mem_buildMCAux_of_valid m0 π1 mc1
      (fun e ↦ ⟨(hmc1_spec e).1, (hmc1_spec e).2.1⟩)
      (fun e b ⟨h1, h2⟩ ↦ hrel_color_disj r2 r₀ hr2 _ _ _ _
        ⟨((hmc1_spec e).2.2 b).1 h1, ((hm0_spec e).2.2 b).1 h2⟩)
      (fun i j hsh b ⟨h1, h2⟩ ↦ shareOne_unpack hsh (hrel_pair_sym inr6 r2)
        (hrel_star_disj inr6 hinr6_inj hinl_ne_inr6 r2) (edgeU b) (edgeV b)
        ⟨((hmc1_spec i).2.2 b).1 h1, ((hmc1_spec j).2.2 b).1 h2⟩)
      15 (le_refl 15)
  have hder : listsDeranged piList0 piList1 = true := by
    dsimp [piList0, piList1, listsDeranged]
    simp only [Bool.and_eq_true, bne_iff_ne, and_true]
    exact ⟨hπ_der r1 r2 hr1 hr2 hr12 0,
           hπ_der r1 r2 hr1 hr2 hr12 1,
           hπ_der r1 r2 hr1 hr2 hr12 2,
           hπ_der r1 r2 hr1 hr2 hr12 3,
           hπ_der r1 r2 hr1 hr2 hr12 4,
           hπ_der r1 r2 hr1 hr2 hr12 5⟩
  have hmdisj : masksDisjointList (revPrefix mc0 15 (le_refl 15))
      (revPrefix mc1 15 (le_refl 15)) = true :=
    masksDisjointList_revPrefix mc0 mc1 (fun e ↦ (hmc0_spec e).2.1)
      (fun e b ⟨h1, h2⟩ ↦ hrel_color_disj r1 r2 hr12 _ _ _ _
        ⟨((hmc0_spec e).2.2 b).1 h1, ((hmc1_spec e).2.2 b).1 h2⟩)
      15 (le_refl 15)
  exact no_compatible_k6_pair hrevM0_mem hmc0_mem hmc1_mem hder hmdisj

end Erdos835Impl
