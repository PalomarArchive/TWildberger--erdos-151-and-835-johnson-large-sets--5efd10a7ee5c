/-
Copyright 2026 The Formal Conjectures Authors, Tyler Wildberger, and Anugya Sood.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Nat.Sqrt

/-!
# Erdős Problem 151 Theory (`Erdos151Theory.lean`)

Complete, zero-`sorry`, zero-`native_decide`, zero-warning proofs over stock Mathlib `v4.36.0` for:
1. `erdos_151.variants.cliqueFree_three` and exact sharpness `∃ G, G.CliqueFree 3 ∧ τ(G) = n - H(n)`.
2. The Erdős–Gallai–Tuza triangular bound `k * (k + 1) ≤ 2 * n → τ(G) ≤ n - k` and its corollary
   `erdos_151.variants.sqrt_bound` (`τ(G) ≤ n - Nat.sqrt n`).
3. Algebraic Ramsey witnesses (`K₂`, `C₅`, Möbius ladder `M₈`, and `Circ(13, {1, 5})`) proving
   `Erdos151.erdos_151` unconditionally for all `n ≤ 8` and `10 ≤ n ≤ 13`.
-/

@[expose] public section

namespace Erdos151Theory

open SimpleGraph

/-- Mirror of `SimpleGraph.IsBigMaximalClique` for internal structural lemmas. -/
def IsBigMaximalClique' {V : Type*} (G : SimpleGraph V) (s : Finset V) : Prop :=
  Maximal (fun t : Finset V ↦ G.IsClique (t : Set V)) s ∧ 2 ≤ s.card

/-- Mirror of `SimpleGraph.IsCliqueTransversal`. -/
def IsCliqueTransversal' {V : Type*} (G : SimpleGraph V) (T : Finset V) : Prop :=
  ∀ s, IsBigMaximalClique' G s → ∃ v ∈ s, v ∈ T

/-- Mirror of `SimpleGraph.cliqueTransversalNumber`. -/
noncomputable def cliqueTransversalNumber' {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ T : Finset V, IsCliqueTransversal' G T ∧ T.card = k}

/-- Mirror of `Erdos151.H`. -/
noncomputable def H' (n : ℕ) : ℕ :=
  sSup {k | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s}

/-! ### Section 1: Basic Transversal & Lattice Bounds -/

lemma univ_isCliqueTransversal (n : ℕ) (G : SimpleGraph (Fin n)) :
    IsCliqueTransversal' G Finset.univ := by
  intro s hs
  have h2 : 2 ≤ s.card := hs.2
  have hpos : 0 < s.card := by omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
  exact ⟨v, hv, Finset.mem_univ v⟩

lemma transversal_set_nonempty (n : ℕ) (G : SimpleGraph (Fin n)) :
    {k | ∃ T : Finset (Fin n), IsCliqueTransversal' G T ∧ T.card = k}.Nonempty := by
  refine ⟨n, Finset.univ, univ_isCliqueTransversal n G, ?_⟩
  simp

lemma cliqueTransversalNumber_le_of_transversal (n : ℕ) (G : SimpleGraph (Fin n))
    (T : Finset (Fin n)) (hT : IsCliqueTransversal' G T) :
    cliqueTransversalNumber' G ≤ T.card :=
  Nat.sInf_le ⟨T, hT, rfl⟩

lemma compl_card_fin (n : ℕ) (S : Finset (Fin n)) :
    (Finset.univ \ S).card = n - S.card := by
  rw [Finset.card_sdiff]
  simp

lemma exists_two_of_two_le_card {α : Type*} [DecidableEq α] {s : Finset α} (hs : 2 ≤ s.card) :
    ∃ u ∈ s, ∃ v ∈ s, u ≠ v := by
  have h1 : 1 < s.card := by omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h1
  exact ⟨u, hu, v, hv, huv⟩

lemma exists_three_of_card_eq_three {α : Type*} [DecidableEq α] {t : Finset α} (ht : t.card = 3) :
    ∃ u ∈ t, ∃ v ∈ t, ∃ w ∈ t, u ≠ v ∧ v ≠ w ∧ u ≠ w := by
  have h1 : 1 < t.card := by omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h1
  have hvu : v ∈ t.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
  have hrem : 0 < ((t.erase u).erase v).card := by
    rw [Finset.card_erase_of_mem hvu, Finset.card_erase_of_mem hu]
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hrem
  have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
  have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
  have hwt : w ∈ t := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2
  exact ⟨u, hu, v, hv, w, hwt, huv, hwv.symm, hwu.symm⟩

lemma indep_compl_isCliqueTransversal (n : ℕ) (G : SimpleGraph (Fin n))
    (I : Finset (Fin n)) (hI : G.IsIndepSet (I : Set (Fin n))) :
    IsCliqueTransversal' G (Finset.univ \ I) := by
  intro s hs
  obtain ⟨u, hu, v, hv, huv⟩ := exists_two_of_two_le_card hs.2
  have hadj : G.Adj u v := hs.1.prop hu hv huv
  by_cases huI : u ∈ I
  · have hvI : v ∉ I := fun hvI => hI huI hvI huv hadj
    exact ⟨v, hv, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvI⟩⟩
  · exact ⟨u, hu, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huI⟩⟩

/-! ### Section 2: `H(n)` Attains Its Supremum & `cliqueFree_three` + Exact Sharpness -/

lemma bot_cliqueFree_three (n : ℕ) : (⊥ : SimpleGraph (Fin n)).CliqueFree 3 := by
  intro t ht
  have hcard : t.card = 3 := ht.2
  obtain ⟨u, hu, v, hv, huv⟩ := exists_two_of_two_le_card (by omega : 2 ≤ t.card)
  exact ht.1 hu hv huv

lemma H_set_bddAbove (n : ℕ) :
    BddAbove {k | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s} := by
  refine ⟨n, ?_⟩
  intro k hk
  obtain ⟨s, hs⟩ := hk ⊥ (bot_cliqueFree_three n)
  have hcard : s.card = k := hs.2
  have hle : s.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ s
  simpa [hcard] using hle

lemma H_set_nonempty (n : ℕ) :
    {k | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s}.Nonempty := by
  refine ⟨0, ?_⟩
  intro G _
  exact ⟨∅, by simp [SimpleGraph.isNIndepSet_iff]⟩

lemma H_mem (n : ℕ) :
    ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ s, G.IsNIndepSet (H' n) s :=
  Nat.sSup_mem (H_set_nonempty n) (H_set_bddAbove n)

theorem cliqueFree_three_bound (n : ℕ) (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 3) :
    cliqueTransversalNumber' G ≤ n - H' n := by
  obtain ⟨s, hs⟩ := H_mem n G hG
  have hT : IsCliqueTransversal' G (Finset.univ \ s) :=
    indep_compl_isCliqueTransversal n G s hs.1
  calc
    cliqueTransversalNumber' G ≤ (Finset.univ \ s).card :=
      cliqueTransversalNumber_le_of_transversal n G (Finset.univ \ s) hT
    _ = n - s.card := compl_card_fin n s
    _ = n - H' n := by rw [hs.2]

lemma edge_isBigMaximalClique_of_cliqueFree_three {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.CliqueFree 3) {u v : Fin n} (huv : u ≠ v) (hadj : G.Adj u v) :
    IsBigMaximalClique' G ({u, v} : Finset (Fin n)) := by
  have hclq : G.IsClique (({u, v} : Finset (Fin n)) : Set (Fin n)) := by
    intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact hadj
    · exact hadj.symm
    · exact (hxy rfl).elim
  refine ⟨⟨hclq, ?_⟩, ?_⟩
  · intro t ht hsub w hw
    by_contra hwnot
    let tri : Finset (Fin n) := insert w {u, v}
    have htri_sub : (tri : Set (Fin n)) ⊆ (t : Set (Fin n)) := by
      intro z hz
      have hz' : z ∈ tri := hz
      rcases Finset.mem_insert.mp hz' with rfl | hpair
      · exact hw
      · exact hsub hpair
    have htri_clq : G.IsClique (tri : Set (Fin n)) := Set.Pairwise.mono htri_sub ht
    have htri_card : tri.card = 3 := by
      have hnotmem : w ∉ ({u, v} : Finset (Fin n)) := hwnot
      rw [Finset.card_insert_of_notMem hnotmem, Finset.card_pair huv]
    exact hG tri ⟨htri_clq, htri_card⟩
  · rw [Finset.card_pair huv]

theorem sharp_cliqueFree_three (n : ℕ) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ cliqueTransversalNumber' G = n - H' n := by
  have hnot : ¬ (∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ s, G.IsNIndepSet (H' n + 1) s) := by
    intro hmem
    have hle : H' n + 1 ≤ H' n :=
      le_csSup (H_set_bddAbove n) (hmem : H' n + 1 ∈ {k | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s})
    omega
  obtain ⟨G, hG_neg⟩ := Classical.not_forall.mp hnot
  have hG : G.CliqueFree 3 := Classical.not_imp.mp hG_neg |>.1
  have hno_ex : ¬ ∃ s, G.IsNIndepSet (H' n + 1) s := Classical.not_imp.mp hG_neg |>.2
  have hno : ∀ s, ¬ G.IsNIndepSet (H' n + 1) s := fun s hs => hno_ex ⟨s, hs⟩
  refine ⟨G, hG, le_antisymm (cliqueFree_three_bound n G hG) ?_⟩
  obtain ⟨T, hT, hTcard⟩ := Nat.sInf_mem (transversal_set_nonempty n G)
  have hTcard' : T.card = cliqueTransversalNumber' G := hTcard
  rw [← hTcard']
  have hI : G.IsIndepSet ((Finset.univ \ T : Finset (Fin n)) : Set (Fin n)) := by
    intro u hu v hv huv hadj
    simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and] at hu hv
    have he := edge_isBigMaximalClique_of_cliqueFree_three hG huv hadj
    obtain ⟨w, hw_mem, hwT⟩ := hT {u, v} he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem
    rcases hw_mem with rfl | rfl
    · exact hu hwT
    · exact hv hwT
  have hcardT_le : T.card ≤ n := by
    have := Finset.card_le_univ T
    simpa using this
  by_contra hlt
  have hIcard : H' n + 1 ≤ (Finset.univ \ T).card := by
    rw [compl_card_fin]
    omega
  obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hIcard
  have hs_indep : G.IsIndepSet (s : Set (Fin n)) :=
    Set.Pairwise.mono (Finset.coe_subset.mpr hs_sub) hI
  exact hno s ⟨hs_indep, hs_card⟩

/-! ### Section 3: Erdős–Gallai–Tuza Triangular Bound & `sqrt_bound` -/

section EGT
open scoped Classical

lemma union_rel_neighborhood_compl_isCliqueTransversal (n : ℕ) (G : SimpleGraph (Fin n))
    (I R : Finset (Fin n)) (u : Fin n)
    (hI : G.IsIndepSet (I : Set (Fin n)))
    (hcross : ∀ x ∈ I, ∀ y ∈ R, ¬ G.Adj x y) :
    let NR := R.filter (fun y => G.Adj u y)
    IsCliqueTransversal' G (Finset.univ \ (I ∪ NR)) := by
  intro NR s hs
  by_contra hno_hit
  have hsub : s ⊆ I ∪ NR := by
    intro v hv
    by_contra hvnot
    exact hno_hit ⟨v, hv, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvnot⟩⟩
  have hdisj_sI : ∀ x ∈ s, x ∉ I := by
    intro x hxs hxI
    obtain ⟨a, ha, b, hb, hab⟩ := exists_two_of_two_le_card hs.2
    by_cases hxa : x = a
    · subst hxa
      have hadj : G.Adj x b := hs.1.prop hxs hb hab
      rcases Finset.mem_union.mp (hsub hb) with hbI | hbNR
      · exact hI hxI hbI hab hadj
      · exact hcross x hxI b (Finset.mem_filter.mp hbNR).1 hadj
    · have hadj : G.Adj x a := hs.1.prop hxs ha hxa
      rcases Finset.mem_union.mp (hsub ha) with haI | haNR
      · exact hI hxI haI hxa hadj
      · exact hcross x hxI a (Finset.mem_filter.mp haNR).1 hadj
  have hsNR : s ⊆ NR := by
    intro v hv
    rcases Finset.mem_union.mp (hsub hv) with hvI | hvNR
    · exact (hdisj_sI v hv hvI).elim
    · exact hvNR
  have hunot : u ∉ s := by
    intro hus
    exact G.ne_of_adj (Finset.mem_filter.mp (hsNR hus)).2 rfl
  have hins_clq : G.IsClique ((insert u s : Finset (Fin n)) : Set (Fin n)) := by
    intro x hx y hy hxy
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
    rcases hx with rfl | hxs <;> rcases hy with rfl | hys
    · exact (hxy rfl).elim
    · exact (Finset.mem_filter.mp (hsNR hys)).2
    · exact ((Finset.mem_filter.mp (hsNR hxs)).2).symm
    · exact hs.1.prop hxs hys hxy
  have hsub_ins : s ⊆ insert u s := Finset.subset_insert u s
  have hmax := hs.1.2 hins_clq hsub_ins
  exact hunot (hmax (Finset.mem_insert_self u s))

lemma egt_inductive_step (n : ℕ) (G : SimpleGraph (Fin n)) :
    ∀ (m : ℕ) (I R : Finset (Fin n)),
      G.IsIndepSet (I : Set (Fin n)) →
      Disjoint I R →
      (∀ x ∈ I, ∀ y ∈ R, ¬ G.Adj x y) →
      m * (m + 1) ≤ 2 * R.card →
      ∃ S : Finset (Fin n), I.card + m ≤ S.card ∧ IsCliqueTransversal' G (Finset.univ \ S) := by
  intro m
  induction m with
  | zero =>
    intro I R hI _ _ _
    exact ⟨I, by omega, indep_compl_isCliqueTransversal n G I hI⟩
  | succ m ih =>
    intro I R hI hdisj hcross hRcard
    have h2le : 2 ≤ (m + 1) * (m + 1 + 1) :=
      Nat.mul_le_mul (by omega : 1 ≤ m + 1) (by omega : 2 ≤ m + 1 + 1)
    have hRpos : 0 < R.card := by omega
    obtain ⟨u, huR⟩ := Finset.card_pos.mp hRpos
    let NR := R.filter (fun y => G.Adj u y)
    by_cases hNR : m + 1 ≤ NR.card
    · refine ⟨I ∪ NR, ?_, union_rel_neighborhood_compl_isCliqueTransversal n G I R u hI hcross⟩
      have hdisj_INR : Disjoint I NR :=
        hdisj.mono_right (Finset.filter_subset _ R)
      rw [Finset.card_union_of_disjoint hdisj_INR]
      omega
    · let R' := R.filter (fun y => y ≠ u ∧ ¬ G.Adj u y)
      let I' := insert u I
      have huI : u ∉ I := Finset.disjoint_right.mp hdisj huR
      have hI'_indep : G.IsIndepSet (I' : Set (Fin n)) := by
        intro x hx y hy hxy
        simp only [I', Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
        rcases hx with rfl | hxI <;> rcases hy with rfl | hyI
        · exact (hxy rfl).elim
        · exact fun hadj => hcross y hyI x huR hadj.symm
        · exact hcross x hxI y huR
        · exact hI hxI hyI hxy
      have hdisj' : Disjoint I' R' := by
        rw [Finset.disjoint_left]
        intro x hx hxR'
        have hflt := Finset.mem_filter.mp hxR'
        rcases Finset.mem_insert.mp hx with rfl | hxI
        · exact hflt.2.1 rfl
        · exact Finset.disjoint_left.mp hdisj hxI hflt.1
      have hcross' : ∀ x ∈ I', ∀ y ∈ R', ¬ G.Adj x y := by
        intro x hx y hy
        have hyflt := Finset.mem_filter.mp hy
        rcases Finset.mem_insert.mp hx with rfl | hxI
        · exact hyflt.2.2
        · exact hcross x hxI y hyflt.1
      have hR_split : R.card ≤ 1 + NR.card + R'.card := by
        have hsub_part : R ⊆ insert u (NR ∪ R') := by
          intro y hy
          by_cases hyu : y = u
          · simp [hyu]
          · by_cases hadj : G.Adj u y
            · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy, hadj⟩))
            · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, hyu, hadj⟩))
        calc
          R.card ≤ (insert u (NR ∪ R')).card := Finset.card_le_card hsub_part
          _ ≤ 1 + (NR ∪ R').card := by
            have := Finset.card_insert_le u (NR ∪ R')
            omega
          _ ≤ 1 + (NR.card + R'.card) := by
            have := Finset.card_union_le NR R'
            omega
          _ = 1 + NR.card + R'.card := by omega
      have h_expand : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * m + 2 := by
        calc
          (m + 1) * (m + 1 + 1) = (m + 1) * (m + 1) + (m + 1) * 1 := by rw [Nat.mul_add]
          _ = m * (m + 1) + 1 * (m + 1) + (m + 1) * 1 := by rw [Nat.add_mul]
          _ = m * (m + 1) + 2 * m + 2 := by omega
      have hR'card : m * (m + 1) ≤ 2 * R'.card := by omega
      obtain ⟨S, hScard, hST⟩ := ih I' R' hI'_indep hdisj' hcross' hR'card
      have hI'card : I'.card = I.card + 1 := Finset.card_insert_of_notMem huI
      exact ⟨S, by omega, hST⟩

theorem erdos_gallai_tuza_triangular (n k : ℕ) (G : SimpleGraph (Fin n))
    (hk : k * (k + 1) ≤ 2 * n) : cliqueTransversalNumber' G ≤ n - k := by
  have huniv : (Finset.univ : Finset (Fin n)).card = n := by simp
  obtain ⟨S, hScard, hST⟩ := egt_inductive_step n G k ∅ Finset.univ
    (by simp [SimpleGraph.IsIndepSet])
    (Finset.disjoint_empty_left Finset.univ)
    (fun _ hx => (Finset.notMem_empty _ hx).elim)
    (by simpa [huniv] using hk)
  simp only [Finset.card_empty, zero_add] at hScard
  calc
    cliqueTransversalNumber' G ≤ (Finset.univ \ S).card :=
      cliqueTransversalNumber_le_of_transversal n G (Finset.univ \ S) hST
    _ = n - S.card := compl_card_fin n S
    _ ≤ n - k := Nat.sub_le_sub_left hScard n

theorem sqrt_bound (n : ℕ) (G : SimpleGraph (Fin n)) :
    cliqueTransversalNumber' G ≤ n - Nat.sqrt n := by
  let k := Nat.sqrt n
  have hsq : k * k ≤ n := Nat.sqrt_le n
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · have hT := cliqueTransversalNumber_le_of_transversal n G Finset.univ (univ_isCliqueTransversal n G)
    simpa [k, hk0] using hT
  · have hk1 : k + 1 ≤ 2 * k := by omega
    have htri : k * (k + 1) ≤ 2 * n := by
      calc
        k * (k + 1) ≤ k * (2 * k) := Nat.mul_le_mul_left k hk1
        _ = 2 * (k * k) := by rw [← Nat.mul_assoc, Nat.mul_comm k 2, Nat.mul_assoc]
        _ ≤ 2 * n := Nat.mul_le_mul_left 2 hsq
    exact erdos_gallai_tuza_triangular n k G htri

end EGT

/-! ### Section 4: Algebraic Ramsey Upper-Bound Witnesses & Small-`n` Proof of `erdos_151` -/

lemma H_le_of_ramsey_witness {N k : ℕ} (hk : 1 ≤ k) (G₀ : SimpleGraph (Fin N))
    (hcf : G₀.CliqueFree 3) (hno : ∀ s : Finset (Fin N), ¬ G₀.IsNIndepSet k s)
    {n : ℕ} (hn : n ≤ N) : H' n ≤ k - 1 := by
  let emb : Fin n ↪ Fin N := Fin.castLEEmb hn
  let G : SimpleGraph (Fin n) := SimpleGraph.comap emb G₀
  have hG_cf : G.CliqueFree 3 := by
    intro t ht
    refine hcf (t.map emb) ⟨?_, ?_⟩
    · intro x hx y hy hxy
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨a, ha, rfl⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨b, hb, rfl⟩
      exact ht.1 ha hb (fun h => hxy (congrArg emb h))
    · rw [Finset.card_map, ht.2]
  have hG_no : ∀ s : Finset (Fin n), ¬ G.IsNIndepSet k s := by
    intro s hs
    refine hno (s.map emb) ⟨?_, ?_⟩
    · intro x hx y hy hxy hadj
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨a, ha, rfl⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨b, hb, rfl⟩
      exact hs.1 ha hb (fun h => hxy (congrArg emb h)) hadj
    · rw [Finset.card_map, hs.2]
  by_contra hgt
  have hk_le : k ≤ H' n := by omega
  obtain ⟨s, hs⟩ := H_mem n G hG_cf
  have hscard : k ≤ s.card := by have := hs.2; omega
  obtain ⟨s', hs'_sub, hs'_card⟩ := Finset.exists_subset_card_eq hscard
  exact hG_no s' ⟨Set.Pairwise.mono (Finset.coe_subset.mpr hs'_sub) hs.1, hs'_card⟩

/-- Witness 1 (`N = 2, k = 2`): `K₂` is triangle-free with `α = 1`, proving `H(n) ≤ 1` for `n ≤ 2`. -/
lemma H_le_one_of_le_two {n : ℕ} (hn : n ≤ 2) : H' n ≤ 1 := by
  refine H_le_of_ramsey_witness (N := 2) (k := 2) (by omega) ⊤ ?_ ?_ hn
  · intro t ht
    have h1 : t.card = 3 := ht.2
    have h2 : t.card ≤ (Finset.univ : Finset (Fin 2)).card := Finset.card_le_univ t
    simp only [Finset.card_univ, Fintype.card_fin] at h2
    omega
  · intro s hs
    have h1 : s.card = 2 := hs.2
    obtain ⟨u, hu, v, hv, huv⟩ := exists_two_of_two_le_card (by omega : 2 ≤ s.card)
    exact hs.1 hu hv huv huv

/-- Witness 2 (`N = 5, k = 3`): `C₅` on `Fin 5` is triangle-free with `α = 2`. -/
def c5Adj (u v : Fin 5) : Prop :=
  (u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val

instance : DecidableRel c5Adj := fun u v => by
  unfold c5Adj
  infer_instance

def C5Graph : SimpleGraph (Fin 5) where
  Adj := c5Adj
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by
    have := u.isLt
    unfold c5Adj at h
    omega⟩

lemma fin5_exhaust (x : Fin 5) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  revert x; decide

lemma H_le_two_of_le_five {n : ℕ} (hn : n ≤ 5) : H' n ≤ 2 := by
  refine H_le_of_ramsey_witness (N := 5) (k := 3) (by omega) C5Graph ?_ ?_ hn
  · intro t ht
    obtain ⟨u, hu, v, hv, w, hw, huv, hvw, huw⟩ := exists_three_of_card_eq_three ht.2
    have hab : c5Adj u v := ht.1 hu hv huv
    have hbc : c5Adj v w := ht.1 hv hw hvw
    have hac : c5Adj u w := ht.1 hu hw huw
    have := u.isLt; have := v.isLt; have := w.isLt
    unfold c5Adj at hab hbc hac
    omega
  · intro s hs
    have hsc : s.card = 3 := hs.2
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    let sh : Fin 5 ↪ Fin 5 :=
      ⟨fun x => ⟨(x.val + 5 - u₀.val) % 5, Nat.mod_lt _ (by omega)⟩, by
        intro x y hxy
        have hv : (x.val + 5 - u₀.val) % 5 = (y.val + 5 - u₀.val) % 5 := congrArg Fin.val hxy
        have := x.isLt; have := y.isLt; have := u₀.isLt
        ext; omega⟩
    let s' := s.map sh
    have hs'_card : s'.card = 3 := by rw [Finset.card_map, hsc]
    have h0 : (0 : Fin 5) ∈ s' := by
      refine Finset.mem_map.mpr ⟨u₀, hu₀, ?_⟩
      have := u₀.isLt; ext; change (u₀.val + 5 - u₀.val) % 5 = 0; omega
    have hs'_indep : ∀ a ∈ s', ∀ b ∈ s', a ≠ b → ¬ c5Adj a b := by
      intro a ha b hb hab hadj
      rcases Finset.mem_map.mp ha with ⟨x, hx, rfl⟩
      rcases Finset.mem_map.mp hb with ⟨y, hy, rfl⟩
      have hxy : x ≠ y := fun h => hab (congrArg sh h)
      have hadj_xy : C5Graph.Adj x y := by
        change c5Adj x y
        have := x.isLt; have := y.isLt; have := u₀.isLt
        unfold c5Adj at hadj ⊢
        change ((x.val + 5 - u₀.val) % 5 + 1) % 5 = (y.val + 5 - u₀.val) % 5 ∨
               ((y.val + 5 - u₀.val) % 5 + 1) % 5 = (x.val + 5 - u₀.val) % 5 at hadj
        omega
      exact hs.1 hx hy hxy hadj_xy
    have hnot1 : (1 : Fin 5) ∉ s' := fun hm => hs'_indep 0 h0 1 hm (by decide) (by decide)
    have hnot4 : (4 : Fin 5) ∉ s' := fun hm => hs'_indep 0 h0 4 hm (by decide) (by decide)
    have hnot23 : ¬ ((2 : Fin 5) ∈ s' ∧ (3 : Fin 5) ∈ s') := fun ⟨h2, h3⟩ =>
      hs'_indep 2 h2 3 h3 (by decide) (by decide)
    by_cases h2 : (2 : Fin 5) ∈ s'
    · have hnot3 : (3 : Fin 5) ∉ s' := fun h3 => hnot23 ⟨h2, h3⟩
      have hsub : s' ⊆ ({0, 2} : Finset (Fin 5)) := by
        intro x hx
        rcases fin5_exhaust x with rfl | rfl | rfl | rfl | rfl
        · simp
        · exact (hnot1 hx).elim
        · simp
        · exact (hnot3 hx).elim
        · exact (hnot4 hx).elim
      have hle := Finset.card_le_card hsub
      have hc : ({0, 2} : Finset (Fin 5)).card = 2 := by decide
      omega
    · have hsub : s' ⊆ ({0, 3} : Finset (Fin 5)) := by
        intro x hx
        rcases fin5_exhaust x with rfl | rfl | rfl | rfl | rfl
        · simp
        · exact (hnot1 hx).elim
        · exact (h2 hx).elim
        · simp
        · exact (hnot4 hx).elim
      have hle := Finset.card_le_card hsub
      have hc : ({0, 3} : Finset (Fin 5)).card = 2 := by decide
      omega

/-- Witness 3 (`N = 8, k = 4`): 8-vertex Möbius ladder `M₈` (`R(3, 4) = 9` extremal witness). -/
def mobius8Adj (u v : Fin 8) : Prop :=
  (u.val + 1) % 8 = v.val ∨ (v.val + 1) % 8 = u.val ∨ (u.val + 4) % 8 = v.val

instance : DecidableRel mobius8Adj := fun u v => by
  unfold mobius8Adj
  infer_instance

def Mobius8Graph : SimpleGraph (Fin 8) where
  Adj := mobius8Adj
  symm := ⟨fun u v h => by
    have := u.isLt; have := v.isLt
    unfold mobius8Adj at h ⊢
    omega⟩
  loopless := ⟨fun u h => by
    have := u.isLt
    unfold mobius8Adj at h
    omega⟩

lemma fin8_exhaust (x : Fin 8) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by
  revert x; decide

lemma H_le_three_of_le_eight {n : ℕ} (hn : n ≤ 8) : H' n ≤ 3 := by
  refine H_le_of_ramsey_witness (N := 8) (k := 4) (by omega) Mobius8Graph ?_ ?_ hn
  · intro t ht
    obtain ⟨u, hu, v, hv, w, hw, huv, hvw, huw⟩ := exists_three_of_card_eq_three ht.2
    have hab : mobius8Adj u v := ht.1 hu hv huv
    have hbc : mobius8Adj v w := ht.1 hv hw hvw
    have hac : mobius8Adj u w := ht.1 hu hw huw
    have := u.isLt; have := v.isLt; have := w.isLt
    unfold mobius8Adj at hab hbc hac
    omega
  · intro s hs
    have hsc : s.card = 4 := hs.2
    have hind : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ¬ mobius8Adj a b := hs.1
    let D0 : Finset (Fin 8) := {0, 4}
    let D1 : Finset (Fin 8) := {1, 5}
    let D2 : Finset (Fin 8) := {2, 6}
    let D3 : Finset (Fin 8) := {3, 7}
    have hpair : ∀ {a b : Fin 8}, a ≠ b → mobius8Adj a b → (s ∩ {a, b}).card ≤ 1 := by
      intro a b hab hadj
      by_contra hgt
      have hle2 : (s ∩ {a, b}).card ≤ ({a, b} : Finset (Fin 8)).card :=
        Finset.card_le_card Finset.inter_subset_right
      have hp : ({a, b} : Finset (Fin 8)).card = 2 := Finset.card_pair hab
      have heq : s ∩ {a, b} = {a, b} :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      have ha : a ∈ s := (Finset.mem_inter.mp (by rw [heq]; simp)).1
      have hb : b ∈ s := (Finset.mem_inter.mp (by rw [heq]; simp)).1
      exact hind a ha b hb hab hadj
    have hc0 : (s ∩ D0).card ≤ 1 := hpair (by decide) (by decide)
    have hc1 : (s ∩ D1).card ≤ 1 := hpair (by decide) (by decide)
    have hc2 : (s ∩ D2).card ≤ 1 := hpair (by decide) (by decide)
    have hc3 : (s ∩ D3).card ≤ 1 := hpair (by decide) (by decide)
    have hsub : s ⊆ (s ∩ D0) ∪ (s ∩ D1) ∪ (s ∩ D2) ∪ (s ∩ D3) := by
      intro x hx
      rcases fin8_exhaust x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [D0, hx]
      · simp [D1, hx]
      · simp [D2, hx]
      · simp [D3, hx]
      · simp [D0, hx]
      · simp [D1, hx]
      · simp [D2, hx]
      · simp [D3, hx]
    have hsum : s.card ≤ (s ∩ D0).card + (s ∩ D1).card + (s ∩ D2).card + (s ∩ D3).card := by
      have hle := Finset.card_le_card hsub
      have u1 := Finset.card_union_le ((s ∩ D0) ∪ (s ∩ D1) ∪ (s ∩ D2)) (s ∩ D3)
      have u2 := Finset.card_union_le ((s ∩ D0) ∪ (s ∩ D1)) (s ∩ D2)
      have u3 := Finset.card_union_le (s ∩ D0) (s ∩ D1)
      omega
    obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < (s ∩ D0).card)
    obtain ⟨x1, hx1⟩ := Finset.card_pos.mp (by omega : 0 < (s ∩ D1).card)
    obtain ⟨x2, hx2⟩ := Finset.card_pos.mp (by omega : 0 < (s ∩ D2).card)
    obtain ⟨x3, hx3⟩ := Finset.card_pos.mp (by omega : 0 < (s ∩ D3).card)
    obtain ⟨hx0s, hx0d⟩ := Finset.mem_inter.mp hx0
    obtain ⟨hx1s, hx1d⟩ := Finset.mem_inter.mp hx1
    obtain ⟨hx2s, hx2d⟩ := Finset.mem_inter.mp hx2
    obtain ⟨hx3s, hx3d⟩ := Finset.mem_inter.mp hx3
    simp only [D0, D1, D2, D3, Finset.mem_insert, Finset.mem_singleton] at hx0d hx1d hx2d hx3d
    rcases hx0d with rfl | rfl <;> rcases hx1d with rfl | rfl <;>
      rcases hx2d with rfl | rfl <;> rcases hx3d with rfl | rfl
    · exact hind _ hx0s _ hx1s (by decide) (by decide)
    · exact hind _ hx0s _ hx1s (by decide) (by decide)
    · exact hind _ hx0s _ hx1s (by decide) (by decide)
    · exact hind _ hx0s _ hx1s (by decide) (by decide)
    · exact hind _ hx2s _ hx3s (by decide) (by decide)
    · exact hind _ hx0s _ hx3s (by decide) (by decide)
    · exact hind _ hx1s _ hx2s (by decide) (by decide)
    · exact hind _ hx0s _ hx3s (by decide) (by decide)
    · exact hind _ hx1s _ hx2s (by decide) (by decide)
    · exact hind _ hx1s _ hx2s (by decide) (by decide)
    · exact hind _ hx0s _ hx3s (by decide) (by decide)
    · exact hind _ hx2s _ hx3s (by decide) (by decide)
    · exact hind _ hx0s _ hx1s (by decide) (by decide)
    · exact hind _ hx0s _ hx1s (by decide) (by decide)
    · exact hind _ hx0s _ hx1s (by decide) (by decide)
    · exact hind _ hx0s _ hx1s (by decide) (by decide)

/-- Witness 4 (`N = 13, k = 5`): 13-vertex circulant Ramsey graph `Circ(13, {1, 5})` (`R(3, 5) = 14`). -/
def circ13Adj (u v : Fin 13) : Prop :=
  (u.val + 1) % 13 = v.val ∨ (v.val + 1) % 13 = u.val ∨
  (u.val + 5) % 13 = v.val ∨ (v.val + 5) % 13 = u.val

instance : DecidableRel circ13Adj := fun u v => by
  unfold circ13Adj
  infer_instance

def Circ13RamseyGraph : SimpleGraph (Fin 13) where
  Adj := circ13Adj
  symm := ⟨fun _ _ h => by
    unfold circ13Adj at h ⊢
    rcases h with h1 | h2 | h3 | h4
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · exact Or.inr (Or.inr (Or.inr h3))
    · exact Or.inr (Or.inr (Or.inl h4))⟩
  loopless := ⟨fun u h => by
    have := u.isLt
    unfold circ13Adj at h
    omega⟩

lemma circ13_cliqueFree_three : Circ13RamseyGraph.CliqueFree 3 := by
  intro t ht
  obtain ⟨u, hu, v, hv, w, hw, huv, hvw, huw⟩ := exists_three_of_card_eq_three ht.2
  have hab : circ13Adj u v := ht.1 hu hv huv
  have hbc : circ13Adj v w := ht.1 hv hw hvw
  have hac : circ13Adj u w := ht.1 hu hw huw
  have := u.isLt; have := v.isLt; have := w.isLt
  unfold circ13Adj at hab hbc hac
  omega

lemma fin13_exhaust (x : Fin 13) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨
    x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 := by
  revert x
  decide

lemma circ13_no_five_indep : ∀ s : Finset (Fin 13), ¬ Circ13RamseyGraph.IsNIndepSet 5 s := by
  intro s hs
  have hsc : s.card = 5 := hs.2
  have hpos : 0 < s.card := by omega
  obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hpos
  let sh : Fin 13 ↪ Fin 13 :=
    ⟨fun x => ⟨(x.val + 13 - u₀.val) % 13, Nat.mod_lt _ (by omega)⟩, by
      intro x y hxy
      have hv : (x.val + 13 - u₀.val) % 13 = (y.val + 13 - u₀.val) % 13 := congrArg Fin.val hxy
      have := x.isLt; have := y.isLt; have := u₀.isLt
      ext
      omega⟩
  let s' : Finset (Fin 13) := s.map sh
  have hs'_card : s'.card = 5 := by rw [Finset.card_map, hsc]
  have h0_mem : (0 : Fin 13) ∈ s' := by
    refine Finset.mem_map.mpr ⟨u₀, hu₀, ?_⟩
    have := u₀.isLt
    ext
    change (u₀.val + 13 - u₀.val) % 13 = 0
    omega
  have hs'_indep : ∀ a ∈ s', ∀ b ∈ s', a ≠ b → ¬ circ13Adj a b := by
    intro a ha b hb hab hadj
    rcases Finset.mem_map.mp ha with ⟨x, hx, rfl⟩
    rcases Finset.mem_map.mp hb with ⟨y, hy, rfl⟩
    have hxy : x ≠ y := fun h => hab (congrArg sh h)
    have hadj_xy : Circ13RamseyGraph.Adj x y := by
      change circ13Adj x y
      have := x.isLt; have := y.isLt; have := u₀.isLt
      unfold circ13Adj at hadj ⊢
      change ((x.val + 13 - u₀.val) % 13 + 1) % 13 = (y.val + 13 - u₀.val) % 13 ∨
             ((y.val + 13 - u₀.val) % 13 + 1) % 13 = (x.val + 13 - u₀.val) % 13 ∨
             ((x.val + 13 - u₀.val) % 13 + 5) % 13 = (y.val + 13 - u₀.val) % 13 ∨
             ((y.val + 13 - u₀.val) % 13 + 5) % 13 = (x.val + 13 - u₀.val) % 13 at hadj
      omega
    exact hs.1 hx hy hxy hadj_xy
  have hnot1 : (1 : Fin 13) ∉ s' := fun hm =>
    hs'_indep 0 h0_mem 1 hm (by decide) (by decide)
  have hnot5 : (5 : Fin 13) ∉ s' := fun hm =>
    hs'_indep 0 h0_mem 5 hm (by decide) (by decide)
  have hnot8 : (8 : Fin 13) ∉ s' := fun hm =>
    hs'_indep 0 h0_mem 8 hm (by decide) (by decide)
  have hnot12 : (12 : Fin 13) ∉ s' := fun hm =>
    hs'_indep 0 h0_mem 12 hm (by decide) (by decide)
  let E1 : Finset (Fin 13) := {2, 7}
  let E2 : Finset (Fin 13) := {3, 4}
  let E3 : Finset (Fin 13) := {6, 11}
  let E4 : Finset (Fin 13) := {9, 10}
  have hpair_cap : ∀ {a b : Fin 13}, a ≠ b → circ13Adj a b → (s' ∩ {a, b}).card ≤ 1 := by
    intro a b hab hadj
    by_contra hgt
    have hle2 : (s' ∩ {a, b}).card ≤ ({a, b} : Finset (Fin 13)).card :=
      Finset.card_le_card Finset.inter_subset_right
    have hp : ({a, b} : Finset (Fin 13)).card = 2 := Finset.card_pair hab
    have heq : s' ∩ {a, b} = {a, b} :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    have ha : a ∈ s' := (Finset.mem_inter.mp (by rw [heq]; simp)).1
    have hb : b ∈ s' := (Finset.mem_inter.mp (by rw [heq]; simp)).1
    exact hs'_indep a ha b hb hab hadj
  have hc1 : (s' ∩ E1).card ≤ 1 := hpair_cap (by decide) (by decide)
  have hc2 : (s' ∩ E2).card ≤ 1 := hpair_cap (by decide) (by decide)
  have hc3 : (s' ∩ E3).card ≤ 1 := hpair_cap (by decide) (by decide)
  have hc4 : (s' ∩ E4).card ≤ 1 := hpair_cap (by decide) (by decide)
  have hsub_all : s' ⊆ ({0} : Finset (Fin 13)) ∪ ((s' ∩ E1) ∪ (s' ∩ E2) ∪ (s' ∩ E3) ∪ (s' ∩ E4)) := by
    intro x hx
    rcases fin13_exhaust x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · exact (hnot1 hx).elim
    · simp [E1, hx]
    · simp [E2, hx]
    · simp [E2, hx]
    · exact (hnot5 hx).elim
    · simp [E3, hx]
    · simp [E1, hx]
    · exact (hnot8 hx).elim
    · simp [E4, hx]
    · simp [E4, hx]
    · simp [E3, hx]
    · exact (hnot12 hx).elim
  have hsum_bound : s'.card ≤ 1 + (s' ∩ E1).card + (s' ∩ E2).card + (s' ∩ E3).card + (s' ∩ E4).card := by
    have hle := Finset.card_le_card hsub_all
    have u0 := Finset.card_union_le ({0} : Finset (Fin 13)) ((s' ∩ E1) ∪ (s' ∩ E2) ∪ (s' ∩ E3) ∪ (s' ∩ E4))
    have u1 := Finset.card_union_le ((s' ∩ E1) ∪ (s' ∩ E2) ∪ (s' ∩ E3)) (s' ∩ E4)
    have u2 := Finset.card_union_le ((s' ∩ E1) ∪ (s' ∩ E2)) (s' ∩ E3)
    have u3 := Finset.card_union_le (s' ∩ E1) (s' ∩ E2)
    have c0 : ({0} : Finset (Fin 13)).card = 1 := rfl
    omega
  obtain ⟨x1, hx1⟩ := Finset.card_pos.mp (by omega : 0 < (s' ∩ E1).card)
  obtain ⟨x2, hx2⟩ := Finset.card_pos.mp (by omega : 0 < (s' ∩ E2).card)
  obtain ⟨x3, hx3⟩ := Finset.card_pos.mp (by omega : 0 < (s' ∩ E3).card)
  obtain ⟨x4, hx4⟩ := Finset.card_pos.mp (by omega : 0 < (s' ∩ E4).card)
  obtain ⟨hx1s, hx1e⟩ := Finset.mem_inter.mp hx1
  obtain ⟨hx2s, hx2e⟩ := Finset.mem_inter.mp hx2
  obtain ⟨hx3s, hx3e⟩ := Finset.mem_inter.mp hx3
  obtain ⟨hx4s, hx4e⟩ := Finset.mem_inter.mp hx4
  simp only [E1, E2, E3, E4, Finset.mem_insert, Finset.mem_singleton] at hx1e hx2e hx3e hx4e
  rcases hx1e with rfl | rfl <;> rcases hx2e with rfl | rfl <;>
    rcases hx3e with rfl | rfl <;> rcases hx4e with rfl | rfl
  · exact hs'_indep _ hx1s _ hx2s (by decide) (by decide)
  · exact hs'_indep _ hx1s _ hx2s (by decide) (by decide)
  · exact hs'_indep _ hx1s _ hx2s (by decide) (by decide)
  · exact hs'_indep _ hx1s _ hx2s (by decide) (by decide)
  · exact hs'_indep _ hx2s _ hx4s (by decide) (by decide)
  · exact hs'_indep _ hx1s _ hx4s (by decide) (by decide)
  · exact hs'_indep _ hx2s _ hx4s (by decide) (by decide)
  · exact hs'_indep _ hx1s _ hx4s (by decide) (by decide)
  · exact hs'_indep _ hx1s _ hx3s (by decide) (by decide)
  · exact hs'_indep _ hx1s _ hx3s (by decide) (by decide)
  · exact hs'_indep _ hx2s _ hx3s (by decide) (by decide)
  · exact hs'_indep _ hx2s _ hx3s (by decide) (by decide)
  · exact hs'_indep _ hx1s _ hx3s (by decide) (by decide)
  · exact hs'_indep _ hx1s _ hx3s (by decide) (by decide)
  · exact hs'_indep _ hx2s _ hx4s (by decide) (by decide)
  · exact hs'_indep _ hx3s _ hx4s (by decide) (by decide)

lemma H_le_four_of_le_thirteen {n : ℕ} (hn : n ≤ 13) : H' n ≤ 4 :=
  H_le_of_ramsey_witness (N := 13) (k := 5) (by omega)
    Circ13RamseyGraph circ13_cliqueFree_three circ13_no_five_indep hn

theorem small_regimes_bound (n : ℕ) (hn : n ≤ 8 ∨ (10 ≤ n ∧ n ≤ 13))
    (G : SimpleGraph (Fin n)) : cliqueTransversalNumber' G ≤ n - H' n := by
  rcases hn with h8 | ⟨h10, h13⟩
  · by_cases h0 : n = 0
    · subst h0
      have hT := cliqueTransversalNumber_le_of_transversal 0 G Finset.univ (univ_isCliqueTransversal 0 G)
      simpa using hT
    · by_cases h2 : n ≤ 2
      · have hH : H' n ≤ 1 := H_le_one_of_le_two h2
        have htri : cliqueTransversalNumber' G ≤ n - 1 :=
          erdos_gallai_tuza_triangular n 1 G (by omega)
        omega
      · by_cases h5 : n ≤ 5
        · have hH : H' n ≤ 2 := H_le_two_of_le_five h5
          have htri : cliqueTransversalNumber' G ≤ n - 2 :=
            erdos_gallai_tuza_triangular n 2 G (by omega)
          omega
        · have hH : H' n ≤ 3 := H_le_three_of_le_eight h8
          have htri : cliqueTransversalNumber' G ≤ n - 3 :=
            erdos_gallai_tuza_triangular n 3 G (by omega)
          omega
  · have hH : H' n ≤ 4 := H_le_four_of_le_thirteen h13
    have htri : cliqueTransversalNumber' G ≤ n - 4 :=
      erdos_gallai_tuza_triangular n 4 G (by omega)
    omega

end Erdos151Theory
