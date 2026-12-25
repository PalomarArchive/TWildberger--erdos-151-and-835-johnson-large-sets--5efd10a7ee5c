/-
Copyright 2026 The Formal Conjectures Authors, Tyler Wildberger, and Anugya Sood.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Johnson Graph & Erdős Problem 835 Definitions (`Erdos835Impl/Defs.lean`)

Exact stock-Mathlib `v4.36.0` definitions matching `FormalConjecturesForMathlib`
(`SimpleGraph.johnson`, `Nat.Composite`) and `FormalConjectures/ErdosProblems/835.lean`.
-/

@[expose] public section

open Finset

/-- Stock-Mathlib match of `FormalConjecturesForMathlib.Data.Nat.Prime.Composite`:
a natural number `n` is composite iff `1 < n ∧ ¬n.Prime`. -/
abbrev CompositeImpl (n : ℕ) : Prop := 1 < n ∧ ¬n.Prime

namespace SimpleGraphImpl

variable {n k : ℕ}

/--
The Johnson graph $J(n, k)$ has as vertices the $k$-subsets of an $n$-set.
Two vertices are adjacent if their intersection has size $k - 1$.
-/
@[simps -isSimp]
def johnson (n k : ℕ) : SimpleGraph {s : Finset (Fin n) // #s = k} where
  Adj s t := #(s.val ∩ t.val) + 1 = k
  symm.symm s t h := by simpa [inter_comm]
  loopless.irrefl := by simp +contextual

scoped notation "J(" n ", " k ")" => johnson n k

lemma johnson_adj_iff_ge {s t : {s : Finset (Fin n) // #s = k}} :
    J(n, k).Adj s t ↔ s ≠ t ∧ k ≤ #(s.val ∩ t.val) + 1 := by
  obtain ⟨s, hs⟩ := s
  obtain ⟨t, ht⟩ := t
  simp only [johnson_adj, le_antisymm_iff (α := ℕ), ne_eq, Subtype.mk.injEq, and_congr_left_iff]
  rintro h
  constructor
  · rintro hst rfl
    simp at hst
    omega
  · rintro hst
    have hlt : #(s ∩ t) < #s := by
      refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, ?_⟩)
      intro heq
      apply hst
      exact eq_of_subset_of_card_le (heq ▸ inter_subset_right) (by omega)
    omega

end SimpleGraphImpl

namespace Erdos835Impl

open Finset SimpleGraph SimpleGraphImpl
open scoped Nat

/-- Vertex type of the middle Johnson graph $J(2k, k)$. -/
abbrev JVert (k : ℕ) : Type := {s : Finset (Fin (2 * k)) // #s = k}

/-- Complementation involution $B \mapsto B^c$ on the vertices of $J(2k, k)$. -/
def complVert {k : ℕ} (B : JVert k) : JVert k :=
  ⟨B.valᶜ, by
    rw [card_compl, Fintype.card_fin, B.2]
    omega⟩

@[simp]
lemma complVert_val {k : ℕ} (B : JVert k) : (complVert B).val = B.valᶜ := rfl

@[simp]
lemma complVert_complVert {k : ℕ} (B : JVert k) : complVert (complVert B) = B := by
  ext x
  simp [complVert]

/--
The property that for a given $k$, the $k$-subsets of a $2k$-set can be colored with $k+1$ colors
such that any $(k+1)$-subset contains all colors.
-/
def Property (k : ℕ) : Prop :=
  let K := {s : Finset (Fin (2 * k)) // s.card = k}
  ∃ c : K → Fin (k + 1),
    ∀ A : Finset (Fin (2 * k)), A.card = k + 1 →
      (image c {s : K | s.val ⊂ A}) = (univ : Finset (Fin (k + 1)))

/-- If $|A| = k + 1$, then the vertices of $J(2k, k)$ contained in `A` are strict subsets of `A`,
there are $k + 1$ of them, and any two of them are adjacent. -/
lemma johnson_ssubset_of_card_eq {k : ℕ} {A : Finset (Fin (2 * k))} (hA : #A = k + 1) :
    (∀ s : JVert k, s.val ⊆ A → s.val ⊂ A) ∧
    #({s : JVert k | s.val ⊂ A} : Finset _) = k + 1 ∧
    ∀ s t : JVert k, s.val ⊆ A → t.val ⊆ A → s ≠ t →
      J(2 * k, k).Adj s t := by
  have hss (s : JVert k) (h : s.val ⊆ A) : s.val ⊂ A :=
    h.ssubset_of_ne (by rintro rfl; have := s.2; omega)
  refine ⟨hss, ?_, fun s t hs ht hst ↦ johnson_adj_iff_ge.2 ⟨hst, ?_⟩⟩
  · rw [← Nat.choose_succ_self_right, ← hA, ← card_powersetCard]
    refine card_nbij (·.val) (fun s h ↦ mem_powersetCard.2 ⟨(mem_filter.1 h).2.subset, s.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) fun s hs ↦ ?_
    obtain ⟨hsA, hs⟩ := mem_powersetCard.1 hs
    exact ⟨⟨s, hs⟩, by simpa using hss ⟨s, hs⟩ hsA, rfl⟩
  · have hsub : s.val ∪ t.val ⊆ A := union_subset hs ht
    have hcu := card_le_card hsub
    have hci := card_union_add_card_inter s.val t.val
    have hs2 := s.2
    have ht2 := t.2
    omega

/-- Lower bound $\chi(J(2k, k)) \ge k + 1$ for all $k > 0$ via a $(k+1)$-clique. -/
lemma le_chromaticNumber_johnson_2k_k {k : ℕ} (hk : 0 < k) :
    (k + 1 : ℕ∞) ≤ J(2 * k, k).chromaticNumber := by
  obtain ⟨A, -, hA⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (2 * k))))
    (n := k + 1) (by simp; omega)
  obtain ⟨-, h1, h2⟩ := johnson_ssubset_of_card_eq hA
  have hle : ((k + 1 : ℕ) : ℕ∞) ≤ J(2 * k, k).chromaticNumber :=
    le_chromaticNumber_of_pairwise_adj
      (ι := ({s | s.val ⊂ A} : Finset (JVert k)))
      (by rw [Nat.card_eq_fintype_card, Fintype.card_coe, h1]) Subtype.val fun s t hst ↦
        h2 _ _ (mem_filter.1 s.2).2.subset (mem_filter.1 t.2).2.subset
          (Subtype.coe_injective.ne hst)
  simpa [Nat.cast_add, Nat.cast_one] using hle

/-- Equivalence between `J(2k, k).chromaticNumber = k + 1` and `Property k` (`k > 0`). -/
theorem property_iff_chromaticNumber (k : ℕ) (hk : 0 < k) :
    (J(2 * k, k).chromaticNumber = k + 1) ↔ Property k := by
  refine ⟨fun h ↦ ?_, fun ⟨c, hc⟩ ↦ le_antisymm ?_ (le_chromaticNumber_johnson_2k_k hk)⟩
  · have hcol : J(2 * k, k).Colorable (k + 1) :=
      (chromaticNumber_le_iff_colorable (n := k + 1)).1 (by
        rw [h, Nat.cast_add, Nat.cast_one])
    obtain ⟨C⟩ := hcol
    refine ⟨C, fun A hA ↦ eq_univ_of_card _ ?_⟩
    obtain ⟨-, h1, h2⟩ := johnson_ssubset_of_card_eq hA
    rw [card_image_of_injOn, h1, Fintype.card_fin]
    exact fun s hs t ht hst ↦ by_contra fun hne ↦
      C.valid (h2 s t (mem_filter.1 hs).2.subset (mem_filter.1 ht).2.subset hne) hst
  · have hcol : J(2 * k, k).Colorable (k + 1) := by
      refine ⟨⟨c, fun {s t} hadj heq ↦ ?_⟩⟩
      have hA : #(s.val ∪ t.val) = k + 1 := by
        rw [johnson_adj] at hadj
        have hci := card_union_add_card_inter s.val t.val
        have hs2 := s.2
        have ht2 := t.2
        omega
      obtain ⟨hss, h1, -⟩ := johnson_ssubset_of_card_eq hA
      have hinj := card_image_iff.1 (by rw [hc _ hA, h1, card_univ, Fintype.card_fin])
      exact hadj.ne (hinj (by simpa using hss s subset_union_left)
        (by simpa using hss t subset_union_right) heq)
    have hle := (chromaticNumber_le_iff_colorable (n := k + 1)).2 hcol
    simpa [Nat.cast_add, Nat.cast_one] using hle

/-- If $J(2k, k)$ is not $(k+1)$-colorable (for $k > 0$), then $k + 1 < \chi(J(2k, k))$. -/
lemma lt_chromaticNumber_of_not_colorable {k : ℕ} (hk : 0 < k)
    (hnc : ¬ J(2 * k, k).Colorable (k + 1)) :
    (k + 1 : ℕ∞) < J(2 * k, k).chromaticNumber := by
  refine lt_of_le_of_ne (le_chromaticNumber_johnson_2k_k hk) ?_
  intro heq
  apply hnc
  exact (chromaticNumber_le_iff_colorable (n := k + 1)).1 (by
    rw [← heq, Nat.cast_add, Nat.cast_one])

end Erdos835Impl
