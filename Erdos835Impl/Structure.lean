/-
Copyright 2026 Tyler Wildberger and Anugya Sood.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos835Impl.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Universal Complement-Invariance & Large-Set Steiner Partition (`Erdos835Impl/Structure.lean`)

Proves the universal structural theorem for Erdős Problem #835:
For every $k \ge 2$ and every proper $(k+1)$-coloring $C : J(2k, k).\mathrm{Coloring}\ (\mathrm{Fin}\ (k+1))$:
1. Every color class $C^{-1}(r)$ is a Steiner system $S(k-1, k, 2k)$: every $(k-1)$-subset lies in a
   unique block of color $r$.
2. For every $j < k$ and every $j$-subset $J \subseteq \mathrm{Fin}(2k)$,
   $(k - j) \cdot \#\{B \mid J \subseteq B \land C(B) = r\} = \binom{2k - j}{k - 1 - j}$ and
   $(k + 1) \cdot \#\{B \mid J \subseteq B \land C(B) = r\} = \binom{2k - j}{k}$.
3. Integer inclusion-exclusion yields $(k + 1) \cdot x_0 = k (-1)^k + 1$, forcing:
   - $k$ is even (`even_of_coloring`),
   - $x_0 = 1$, hence **universal complement invariance** $C(B^c) = C(B)$ for EVERY $k$-subset $B$,
   - $x_1 = 0$, i.e. no two blocks of the same color intersect in $1$ element (`card_inter_ne_one_of_color_eq`).
-/

@[expose] public section

namespace Erdos835Impl

open Finset SimpleGraph SimpleGraphImpl
open scoped Nat BigOperators

/-- Extending a $(k-1)$-subset $T$ by an element $x \notin T$ yields a vertex of $J(2k, k)$. -/
def insertVert {k : ℕ} (hk : 1 ≤ k) (T : Finset (Fin (2 * k))) (hT : #T = k - 1)
    (x : Fin (2 * k)) (hx : x ∉ T) : JVert k :=
  ⟨insert x T, by rw [card_insert_of_notMem hx, hT]; omega⟩

lemma insertVert_adj {k : ℕ} (hk : 1 ≤ k) {T : Finset (Fin (2 * k))} (hT : #T = k - 1)
    {x y : Fin (2 * k)} (hx : x ∉ T) (hy : y ∉ T) (hxy : x ≠ y) :
    J(2 * k, k).Adj (insertVert hk T hT x hx) (insertVert hk T hT y hy) := by
  rw [johnson_adj]
  have hinter : insert x T ∩ insert y T = T := by
    ext z
    simp only [mem_inter, mem_insert]
    constructor
    · rintro ⟨h1, h2⟩
      rcases h1 with rfl | hz
      · rcases h2 with hxy' | hz
        · exact (hxy hxy').elim
        · exact hz
      · exact hz
    · intro hz
      exact ⟨Or.inr hz, Or.inr hz⟩
  change #(insert x T ∩ insert y T) + 1 = k
  rw [hinter, hT]
  omega

/-- Up-clique Steiner property: for any proper $(k+1)$-coloring $C$ of $J(2k, k)$ ($k \ge 1$),
every $(k-1)$-subset $T$ is contained in a unique block of each color $r$. -/
theorem existsUnique_superset_of_color {k : ℕ} (hk : 1 ≤ k)
    (C : J(2 * k, k).Coloring (Fin (k + 1)))
    (r : Fin (k + 1)) (T : Finset (Fin (2 * k))) (hT : #T = k - 1) :
    ∃! B : JVert k, T ⊆ B.val ∧ C B = r := by
  let S : Finset (Fin (2 * k)) := Tᶜ
  have hScard : #S = k + 1 := by
    dsimp [S]
    rw [card_compl, Fintype.card_fin, hT]
    omega
  let f : {x // x ∈ S} → Fin (k + 1) := fun x ↦
    C (insertVert hk T hT x.1 (mem_compl.1 x.2))
  have hinj : Function.Injective f := by
    intro x y hxy
    by_contra hne
    have hval : x.1 ≠ y.1 := fun h ↦ hne (Subtype.ext h)
    exact C.valid (insertVert_adj hk hT (mem_compl.1 x.2) (mem_compl.1 y.2) hval) hxy
  have hcard_eq : Fintype.card {x // x ∈ S} = Fintype.card (Fin (k + 1)) := by
    rw [Fintype.card_coe, hScard, Fintype.card_fin]
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, hcard_eq⟩
  obtain ⟨x, hx⟩ := hbij.2 r
  refine ⟨insertVert hk T hT x.1 (mem_compl.1 x.2), ⟨subset_insert _ _, hx⟩, ?_⟩
  rintro B ⟨hTB, hCB⟩
  have hdiff : #(B.val \ T) = 1 := by
    rw [card_sdiff, inter_eq_left.2 hTB, B.2, hT]
    omega
  obtain ⟨y, hy⟩ := card_eq_one.1 hdiff
  have hy_mem : y ∈ B.val \ T := by rw [hy]; simp
  have hyB : y ∈ B.val := (mem_sdiff.1 hy_mem).1
  have hyT : y ∉ T := (mem_sdiff.1 hy_mem).2
  have hBeq : B = insertVert hk T hT y hyT := by
    ext z
    change z ∈ B.val ↔ z ∈ insert y T
    rw [mem_insert]
    constructor
    · intro hz
      by_cases hzT : z ∈ T
      · exact Or.inr hzT
      · left
        have : z ∈ B.val \ T := mem_sdiff.2 ⟨hz, hzT⟩
        rw [hy, mem_singleton] at this
        exact this
    · rintro (rfl | hzT)
      · exact hyB
      · exact hTB hzT
  have hyS : y ∈ S := mem_compl.2 hyT
  have hfy : f ⟨y, hyS⟩ = f x := by
    have h1 : f ⟨y, hyS⟩ = r := by
      dsimp [f]
      rw [← hBeq, hCB]
    exact h1.trans hx.symm
  have hyx : (⟨y, hyS⟩ : {z // z ∈ S}) = x := hinj hfy
  have hyx' : y = x.1 := congrArg Subtype.val hyx
  subst hyx'
  exact hBeq

lemma card_superset_color_eq_one {k : ℕ} (hk : 1 ≤ k)
    (C : J(2 * k, k).Coloring (Fin (k + 1)))
    (r : Fin (k + 1)) (T : Finset (Fin (2 * k))) (hT : #T = k - 1) :
    #({B : JVert k | T ⊆ B.val ∧ C B = r} : Finset _) = 1 := by
  obtain ⟨B, hB, huniq⟩ := existsUnique_superset_of_color hk C r T hT
  rw [card_eq_one]
  refine ⟨B, ?_⟩
  ext B'
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  exact ⟨fun h ↦ huniq B' h, fun h ↦ h ▸ hB⟩

/-- Double-counting $(T, B)$ with $J \subseteq T \subseteq B$ and $|T| = k - 1$ gives
$(k - j) \cdot \lambda_J = \binom{2k - j}{k - 1 - j}$ for all $j < k$. -/
theorem sub_mul_card_superset_color {k : ℕ}
    (C : J(2 * k, k).Coloring (Fin (k + 1)))
    (r : Fin (k + 1)) {j : ℕ} (hj : j < k)
    (J : Finset (Fin (2 * k))) (hJ : #J = j) :
    (k - j) * #({B : JVert k | J ⊆ B.val ∧ C B = r} : Finset _) =
      (2 * k - j).choose (k - 1 - j) := by
  have hk : 1 ≤ k := by omega
  let Tset : Finset (Finset (Fin (2 * k))) :=
    {T ∈ (univ : Finset (Fin (2 * k))).powersetCard (k - 1) | J ⊆ T}
  let Bset : Finset (JVert k) := {B : JVert k | J ⊆ B.val ∧ C B = r}
  have hTset_card : #Tset = (2 * k - j).choose (k - 1 - j) := by
    have hJcompl : #(Jᶜ : Finset (Fin (2 * k))) = 2 * k - j := by
      rw [card_compl, Fintype.card_fin, hJ]
    rw [← hJcompl, ← card_powersetCard]
    symm
    refine card_nbij (fun U ↦ J ∪ U) ?_ ?_ ?_
    · intro U hU
      have hU' : U ∈ (Jᶜ : Finset (Fin (2 * k))).powersetCard (k - 1 - j) := hU
      obtain ⟨hUsub, hUcard⟩ := mem_powersetCard.1 hU'
      have hdisj : Disjoint J U := disjoint_compl_right.mono_right hUsub
      rw [mem_coe, mem_filter, mem_powersetCard]
      refine ⟨⟨subset_univ _, ?_⟩, subset_union_left⟩
      rw [card_union_of_disjoint hdisj, hJ, hUcard]
      omega
    · intro U₁ hU₁ U₂ hU₂ heq
      have hd₁ : Disjoint J U₁ := disjoint_compl_right.mono_right (mem_powersetCard.1 hU₁).1
      have hd₂ : Disjoint J U₂ := disjoint_compl_right.mono_right (mem_powersetCard.1 hU₂).1
      ext x
      have heq' : J ∪ U₁ = J ∪ U₂ := heq
      have hx : x ∈ J ∪ U₁ ↔ x ∈ J ∪ U₂ := by rw [heq']
      by_cases hxJ : x ∈ J
      · have h1 : x ∉ U₁ := Finset.disjoint_left.1 hd₁ hxJ
        have h2 : x ∉ U₂ := Finset.disjoint_left.1 hd₂ hxJ
        simp [h1, h2]
      · simpa [hxJ] using hx
    · intro T hT
      have hT' : T ∈ Tset := hT
      obtain ⟨hTpow, hJT⟩ := mem_filter.1 hT'
      obtain ⟨-, hTcard⟩ := mem_powersetCard.1 hTpow
      refine ⟨T \ J, ?_, union_sdiff_of_subset hJT⟩
      rw [mem_coe, mem_powersetCard]
      refine ⟨fun x hx ↦ mem_compl.2 (mem_sdiff.1 hx).2, ?_⟩
      rw [card_sdiff, inter_eq_left.2 hJT, hTcard, hJ]
  have hsum1 : ∑ T ∈ Tset, #({B ∈ Bset | T ⊆ B.val}) = #Tset := by
    have hperT : ∀ T ∈ Tset, #({B ∈ Bset | T ⊆ B.val}) = 1 := by
      intro T hT
      obtain ⟨hTpow, hJT⟩ := mem_filter.1 hT
      have hTcard : #T = k - 1 := (mem_powersetCard.1 hTpow).2
      have hfeq : Bset.filter (fun B ↦ T ⊆ B.val) =
          ({B : JVert k | T ⊆ B.val ∧ C B = r} : Finset (JVert k)) := by
        ext B
        simp only [Bset, mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨⟨_, hCr⟩, hTB⟩ ↦ ⟨hTB, hCr⟩, fun ⟨hTB, hCr⟩ ↦ ⟨⟨hJT.trans hTB, hCr⟩, hTB⟩⟩
      change #(Bset.filter (fun B ↦ T ⊆ B.val)) = 1
      rw [hfeq, card_superset_color_eq_one hk C r T hTcard]
    rw [sum_congr rfl hperT, sum_const, smul_eq_mul, mul_one]
  have hsum2 : ∑ B ∈ Bset, #({T ∈ Tset | T ⊆ B.val}) = (k - j) * #Bset := by
    have hperB : ∀ B ∈ Bset, #({T ∈ Tset | T ⊆ B.val}) = k - j := by
      intro B hB
      have hJB : J ⊆ B.val := (mem_filter.1 hB).2.1
      have hdiff_card : #(B.val \ J) = k - j := by
        rw [card_sdiff, inter_eq_left.2 hJB, B.2, hJ]
      have hchoose : (B.val \ J).powersetCard (k - 1 - j) =
          image (fun T ↦ T \ J) {T ∈ Tset | T ⊆ B.val} := by
        ext U
        simp only [mem_powersetCard, mem_image, mem_filter, Tset]
        constructor
        · rintro ⟨hUsub, hUcard⟩
          have hd : Disjoint J U := disjoint_sdiff_self_right.mono_right hUsub
          refine ⟨J ∪ U, ⟨⟨⟨subset_univ _, ?_⟩, subset_union_left⟩,
            union_subset hJB (hUsub.trans sdiff_subset)⟩, ?_⟩
          · rw [card_union_of_disjoint hd, hJ, hUcard]; omega
          · ext x
            simp only [mem_sdiff, mem_union]
            constructor
            · rintro ⟨hx | hx, hnotJ⟩
              · exact (hnotJ hx).elim
              · exact hx
            · intro hx
              exact ⟨Or.inr hx, Finset.disjoint_right.1 hd hx⟩
        · rintro ⟨T, ⟨⟨⟨_, hTcard⟩, hJT⟩, hTB⟩, rfl⟩
          exact ⟨sdiff_subset_sdiff hTB (Subset.refl _), by
            rw [card_sdiff, inter_eq_left.2 hJT, hTcard, hJ]⟩
      have hinj : Set.InjOn (fun T : Finset (Fin (2 * k)) ↦ T \ J)
          ↑({T ∈ Tset | T ⊆ B.val} : Finset _) := by
        intro T₁ hT₁ T₂ hT₂ heq
        have hJT₁ : J ⊆ T₁ := (mem_filter.1 (mem_filter.1 hT₁).1).2
        have hJT₂ : J ⊆ T₂ := (mem_filter.1 (mem_filter.1 hT₂).1).2
        have heq' : T₁ \ J = T₂ \ J := heq
        rw [← union_sdiff_of_subset hJT₁, ← union_sdiff_of_subset hJT₂, heq']
      have hc := congrArg Finset.card hchoose
      rw [card_powersetCard, hdiff_card, card_image_of_injOn hinj] at hc
      have hbin : (k - j).choose (k - 1 - j) = k - j := by
        have h1 : k - 1 - j + 1 = k - j := by omega
        rw [← h1, Nat.choose_succ_self_right]
      omega
    rw [sum_congr rfl hperB, sum_const, smul_eq_mul, mul_comm]
  have hswap : ∑ T ∈ Tset, #({B ∈ Bset | T ⊆ B.val}) = ∑ B ∈ Bset, #({T ∈ Tset | T ⊆ B.val}) := by
    simp_rw [card_filter]
    exact sum_comm
  linarith

/-- Normalized subset degree identity: $(k + 1) \cdot \lambda_J = \binom{2k - j}{k}$ for all $j < k$. -/
theorem succ_mul_card_superset_color {k : ℕ}
    (C : J(2 * k, k).Coloring (Fin (k + 1)))
    (r : Fin (k + 1)) {j : ℕ} (hj : j < k)
    (J : Finset (Fin (2 * k))) (hJ : #J = j) :
    (k + 1) * #({B : JVert k | J ⊆ B.val ∧ C B = r} : Finset _) =
      (2 * k - j).choose k := by
  have h1 := sub_mul_card_superset_color C r hj J hJ
  have hmul : (k - j) * ((k + 1) * #({B : JVert k | J ⊆ B.val ∧ C B = r} : Finset _)) =
      (k - j) * (2 * k - j).choose k := by
    calc
      (k - j) * ((k + 1) * #({B : JVert k | J ⊆ B.val ∧ C B = r} : Finset _))
        = (k + 1) * ((k - j) * #({B : JVert k | J ⊆ B.val ∧ C B = r} : Finset _)) := by ring
      _ = (k + 1) * (2 * k - j).choose (k - 1 - j) := by rw [h1]
      _ = (k - j) * (2 * k - j).choose k := by
        have hsym1 : (2 * k - j).choose (k - 1 - j) = (2 * k - j).choose (k + 1) := by
          refine Nat.choose_symm_of_eq_add ?_
          omega
        rw [hsym1]
        have hcs := Nat.choose_succ_right_eq (2 * k - j) k
        have hsub : 2 * k - j - k = k - j := by omega
        rw [hsub] at hcs
        linarith
  exact Nat.eq_of_mul_eq_mul_left (by omega) hmul

/-- Finite-difference binomial identity: for all $r \le m$,
$\sum_{j=0}^m (-1)^j \binom{m}{j} \binom{m + d - j}{r} = \delta_{r, m}$. -/
lemma alternating_choose_sum :
    ∀ (d m r : ℕ), r ≤ m →
      (∑ j ∈ range (m + 1),
        (-1 : ℤ) ^ j * (m.choose j : ℤ) * ((m + d - j).choose r : ℤ)) =
      if r = m then 1 else 0
  | 0, m, r, hrm => by
    have hterm : ∀ j ∈ range (m + 1),
        (-1 : ℤ) ^ j * (m.choose j : ℤ) * ((m + 0 - j).choose r : ℤ) =
        (m.choose r : ℤ) * ((-1 : ℤ) ^ j * ((m - r).choose j : ℤ)) := by
      intro j hj
      have hjm : j ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hj)
      have hnat : m.choose j * (m - j).choose r = m.choose r * (m - r).choose j := by
        by_cases hjr : r ≤ m - j
        · have hsym : m.choose j = m.choose (m - j) := (Nat.choose_symm hjm).symm
          rw [hsym, Nat.choose_mul hjr]
          have hsym2 : (m - r).choose (m - j - r) = (m - r).choose j := by
            refine Nat.choose_symm_of_eq_add ?_
            omega
          rw [hsym2]
        · have h1 : (m - j).choose r = 0 := Nat.choose_eq_zero_of_lt (by omega)
          have h2 : (m - r).choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
          simp [h1, h2]
      have hz : (m.choose j : ℤ) * ((m - j).choose r : ℤ) =
          (m.choose r : ℤ) * ((m - r).choose j : ℤ) := by exact_mod_cast hnat
      simp only [add_zero]
      calc
        (-1 : ℤ) ^ j * (m.choose j : ℤ) * ((m - j).choose r : ℤ)
          = (-1 : ℤ) ^ j * ((m.choose j : ℤ) * ((m - j).choose r : ℤ)) := by ring
        _ = (-1 : ℤ) ^ j * ((m.choose r : ℤ) * ((m - r).choose j : ℤ)) := by rw [hz]
        _ = (m.choose r : ℤ) * ((-1 : ℤ) ^ j * ((m - r).choose j : ℤ)) := by ring
    rw [sum_congr rfl hterm, ← mul_sum]
    by_cases heq : r = m
    · subst heq
      simp only [tsub_self, ↓reduceIte, Nat.choose_self, Nat.cast_one, one_mul]
      rw [sum_eq_single 0]
      · simp
      · intro j _ hj0
        have : (0 : ℕ).choose j = 0 := Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj0)
        simp [this]
      · simp
    · simp only [heq, ↓reduceIte]
      have hpos : 0 < m - r := by omega
      have htrunc : ∑ j ∈ range (m + 1), (-1 : ℤ) ^ j * ((m - r).choose j : ℤ) =
          ∑ j ∈ range (m - r + 1), (-1 : ℤ) ^ j * ((m - r).choose j : ℤ) := by
        symm
        refine sum_subset (range_mono (by omega)) fun j _ hj2 ↦ ?_
        have hgt : m - r < j := by simp only [mem_range, not_lt] at hj2; omega
        simp [Nat.choose_eq_zero_of_lt hgt]
      rw [htrunc, Int.alternating_sum_range_choose_of_ne hpos.ne', mul_zero]
  | d + 1, m, r, hrm => by
    rcases r with _ | r
    · simp only [Nat.choose_zero_right, Nat.cast_one, mul_one]
      by_cases hm : m = 0
      · subst hm; simp
      · have hm0 : (0 : ℕ) ≠ m := Ne.symm hm
        simp [hm0, Int.alternating_sum_range_choose_of_ne hm]
    · have hsplit : ∀ j ∈ range (m + 1),
          (-1 : ℤ) ^ j * (m.choose j : ℤ) * ((m + (d + 1) - j).choose (r + 1) : ℤ) =
          (-1 : ℤ) ^ j * (m.choose j : ℤ) * ((m + d - j).choose (r + 1) : ℤ) +
          (-1 : ℤ) ^ j * (m.choose j : ℤ) * ((m + d - j).choose r : ℤ) := by
        intro j hj
        have hjm : j ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hj)
        have hsub : m + (d + 1) - j = (m + d - j) + 1 := by omega
        rw [hsub, Nat.choose_succ_succ, Nat.cast_add]
        ring
      rw [sum_congr rfl hsplit, sum_add_distrib]
      rw [alternating_choose_sum d m (r + 1) hrm, alternating_choose_sum d m r (by omega)]
      have hne : r ≠ m := by omega
      simp [hne]

/-- Helper grouping a sum over `s.powerset` by subset cardinality `i ∈ range (#s + 1)`. -/
lemma sum_powerset_by_card {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    (s : Finset α) (f : Finset α → β) :
    ∑ J ∈ s.powerset, f J = ∑ i ∈ range (#s + 1), ∑ J ∈ s.powersetCard i, f J := by
  rw [← sum_fiberwise_of_maps_to (g := Finset.card) (t := range (#s + 1))
    (fun J hJ ↦ mem_range.2 (Nat.lt_succ_of_le (card_le_card (mem_powerset.1 hJ))))]
  refine sum_congr rfl fun i _ ↦ ?_
  have hfib : ({J ∈ s.powerset | #J = i} : Finset _) = s.powersetCard i := by
    ext J
    simp [mem_powersetCard]
  rw [hfib]

/-- Exact integer inclusion-exclusion equation for disjoint blocks of the same color:
$(k + 1) \cdot \#\{B \mid \mathrm{Disjoint}\ B_0\ B \land C(B) = C(B_0)\} = k(-1)^k + 1$. -/
theorem disjoint_same_color_equation {k : ℕ} (_hk : 1 ≤ k)
    (C : J(2 * k, k).Coloring (Fin (k + 1))) (B₀ : JVert k) :
    ((k + 1 : ℤ) * (#({B : JVert k | Disjoint B₀.val B.val ∧ C B = C B₀} : Finset _) : ℤ)) =
      (k : ℤ) * (-1 : ℤ) ^ k + 1 := by
  let r := C B₀
  let Cr : Finset (JVert k) := {B : JVert k | C B = r}
  have hind : ∀ B ∈ Cr,
      (∑ J ∈ B₀.val.powerset.filter (fun J ↦ J ⊆ B.val), (-1 : ℤ) ^ #J) =
      if Disjoint B₀.val B.val then 1 else 0 := by
    intro B _
    have hpow : B₀.val.powerset.filter (fun J ↦ J ⊆ B.val) = (B₀.val ∩ B.val).powerset := by
      ext J
      simp [subset_inter_iff]
    rw [hpow, sum_powerset_by_card]
    have hinner : ∀ i ∈ range (#(B₀.val ∩ B.val) + 1),
        (∑ x ∈ (B₀.val ∩ B.val).powersetCard i, (-1 : ℤ) ^ #x) =
        (-1 : ℤ) ^ i * ((#(B₀.val ∩ B.val)).choose i : ℤ) := by
      intro i _
      have hc : ∀ x ∈ (B₀.val ∩ B.val).powersetCard i, (-1 : ℤ) ^ #x = (-1 : ℤ) ^ i :=
        fun x hx ↦ by rw [(mem_powersetCard.1 hx).2]
      rw [sum_congr rfl hc, sum_const, card_powersetCard, nsmul_eq_mul, mul_comm]
    rw [sum_congr rfl hinner, Int.alternating_sum_range_choose]
    by_cases hd : Disjoint B₀.val B.val
    · have h0 : #(B₀.val ∩ B.val) = 0 := by
        rw [disjoint_iff_inter_eq_empty.1 hd, card_empty]
      simp [hd, h0]
    · have hne : #(B₀.val ∩ B.val) ≠ 0 := by
        intro h0
        exact hd (disjoint_iff_inter_eq_empty.2 (card_eq_zero.1 h0))
      simp [hd, hne]
  have hcount : ((#({B : JVert k | Disjoint B₀.val B.val ∧ C B = r} : Finset _) : ℕ) : ℤ) =
      ∑ B ∈ Cr, ∑ J ∈ B₀.val.powerset.filter (fun J ↦ J ⊆ B.val), (-1 : ℤ) ^ #J := by
    rw [sum_congr rfl hind, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
    have hfeq : Cr.filter (fun B ↦ Disjoint B₀.val B.val) =
        ({B : JVert k | Disjoint B₀.val B.val ∧ C B = r} : Finset (JVert k)) := by
      ext B
      simp [Cr, and_comm]
    rw [hfeq]
  rw [hcount]
  have hswap : (∑ B ∈ Cr, ∑ J ∈ B₀.val.powerset.filter (fun J ↦ J ⊆ B.val), (-1 : ℤ) ^ #J) =
      ∑ J ∈ B₀.val.powerset, (-1 : ℤ) ^ #J *
        ((#({B : JVert k | J ⊆ B.val ∧ C B = r} : Finset _) : ℕ) : ℤ) := by
    have h1 : (∑ B ∈ Cr, ∑ J ∈ B₀.val.powerset.filter (fun J ↦ J ⊆ B.val), (-1 : ℤ) ^ #J) =
        ∑ B ∈ Cr, ∑ J ∈ B₀.val.powerset, if J ⊆ B.val then (-1 : ℤ) ^ #J else 0 := by
      refine sum_congr rfl fun B _ ↦ ?_
      rw [sum_filter]
    rw [h1, sum_comm]
    refine sum_congr rfl fun J _ ↦ ?_
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm]
    have hfeq : Cr.filter (fun B ↦ J ⊆ B.val) =
        ({B : JVert k | J ⊆ B.val ∧ C B = r} : Finset (JVert k)) := by
      ext B
      simp [Cr, and_comm]
    rw [hfeq]
  rw [hswap, mul_sum, sum_powerset_by_card]
  have hB0 : B₀.val.card = k := B₀.2
  rw [hB0, sum_range_succ]
  have htop : (∑ J ∈ B₀.val.powersetCard k,
      (k + 1 : ℤ) * ((-1 : ℤ) ^ #J *
        ((#({B : JVert k | J ⊆ B.val ∧ C B = r} : Finset _) : ℕ) : ℤ))) =
      (k + 1 : ℤ) * (-1 : ℤ) ^ k := by
    have hpc : B₀.val.powersetCard k = {B₀.val} := by
      simpa [hB0] using (powersetCard_self B₀.val)
    rw [hpc, sum_singleton, hB0]
    have honly : ({B : JVert k | B₀.val ⊆ B.val ∧ C B = r} : Finset _) = {B₀} := by
      ext B
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨hsub, _⟩
        ext x
        have heq := eq_of_subset_of_card_le hsub (by rw [B.2, B₀.2])
        rw [heq]
      · rintro rfl
        exact ⟨Subset.refl _, rfl⟩
    rw [honly, card_singleton]
    simp
  have hbot : ∀ j ∈ range k,
      (∑ J ∈ B₀.val.powersetCard j,
        (k + 1 : ℤ) * ((-1 : ℤ) ^ #J *
          ((#({B : JVert k | J ⊆ B.val ∧ C B = r} : Finset _) : ℕ) : ℤ))) =
      (-1 : ℤ) ^ j * (k.choose j : ℤ) * ((2 * k - j).choose k : ℤ) := by
    intro j hj
    have hjlt : j < k := mem_range.1 hj
    have hperJ : ∀ J ∈ B₀.val.powersetCard j,
        (k + 1 : ℤ) * ((-1 : ℤ) ^ #J *
          ((#({B : JVert k | J ⊆ B.val ∧ C B = r} : Finset _) : ℕ) : ℤ)) =
        (-1 : ℤ) ^ j * ((2 * k - j).choose k : ℤ) := by
      intro J hJ
      have hJcard : #J = j := (mem_powersetCard.1 hJ).2
      have hdeg := succ_mul_card_superset_color C r hjlt J hJcard
      have hdegZ : (k + 1 : ℤ) * ((#({B : JVert k | J ⊆ B.val ∧ C B = r} : Finset _) : ℕ) : ℤ) =
          ((2 * k - j).choose k : ℤ) := by exact_mod_cast hdeg
      rw [hJcard]
      calc
        (k + 1 : ℤ) * ((-1 : ℤ) ^ j *
            ((#({B : JVert k | J ⊆ B.val ∧ C B = r} : Finset _) : ℕ) : ℤ))
          = (-1 : ℤ) ^ j * ((k + 1 : ℤ) *
            ((#({B : JVert k | J ⊆ B.val ∧ C B = r} : Finset _) : ℕ) : ℤ)) := by ring
        _ = (-1 : ℤ) ^ j * ((2 * k - j).choose k : ℤ) := by rw [hdegZ]
    rw [sum_congr rfl hperJ, sum_const, card_powersetCard, hB0, nsmul_eq_mul]
    ring
  rw [htop, sum_congr rfl hbot]
  have halt := alternating_choose_sum k k k (le_refl k)
  simp only [↓reduceIte] at halt
  rw [sum_range_succ] at halt
  have hlast : (-1 : ℤ) ^ k * (k.choose k : ℤ) * ((k + k - k).choose k : ℤ) = (-1 : ℤ) ^ k := by
    simp
  rw [hlast] at halt
  have h2k : k + k = 2 * k := (two_mul k).symm
  simp_rw [h2k] at halt
  linarith

/-- For $k \ge 2$, any proper $(k+1)$-coloring of $J(2k, k)$ forces $k$ to be even. -/
theorem even_of_coloring {k : ℕ} (hk : 2 ≤ k)
    (C : J(2 * k, k).Coloring (Fin (k + 1))) : Even k := by
  by_contra hnot_even
  have hodd : Odd k := Nat.not_even_iff_odd.1 hnot_even
  obtain ⟨s, -, hs⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (2 * k))))
    (n := k) (by simp; omega)
  let B₀ : JVert k := ⟨s, hs⟩
  have heq := disjoint_same_color_equation (by omega) C B₀
  rw [hodd.neg_one_pow] at heq
  have hnonneg : (0 : ℤ) ≤ (k + 1 : ℤ) *
      (#({B : JVert k | Disjoint B₀.val B.val ∧ C B = C B₀} : Finset _) : ℤ) :=
    mul_nonneg (by positivity) (by positivity)
  have hneg : (k : ℤ) * (-1 : ℤ) + 1 < 0 := by omega
  linarith

/-- **Universal Complement Invariance (`c(B^c) = c(B)`)**:
For every $k \ge 2$ and every proper $(k+1)$-coloring $C$ of $J(2k, k)$,
every $k$-subset $B \subseteq \mathrm{Fin}(2k)$ has the exact same color as its complement $B^c$. -/
theorem color_complVert_eq {k : ℕ} (hk : 2 ≤ k)
    (C : J(2 * k, k).Coloring (Fin (k + 1))) (B₀ : JVert k) :
    C (complVert B₀) = C B₀ := by
  have heven : Even k := even_of_coloring hk C
  have heq := disjoint_same_color_equation (by omega) C B₀
  rw [heven.neg_one_pow] at heq
  have hx0 : (#({B : JVert k | Disjoint B₀.val B.val ∧ C B = C B₀} : Finset _) : ℤ) = 1 := by
    have h1 : (k + 1 : ℤ) *
        (#({B : JVert k | Disjoint B₀.val B.val ∧ C B = C B₀} : Finset _) : ℤ) = (k + 1 : ℤ) * 1 := by
      linarith
    exact mul_left_cancel₀ (by positivity : (k + 1 : ℤ) ≠ 0) h1
  have hcard1 : #({B : JVert k | Disjoint B₀.val B.val ∧ C B = C B₀} : Finset _) = 1 := by
    exact_mod_cast hx0
  obtain ⟨B, hB⟩ := card_eq_one.1 hcard1
  have hmem : B ∈ ({B' : JVert k | Disjoint B₀.val B'.val ∧ C B' = C B₀} : Finset _) := by
    rw [hB]; simp
  obtain ⟨hdisj, hcol⟩ := (mem_filter.1 hmem).2
  have hBc : B = complVert B₀ := by
    ext x
    have hsub : B.val ⊆ B₀.valᶜ := fun z hz ↦
      mem_compl.2 (Finset.disjoint_left.1 hdisj.symm hz)
    have hceq : B.val = B₀.valᶜ := eq_of_subset_of_card_le hsub (by
      have hc1 : #(B₀.valᶜ) = k := (complVert B₀).2
      rw [hc1, B.2])
    rw [hceq]
    rfl
  rw [← hBc, hcol]

/-- Immediate corollary of $C(B^c) = C(B)$: no two blocks of the same color can intersect
in a single element ($x_1 = 0$). -/
theorem card_inter_ne_one_of_color_eq {k : ℕ} (hk : 2 ≤ k)
    (C : J(2 * k, k).Coloring (Fin (k + 1))) {B₁ B₂ : JVert k}
    (hcol : C B₁ = C B₂) : #(B₁.val ∩ B₂.val) ≠ 1 := by
  intro h1
  have hadj : J(2 * k, k).Adj (complVert B₁) B₂ := by
    rw [johnson_adj]
    have hsdiff : (complVert B₁).val ∩ B₂.val = B₂.val \ B₁.val := by
      ext x
      simp [complVert, and_comm]
    change #((complVert B₁).val ∩ B₂.val) + 1 = k
    rw [hsdiff, card_sdiff, B₂.2, h1]
    omega
  have hc : C (complVert B₁) = C B₂ := by rw [color_complVert_eq hk C B₁, hcol]
  exact C.valid hadj hc

/-- Combined Universal Structural Theorem for Erdős Problem #835 (`k ≥ 2`). -/
theorem universal_johnson_coloring_structure {k : ℕ} (hk : 2 ≤ k)
    (C : J(2 * k, k).Coloring (Fin (k + 1))) :
    Even k ∧
    (∀ B : JVert k, C (complVert B) = C B) ∧
    (∀ r : Fin (k + 1), ∀ T : Finset (Fin (2 * k)), #T = k - 1 →
      ∃! B : JVert k, T ⊆ B.val ∧ C B = r) ∧
    (∀ B₁ B₂ : JVert k, C B₁ = C B₂ → #(B₁.val ∩ B₂.val) ≠ 1) :=
  ⟨even_of_coloring hk C,
   color_complVert_eq hk C,
   existsUnique_superset_of_color (by omega) C,
   fun _ _ h ↦ card_inter_ne_one_of_color_eq hk C h⟩

end Erdos835Impl
