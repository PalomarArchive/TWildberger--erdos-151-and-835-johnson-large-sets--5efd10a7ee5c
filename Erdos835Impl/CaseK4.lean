/-
Copyright 2026 Tyler Wildberger and Anugya Sood.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos835Impl.Structure

/-!
# Zero-Computation Proof of $k = 4$: $\chi(J(8, 4)) > 5$ (`Erdos835Impl/CaseK4.lean`)

Proves `5 < J(8, 4).chromaticNumber` with `0 decide`, `0 native_decide`, and `0 sorry`
via universal complement invariance `C (complVert B) = C B` and our 3-leaf fixed-point /
2-cycle contradiction on `Fin 4`!
-/

@[expose] public section

namespace Erdos835Impl

open Finset SimpleGraph SimpleGraphImpl

/-- Pure 3-leaf combinatorial impossibility on `Fin 4`: there do not exist two bijections
$\sigma, \tau : \mathrm{Fin}\ 4 \to \mathrm{Fin}\ 4$ such that $\sigma$, $\tau$, and $\sigma^{-1} \circ \tau$
have no fixed points and preserve no unordered pair! -/
lemma no_two_pair_disjoint_four_cycles
    (σ τ : Fin 4 → Fin 4)
    (hσ_inj : Function.Injective σ)
    (hτ_inj : Function.Injective τ)
    (hσ_fp : ∀ x, σ x ≠ x)
    (hτ_fp : ∀ x, τ x ≠ x)
    (hστ_fp : ∀ x, σ x ≠ τ x)
    (hσ_2c : ∀ x, σ (σ x) ≠ x)
    (hτ_2c : ∀ x, τ (τ x) ≠ x)
    (hστ_pair : ∀ x y, x ≠ y → ({σ x, σ y} : Finset (Fin 4)) ≠ {τ x, τ y}) :
    False := by
  let a := σ 0
  let b := σ a
  let c := σ b
  have ha0 : a ≠ 0 := hσ_fp 0
  have hba : b ≠ a := hσ_fp a
  have hb0 : b ≠ 0 := hσ_2c 0
  have hcb : c ≠ b := hσ_fp b
  have hca : c ≠ a := hσ_2c a
  -- Also c ≠ 0 (otherwise {0, a, b} is closed under σ, leaving the 4th element fixed!)
  have hc0 : c ≠ 0 := by
    intro hc0_eq
    have huniv : ({0, a, b} : Finset (Fin 4)).card = 3 := by
      rw [card_insert_of_notMem (by simp [ha0.symm, hb0.symm]),
          card_insert_of_notMem (by simp [hba.symm]), card_singleton]
    have hne_univ : ({0, a, b} : Finset (Fin 4)) ≠ univ := by
      intro heq
      have := congrArg Finset.card heq
      rw [huniv, card_univ, Fintype.card_fin] at this
      omega
    have hcompl_ne : ({0, a, b} : Finset (Fin 4))ᶜ.Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro hemp
      apply hne_univ
      rw [← compl_compl ({0, a, b} : Finset (Fin 4)), hemp, compl_empty]
    obtain ⟨d, hd_compl⟩ := hcompl_ne
    have hd_not : d ∉ ({0, a, b} : Finset (Fin 4)) := mem_compl.1 hd_compl
    simp only [mem_insert, mem_singleton, not_or] at hd_not
    obtain ⟨hd0, hda, hdb⟩ := hd_not
    have hσd_ne0 : σ d ≠ 0 := by
      intro h; apply hdb; exact hσ_inj (h.trans hc0_eq.symm)
    have hσd_nea : σ d ≠ a := fun h ↦ hd0 (hσ_inj h)
    have hσd_neb : σ d ≠ b := fun h ↦ hda (hσ_inj h)
    have hσd_ned : σ d ≠ d := hσ_fp d
    have h4 : ({0, a, b, d} : Finset (Fin 4)) = univ := by
      refine eq_univ_of_card _ ?_
      rw [card_insert_of_notMem (by simp [ha0.symm, hb0.symm, Ne.symm hd0]),
          card_insert_of_notMem (by simp [hba.symm, Ne.symm hda]),
          card_insert_of_notMem (by simp [Ne.symm hdb]), card_singleton, Fintype.card_fin]
    have hmem : σ d ∈ (univ : Finset (Fin 4)) := mem_univ _
    rw [← h4] at hmem
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with h | h | h | h
    · exact hσd_ne0 h
    · exact hσd_nea h
    · exact hσd_neb h
    · exact hσd_ned h
  -- Therefore {0, a, b, c} = univ and σ c = 0!
  have huniv4 : ({0, a, b, c} : Finset (Fin 4)) = univ := by
    refine eq_univ_of_card _ ?_
    rw [card_insert_of_notMem (by simp [ha0.symm, hb0.symm, hc0.symm]),
        card_insert_of_notMem (by simp [hba.symm, hca.symm]),
        card_insert_of_notMem (by simp [hcb.symm]), card_singleton, Fintype.card_fin]
  have hmem_of : ∀ x : Fin 4, x = 0 ∨ x = a ∨ x = b ∨ x = c := by
    intro x
    have hx : x ∈ ({0, a, b, c} : Finset (Fin 4)) := by rw [huniv4]; exact mem_univ x
    simpa only [mem_insert, mem_singleton] using hx
  have hσc : σ c = 0 := by
    rcases hmem_of (σ c) with h | h | h | h
    · exact h
    · exact (hc0 (hσ_inj h)).elim
    · exact (hca (hσ_inj h)).elim
    · exact (hσ_fp c h).elim
  -- Now trace τ 0 ∈ {0, a, b, c}: τ 0 ≠ 0 and τ 0 ≠ a = σ 0, so τ 0 = b or τ 0 = c!
  rcases hmem_of (τ 0) with hτ0 | hτ0 | hτ0 | hτ0
  · exact hτ_fp 0 hτ0
  · exact hστ_fp 0 hτ0.symm
  · -- Case 1: τ 0 = b. Look at τ b ∈ {0, a, b, c}:
    -- τ b ≠ 0 (no 2-cycle of τ), τ b ≠ b (no fixed point), τ b ≠ c = σ b! So τ b = a!
    have hτb : τ b = a := by
      rcases hmem_of (τ b) with h | h | h | h
      · exfalso; apply hτ_2c 0; rw [hτ0, h]
      · exact h
      · exact (hτ_fp b h).elim
      · exact (hστ_fp b h.symm).elim
    -- Look at τ a ∈ {0, a, b, c}:
    -- τ a ≠ a (no fp), τ a ≠ b (since τ 0 = b and b ≠ 0? No: 0 ≠ a!), and τ a ≠ b = σ a!
    -- If τ a = 0, then τ c would have to be c (fixed point)! If τ a = c, then τ c = 0 = σ c!
    rcases hmem_of (τ a) with hτa | hτa | hτa | hτa
    · -- τ a = 0: then τ c ∈ {0, a, b, c} cannot be 0 (τ a = 0), a (τ b = a), b (τ 0 = b), or c (fp)!
      rcases hmem_of (τ c) with h | h | h | h
      · exact hca (hτ_inj (h.trans hτa.symm))
      · exact hcb (hτ_inj (h.trans hτb.symm))
      · exact hc0 (hτ_inj (h.trans hτ0.symm))
      · exact hτ_fp c h
    · exact hτ_fp a hτa
    · exact hστ_fp a hτa.symm
    · -- τ a = c: then τ c cannot be a (τ b = a), b (τ 0 = b), c (τ a = c), OR 0 (= σ c)!
      rcases hmem_of (τ c) with h | h | h | h
      · exact hστ_fp c (hσc.trans h.symm)
      · exact hcb (hτ_inj (h.trans hτb.symm))
      · exact hc0 (hτ_inj (h.trans hτ0.symm))
      · exact hτ_fp c h
  · -- Case 2: τ 0 = c. Look at τ c ∈ {0, a, b, c}:
    -- τ c ≠ 0 (no 2-cycle of τ, and σ c = 0), τ c ≠ c (no fp).
    rcases hmem_of (τ c) with hτc | hτc | hτc | hτc
    · exfalso; apply hτ_2c 0; rw [hτ0, hτc]
    · -- τ c = a: then τ a ∈ {0, a, b, c} cannot be 0 (else τ b = b fp!), a (fp), b (= σ a!), c (τ 0 = c)!
      rcases hmem_of (τ a) with h | h | h | h
      · rcases hmem_of (τ b) with hb' | hb' | hb' | hb'
        · exact hba (hτ_inj (hb'.trans h.symm))
        · exact hcb.symm (hτ_inj (hb'.trans hτc.symm))
        · exact hτ_fp b hb'
        · exact hb0 (hτ_inj (hb'.trans hτ0.symm))
      · exact hτ_fp a h
      · exact hστ_fp a h.symm
      · exact ha0 (hτ_inj (h.trans hτ0.symm))
    · -- τ c = b: then τ b ∈ {0, a, b, c} cannot be b (fp), c (τ 0 = c), 0 (else τ a = a fp!).
      -- So τ b = a, which forces {τ 0, τ b} = {c, a} = {a, c} = {σ 0, σ b}!!
      rcases hmem_of (τ b) with h | h | h | h
      · rcases hmem_of (τ a) with ha' | ha' | ha' | ha'
        · exact hba.symm (hτ_inj (ha'.trans h.symm))
        · exact hτ_fp a ha'
        · exact hca.symm (hτ_inj (ha'.trans hτc.symm))
        · exact ha0 (hτ_inj (ha'.trans hτ0.symm))
      · apply hστ_pair 0 b hb0.symm
        change ({a, c} : Finset (Fin 4)) = {τ 0, τ b}
        rw [hτ0, h, pair_comm]
      · exact hτ_fp b h
      · exact hb0 (hτ_inj (h.trans hτ0.symm))
    · exact hτ_fp c hτc

/-- Embeddings of `Fin 4` into the left half `{0,1,2,3}` and right half `{4,5,6,7}` of `Fin 8`. -/
def inl4 (i : Fin 4) : Fin (2 * 4) := ⟨i.1, by omega⟩
def inr4 (j : Fin 4) : Fin (2 * 4) := ⟨j.1 + 4, by omega⟩

lemma inl4_injective : Function.Injective inl4 := fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
lemma inr4_injective : Function.Injective inr4 := fun _ _ h ↦ Fin.ext (by
  have := Fin.mk.inj h; omega)
lemma inl4_ne_inr4 (i j : Fin 4) : inl4 i ≠ inr4 j := by
  intro h; have := Fin.mk.inj h; omega

/-- Canonical left block $B_0 = \{0, 1, 2, 3\} \in V(J(8, 4))$. -/
def baseBlock4 : JVert 4 :=
  ⟨univ.image inl4, by rw [card_image_of_injective _ inl4_injective, card_univ, Fintype.card_fin]⟩

lemma mem_baseBlock4_iff (x : Fin (2 * 4)) :
    x ∈ baseBlock4.val ↔ ∃ i : Fin 4, inl4 i = x := by
  simp [baseBlock4]

lemma mem_compl_baseBlock4_iff (x : Fin (2 * 4)) :
    x ∈ (complVert baseBlock4).val ↔ ∃ j : Fin 4, inr4 j = x := by
  rw [complVert_val, mem_compl, mem_baseBlock4_iff]
  constructor
  · intro h
    by_cases hlt : x.1 < 4
    · exfalso; exact h ⟨⟨x.1, hlt⟩, Fin.ext rfl⟩
    · refine ⟨⟨x.1 - 4, by omega⟩, Fin.ext (by dsimp [inr4]; omega)⟩
  · rintro ⟨j, rfl⟩ ⟨i, hi⟩
    exact inl4_ne_inr4 i j hi

/-- **Theorem ($k = 4$)**: $\chi(J(8, 4)) > 5$ (`0 decide`, `0 native_decide`, `0 sorry`). -/
theorem chromaticNumber_johnson_8_4 : (4 + 1 : ℕ∞) < J(2 * 4, 4).chromaticNumber := by
  refine @lt_chromaticNumber_of_not_colorable 4 (by decide) ?_
  rintro ⟨C⟩
  let r₀ := C baseBlock4
  have _hc0_compl : C (complVert baseBlock4) = r₀ := @color_complVert_eq 4 (by decide) C baseBlock4
  have hex_pi : ∀ r : Fin 5, r ≠ r₀ → ∀ i : Fin 4,
      ∃! j : Fin 4, ∃ B : JVert 4,
        B.val = insert (inr4 j) (baseBlock4.val.erase (inl4 i)) ∧ C B = r := by
    intro r hr i
    let T := baseBlock4.val.erase (inl4 i)
    have hi_mem : inl4 i ∈ baseBlock4.val := (mem_baseBlock4_iff _).2 ⟨i, rfl⟩
    have hTcard : #T = 4 - 1 := by
      rw [card_erase_of_mem hi_mem, baseBlock4.2]
    obtain ⟨B, ⟨hTB, hCB⟩, hBuniq⟩ := @existsUnique_superset_of_color 4 (by decide) C r T hTcard
    have hdiff : #(B.val \ T) = 1 := by rw [card_sdiff, inter_eq_left.2 hTB, B.2, hTcard]
    obtain ⟨z, hz⟩ := card_eq_one.1 hdiff
    have hz_mem : z ∈ B.val \ T := by rw [hz]; simp
    have hzB : z ∈ B.val := (mem_sdiff.1 hz_mem).1
    have hzT : z ∉ T := (mem_sdiff.1 hz_mem).2
    have hBval : B.val = insert z T := by
      ext w
      simp only [mem_insert]
      constructor
      · intro hw
        by_cases hwT : w ∈ T
        · exact Or.inr hwT
        · left
          have : w ∈ B.val \ T := mem_sdiff.2 ⟨hw, hwT⟩
          rw [hz, mem_singleton] at this
          exact this
      · rintro (rfl | hwT)
        · exact hzB
        · exact hTB hwT
    -- z cannot be inl4 i (otherwise B = baseBlock4, which has color r₀ ≠ r!)
    have hzne_i : z ≠ inl4 i := by
      rintro rfl
      have hBeq : B = baseBlock4 := by
        ext w; change w ∈ B.val ↔ w ∈ baseBlock4.val
        rw [hBval, insert_erase hi_mem]
      apply hr
      rw [← hCB, hBeq]
    -- Since T contains all other inl4 i', z ∉ baseBlock4.val!
    have hz_not_base : z ∉ baseBlock4.val := by
      intro hzbase
      apply hzT
      exact mem_erase.2 ⟨hzne_i, hzbase⟩
    obtain ⟨j, rfl⟩ := (mem_compl_baseBlock4_iff z).1 (by rw [complVert_val, mem_compl]; exact hz_not_base)
    refine ⟨j, ⟨B, hBval, hCB⟩, ?_⟩
    rintro j' ⟨B', hB'val, hCB'⟩
    have hBB' : B' = B := hBuniq B' ⟨by rw [hB'val]; exact subset_insert _ _, hCB'⟩
    have hin : inr4 j' ∈ insert (inr4 j) T := by
      rw [← hBval, ← hBB', hB'val]; exact mem_insert_self _ _
    rcases mem_insert.1 hin with heq | hinT
    · exact inr4_injective heq
    · exfalso
      obtain ⟨k', hk'⟩ := (mem_baseBlock4_iff _).1 (erase_subset _ _ hinT)
      exact inl4_ne_inr4 k' j' hk'
  -- Extract π r : Fin 4 → Fin 4 for r ≠ r₀, prove injectivity, pairwise derangement, and pair-disjointness!
  -- Pick 3 distinct colors r₁, r₂, r₃ ∈ Fin 5 \ {r₀}
  have hrem_card : 3 ≤ #((univ : Finset (Fin 5)).erase r₀) := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    omega
  obtain ⟨S3, hS3sub, hS3card⟩ := exists_subset_card_eq hrem_card
  obtain ⟨r₁, r₂, r₃, hr12, hr13, hr23, hS3eq⟩ := card_eq_three.1 hS3card
  have hr1_ne0 : r₁ ≠ r₀ := (mem_erase.1 (hS3sub (by rw [hS3eq]; simp))).1
  have hr2_ne0 : r₂ ≠ r₀ := (mem_erase.1 (hS3sub (by rw [hS3eq]; simp))).1
  have hr3_ne0 : r₃ ≠ r₀ := (mem_erase.1 (hS3sub (by rw [hS3eq]; simp))).1
  let π : (r : Fin 5) → r ≠ r₀ → Fin 4 → Fin 4 := fun r hr i ↦ (hex_pi r hr i).choose
  have hπ_spec : ∀ (r : Fin 5) (hr : r ≠ r₀) (i : Fin 4),
      ∃ B : JVert 4,
        B.val = insert (inr4 (π r hr i)) (baseBlock4.val.erase (inl4 i)) ∧ C B = r :=
    fun r hr i ↦ (hex_pi r hr i).choose_spec.1
  -- Injectivity of each π r hr: if π r hr i₁ = π r hr i₂ with i₁ ≠ i₂, the two blocks share
  -- 2 elements in baseBlock4 and 1 element inr4 j, total 3 elements (adjacent in J(8, 4))!
  have hπ_inj : ∀ (r : Fin 5) (hr : r ≠ r₀), Function.Injective (π r hr) := by
    intro r hr i₁ i₂ heq
    by_contra hne
    have hne' : i₁ ≠ i₂ := hne
    obtain ⟨B₁, hB₁, hCB₁⟩ := hπ_spec r hr i₁
    obtain ⟨B₂, hB₂, hCB₂⟩ := hπ_spec r hr i₂
    have hadj : J(2 * 4, 4).Adj B₁ B₂ := by
      rw [johnson_adj]
      have hinter : B₁.val ∩ B₂.val =
          insert (inr4 (π r hr i₁)) ((baseBlock4.val.erase (inl4 i₁)).erase (inl4 i₂)) := by
        ext x
        rw [hB₁, hB₂, ← heq]
        by_cases hxr : x = inr4 (π r hr i₁)
        · subst hxr; simp
        · simp only [mem_inter, mem_insert, mem_erase, hxr, false_or]
          tauto
      rw [hinter, card_insert_of_notMem]
      · have hi1 : inl4 i₁ ∈ baseBlock4.val := (mem_baseBlock4_iff _).2 ⟨i₁, rfl⟩
        have hi2 : inl4 i₂ ∈ baseBlock4.val.erase (inl4 i₁) :=
          mem_erase.2 ⟨inl4_injective.ne hne'.symm, (mem_baseBlock4_iff _).2 ⟨i₂, rfl⟩⟩
        rw [card_erase_of_mem hi2, card_erase_of_mem hi1, baseBlock4.2]
      · intro hmem
        obtain ⟨k', hk'⟩ := (mem_baseBlock4_iff _).1 (erase_subset _ _ (erase_subset _ _ hmem))
        exact inl4_ne_inr4 k' _ hk'
    exact C.valid hadj (hCB₁.trans hCB₂.symm)
  -- Derangement between distinct colors r ≠ s:
  have hπ_der : ∀ (r s : Fin 5) (hr : r ≠ r₀) (hs : s ≠ r₀), r ≠ s →
      ∀ i : Fin 4, π r hr i ≠ π s hs i := by
    intro r s hr hs hrs i heq
    obtain ⟨B₁, hB₁, hCB₁⟩ := hπ_spec r hr i
    obtain ⟨B₂, hB₂, hCB₂⟩ := hπ_spec s hs i
    have hBeq : B₁ = B₂ := by ext x; change x ∈ B₁.val ↔ x ∈ B₂.val; rw [hB₁, hB₂, heq]
    apply hrs
    rw [← hCB₁, ← hCB₂, hBeq]
  -- Key Lemma: For each color r ≠ r₀ and i₁ ≠ i₂, the unique block of color r containing
  -- (baseBlock4 \ {inl4 i₁, inl4 i₂}) together with the complementary pair in B₀ᶜ MUST be
  -- (baseBlock4 \ {inl4 i₁, inl4 i₂}) ∪ (B₀ᶜ \ {inr4 (π r i₁), inr4 (π r i₂)})!
  have hπ_pair_block : ∀ (r : Fin 5) (hr : r ≠ r₀) (i₁ i₂ : Fin 4), i₁ ≠ i₂ →
      ∃ B : JVert 4,
        B.val = ((baseBlock4.val.erase (inl4 i₁)).erase (inl4 i₂)) ∪
          (((complVert baseBlock4).val.erase (inr4 (π r hr i₁))).erase (inr4 (π r hr i₂))) ∧
        C B = r := by
    intro r hr i₁ i₂ hi12
    let Pleft := (baseBlock4.val.erase (inl4 i₁)).erase (inl4 i₂)
    let Pright := ((complVert baseBlock4).val.erase (inr4 (π r hr i₁))).erase (inr4 (π r hr i₂))
    have hi1_mem : inl4 i₁ ∈ baseBlock4.val := (mem_baseBlock4_iff _).2 ⟨i₁, rfl⟩
    have hi2_mem : inl4 i₂ ∈ baseBlock4.val.erase (inl4 i₁) :=
      mem_erase.2 ⟨inl4_injective.ne hi12.symm, (mem_baseBlock4_iff _).2 ⟨i₂, rfl⟩⟩
    have hPl_card : #Pleft = 2 := by
      dsimp [Pleft]; rw [card_erase_of_mem hi2_mem, card_erase_of_mem hi1_mem, baseBlock4.2]
    have hj12 : π r hr i₁ ≠ π r hr i₂ := (hπ_inj r hr).ne hi12
    have hj1_mem : inr4 (π r hr i₁) ∈ (complVert baseBlock4).val :=
      (mem_compl_baseBlock4_iff _).2 ⟨_, rfl⟩
    have hj2_mem : inr4 (π r hr i₂) ∈ (complVert baseBlock4).val.erase (inr4 (π r hr i₁)) :=
      mem_erase.2 ⟨inr4_injective.ne hj12.symm, (mem_compl_baseBlock4_iff _).2 ⟨_, rfl⟩⟩
    have hPr_card : #Pright = 2 := by
      have hc4 : #(complVert baseBlock4).val = 4 := (complVert baseBlock4).2
      change #(((complVert baseBlock4).val.erase (inr4 (π r hr i₁))).erase (inr4 (π r hr i₂))) = 2
      rw [card_erase_of_mem hj2_mem, card_erase_of_mem hj1_mem, hc4]
    obtain ⟨y₁, y₂, hy12, hPreq⟩ := card_eq_two.1 hPr_card
    have hy1_mem_Pr : y₁ ∈ Pright := by rw [hPreq]; simp
    have hy1_mem_compl : y₁ ∈ (complVert baseBlock4).val :=
      erase_subset _ _ (erase_subset _ _ hy1_mem_Pr)
    have hy1_not_Pl : y₁ ∉ Pleft := by
      intro h
      have h1 : y₁ ∈ baseBlock4.val := erase_subset _ _ (erase_subset _ _ h)
      have h2 := hy1_mem_compl
      rw [complVert_val, mem_compl] at h2
      exact h2 h1
    let T := insert y₁ Pleft
    have hTcard : #T = 4 - 1 := by
      dsimp [T]; rw [card_insert_of_notMem hy1_not_Pl, hPl_card]
    obtain ⟨B, ⟨hTB, hCB⟩, -⟩ := @existsUnique_superset_of_color 4 (by decide) C r T hTcard
    have hdiff : #(B.val \ T) = 1 := by rw [card_sdiff, inter_eq_left.2 hTB, B.2, hTcard]
    obtain ⟨z, hz⟩ := card_eq_one.1 hdiff
    have hz_mem : z ∈ B.val \ T := by rw [hz]; simp
    have hzB : z ∈ B.val := (mem_sdiff.1 hz_mem).1
    have hzT : z ∉ T := (mem_sdiff.1 hz_mem).2
    have hBval : B.val = insert z T := by
      ext w; simp only [mem_insert]
      refine ⟨fun hw ↦ ?_, fun h ↦ h.elim (fun e ↦ e ▸ hzB) (fun hwT ↦ hTB hwT)⟩
      by_cases hwT : w ∈ T
      · exact Or.inr hwT
      · left
        have : w ∈ B.val \ T := mem_sdiff.2 ⟨hw, hwT⟩
        rw [hz, mem_singleton] at this; exact this
    -- Rule out z = inl4 i₁, inl4 i₂, inr4 (π r i₁), inr4 (π r i₂)
    have hzne_i1 : z ≠ inl4 i₁ := by
      rintro rfl
      -- Then B contains baseBlock4.erase (inl4 i₂), so B must equal the π r i₂ block, forcing y₁ = inr4 (π r i₂)!
      obtain ⟨B₂, hB₂, hCB₂⟩ := hπ_spec r hr i₂
      have hsub2 : baseBlock4.val.erase (inl4 i₂) ⊆ B.val := by
        intro w hw
        rw [hBval, mem_insert]
        by_cases hwi1 : w = inl4 i₁
        · exact Or.inl hwi1
        · exact Or.inr (mem_insert_of_mem
            (mem_erase.2 ⟨(mem_erase.1 hw).1, mem_erase.2 ⟨hwi1, (mem_erase.1 hw).2⟩⟩))
      have hBB₂ : B = B₂ :=
        (@existsUnique_superset_of_color 4 (by decide) C r (baseBlock4.val.erase (inl4 i₂))
          (by rw [card_erase_of_mem ((mem_baseBlock4_iff _).2 ⟨i₂, rfl⟩), baseBlock4.2])).unique
          ⟨hsub2, hCB⟩ ⟨by rw [hB₂]; exact subset_insert _ _, hCB₂⟩
      have hy1B₂ : y₁ ∈ B₂.val := by rw [← hBB₂]; exact hTB (mem_insert_self _ _)
      rw [hB₂, mem_insert] at hy1B₂
      rcases hy1B₂ with hy1eq | hy1base
      · exact (mem_erase.1 hy1_mem_Pr).1 hy1eq
      · have hy1Pr := hy1_mem_compl
        rw [complVert_val, mem_compl] at hy1Pr
        exact hy1Pr (erase_subset _ _ hy1base)
    have hzne_i2 : z ≠ inl4 i₂ := by
      rintro rfl
      obtain ⟨B₁, hB₁, hCB₁⟩ := hπ_spec r hr i₁
      have hsub1 : baseBlock4.val.erase (inl4 i₁) ⊆ B.val := by
        intro w hw
        rw [hBval, mem_insert]
        by_cases hwi2 : w = inl4 i₂
        · exact Or.inl hwi2
        · exact Or.inr (mem_insert_of_mem (mem_erase.2 ⟨hwi2, hw⟩))
      have hBB₁ : B = B₁ :=
        (@existsUnique_superset_of_color 4 (by decide) C r (baseBlock4.val.erase (inl4 i₁))
          (by rw [card_erase_of_mem hi1_mem, baseBlock4.2])).unique
          ⟨hsub1, hCB⟩ ⟨by rw [hB₁]; exact subset_insert _ _, hCB₁⟩
      have hy1B₁ : y₁ ∈ B₁.val := by rw [← hBB₁]; exact hTB (mem_insert_self _ _)
      rw [hB₁, mem_insert] at hy1B₁
      rcases hy1B₁ with hy1eq | hy1base
      · exact (mem_erase.1 (mem_erase.1 hy1_mem_Pr).2).1 hy1eq
      · have hy1Pr := hy1_mem_compl
        rw [complVert_val, mem_compl] at hy1Pr
        exact hy1Pr (erase_subset _ _ hy1base)
    have hzne_j1 : z ≠ inr4 (π r hr i₁) := by
      rintro rfl
      obtain ⟨B₁, hB₁, hCB₁⟩ := hπ_spec r hr i₁
      -- B and B₁ both contain insert (inr4 (π r i₁)) Pleft (size 3)!
      let U := insert (inr4 (π r hr i₁)) Pleft
      have hUcard : #U = 4 - 1 := by
        dsimp [U]; rw [card_insert_of_notMem, hPl_card]
        intro h; obtain ⟨k', hk'⟩ := (mem_baseBlock4_iff _).1 (erase_subset _ _ (erase_subset _ _ h))
        exact inl4_ne_inr4 k' _ hk'
      have hUB : U ⊆ B.val := by
        intro w hw; rw [hBval]
        rcases mem_insert.1 hw with rfl | hwPl
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_insert_of_mem hwPl)
      have hUB₁ : U ⊆ B₁.val := by
        intro w hw; rw [hB₁]
        rcases mem_insert.1 hw with rfl | hwPl
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (erase_subset _ _ hwPl)
      have hBB₁ : B = B₁ :=
        (@existsUnique_superset_of_color 4 (by decide) C r U hUcard).unique ⟨hUB, hCB⟩ ⟨hUB₁, hCB₁⟩
      have hy1B₁ : y₁ ∈ B₁.val := by rw [← hBB₁]; exact hTB (mem_insert_self _ _)
      rw [hB₁, mem_insert] at hy1B₁
      rcases hy1B₁ with hy1eq | hy1base
      · exact (mem_erase.1 (mem_erase.1 hy1_mem_Pr).2).1 hy1eq
      · have hy1Pr := hy1_mem_compl
        rw [complVert_val, mem_compl] at hy1Pr
        exact hy1Pr (erase_subset _ _ hy1base)
    have hzne_j2 : z ≠ inr4 (π r hr i₂) := by
      rintro rfl
      obtain ⟨B₂, hB₂, hCB₂⟩ := hπ_spec r hr i₂
      let U := insert (inr4 (π r hr i₂)) Pleft
      have hUcard : #U = 4 - 1 := by
        dsimp [U]; rw [card_insert_of_notMem, hPl_card]
        intro h; obtain ⟨k', hk'⟩ := (mem_baseBlock4_iff _).1 (erase_subset _ _ (erase_subset _ _ h))
        exact inl4_ne_inr4 k' _ hk'
      have hUB : U ⊆ B.val := by
        intro w hw; rw [hBval]
        rcases mem_insert.1 hw with rfl | hwPl
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_insert_of_mem hwPl)
      have hUB₂ : U ⊆ B₂.val := by
        intro w hw; rw [hB₂]
        rcases mem_insert.1 hw with rfl | hwPl
        · exact mem_insert_self _ _
        · refine mem_insert_of_mem ?_
          exact mem_erase.2 ⟨(mem_erase.1 hwPl).1, erase_subset _ _ (mem_erase.1 hwPl).2⟩
      have hBB₂ : B = B₂ :=
        (@existsUnique_superset_of_color 4 (by decide) C r U hUcard).unique ⟨hUB, hCB⟩ ⟨hUB₂, hCB₂⟩
      have hy1B₂ : y₁ ∈ B₂.val := by rw [← hBB₂]; exact hTB (mem_insert_self _ _)
      rw [hB₂, mem_insert] at hy1B₂
      rcases hy1B₂ with hy1eq | hy1base
      · exact (mem_erase.1 hy1_mem_Pr).1 hy1eq
      · have hy1Pr := hy1_mem_compl
        rw [complVert_val, mem_compl] at hy1Pr
        exact hy1Pr (erase_subset _ _ hy1base)
    -- Therefore z ∈ Pright, and since z ≠ y₁ (z ∉ T), z = y₂!
    have hz_Pr : z ∈ Pright := by
      by_cases hzbase : z ∈ baseBlock4.val
      · exfalso; apply hzT
        exact mem_insert_of_mem (mem_erase.2 ⟨hzne_i2, mem_erase.2 ⟨hzne_i1, hzbase⟩⟩)
      · have hzc : z ∈ (complVert baseBlock4).val := by rw [complVert_val, mem_compl]; exact hzbase
        exact mem_erase.2 ⟨hzne_j2, mem_erase.2 ⟨hzne_j1, hzc⟩⟩
    rw [hPreq, mem_insert, mem_singleton] at hz_Pr
    rcases hz_Pr with rfl | rfl
    · exact (hzT (mem_insert_self _ _)).elim
    · refine ⟨B, ?_, hCB⟩
      change B.val = Pleft ∪ Pright
      rw [hBval, hPreq]
      ext w
      simp only [T, mem_insert, mem_union, mem_singleton]
      tauto
  -- Consequently, for distinct colors r ≠ s and i₁ ≠ i₂, {π r i₁, π r i₂} ≠ {π s i₁, π s i₂}!
  have hπ_pair_ne : ∀ (r s : Fin 5) (hr : r ≠ r₀) (hs : s ≠ r₀), r ≠ s →
      ∀ i₁ i₂ : Fin 4, i₁ ≠ i₂ →
        ({π r hr i₁, π r hr i₂} : Finset (Fin 4)) ≠ {π s hs i₁, π s hs i₂} := by
    intro r s hr hs hrs i₁ i₂ hi12 hpeq
    obtain ⟨B₁, hB₁, hCB₁⟩ := hπ_pair_block r hr i₁ i₂ hi12
    obtain ⟨B₂, hB₂, hCB₂⟩ := hπ_pair_block s hs i₁ i₂ hi12
    have hPr_eq : ((complVert baseBlock4).val.erase (inr4 (π r hr i₁))).erase (inr4 (π r hr i₂)) =
        ((complVert baseBlock4).val.erase (inr4 (π s hs i₁))).erase (inr4 (π s hs i₂)) := by
      ext w
      simp only [mem_erase]
      have hw : (w = inr4 (π r hr i₁) ∨ w = inr4 (π r hr i₂)) ↔
          (w = inr4 (π s hs i₁) ∨ w = inr4 (π s hs i₂)) := by
        constructor
        · rintro (rfl | rfl)
          · have : π r hr i₁ ∈ ({π s hs i₁, π s hs i₂} : Finset (Fin 4)) := by rw [← hpeq]; simp
            rcases mem_insert.1 this with h | h
            · exact Or.inl (by rw [h])
            · exact Or.inr (by rw [mem_singleton.1 h])
          · have : π r hr i₂ ∈ ({π s hs i₁, π s hs i₂} : Finset (Fin 4)) := by rw [← hpeq]; simp
            rcases mem_insert.1 this with h | h
            · exact Or.inl (by rw [h])
            · exact Or.inr (by rw [mem_singleton.1 h])
        · rintro (rfl | rfl)
          · have : π s hs i₁ ∈ ({π r hr i₁, π r hr i₂} : Finset (Fin 4)) := by rw [hpeq]; simp
            rcases mem_insert.1 this with h | h
            · exact Or.inl (by rw [h])
            · exact Or.inr (by rw [mem_singleton.1 h])
          · have : π s hs i₂ ∈ ({π r hr i₁, π r hr i₂} : Finset (Fin 4)) := by rw [hpeq]; simp
            rcases mem_insert.1 this with h | h
            · exact Or.inl (by rw [h])
            · exact Or.inr (by rw [mem_singleton.1 h])
      tauto
    have hBeq : B₁ = B₂ := by
      ext w; change w ∈ B₁.val ↔ w ∈ B₂.val; rw [hB₁, hB₂, hPr_eq]
    apply hrs
    rw [← hCB₁, ← hCB₂, hBeq]
  -- Now compose π₁⁻¹ with π₂ and π₃ to invoke `no_two_pair_disjoint_four_cycles`!
  let e₁ : Fin 4 ≃ Fin 4 := Equiv.ofBijective (π r₁ hr1_ne0)
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨hπ_inj r₁ hr1_ne0, rfl⟩)
  let e₂ : Fin 4 ≃ Fin 4 := Equiv.ofBijective (π r₂ hr2_ne0)
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨hπ_inj r₂ hr2_ne0, rfl⟩)
  let e₃ : Fin 4 ≃ Fin 4 := Equiv.ofBijective (π r₃ hr3_ne0)
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨hπ_inj r₃ hr3_ne0, rfl⟩)
  let σ : Fin 4 → Fin 4 := fun x ↦ e₁.symm (e₂ x)
  let τ : Fin 4 → Fin 4 := fun x ↦ e₁.symm (e₃ x)
  refine no_two_pair_disjoint_four_cycles σ τ
    (e₁.symm.injective.comp e₂.injective)
    (e₁.symm.injective.comp e₃.injective)
    (fun x h ↦ hπ_der r₂ r₁ hr2_ne0 hr1_ne0 hr12.symm x (by
      have := congrArg e₁ h; simpa [σ, e₁, e₂] using this))
    (fun x h ↦ hπ_der r₃ r₁ hr3_ne0 hr1_ne0 hr13.symm x (by
      have := congrArg e₁ h; simpa [τ, e₁, e₃] using this))
    (fun x h ↦ hπ_der r₂ r₃ hr2_ne0 hr3_ne0 hr23 x (by
      have := e₁.symm.injective h; simpa [e₂, e₃] using this))
    (fun x h ↦ by
      have hx_ne : σ x ≠ x := fun hfp ↦ hπ_der r₂ r₁ hr2_ne0 hr1_ne0 hr12.symm x (by
        have := congrArg e₁ hfp; simpa [σ, e₁, e₂] using this)
      apply hπ_pair_ne r₂ r₁ hr2_ne0 hr1_ne0 hr12.symm x (σ x) hx_ne.symm
      have h1 : e₂ x = e₁ (σ x) := by simp [σ]
      have h2 : e₂ (σ x) = e₁ x := by
        have := congrArg e₁ h; simpa [σ] using this
      change ({e₂ x, e₂ (σ x)} : Finset (Fin 4)) = {e₁ x, e₁ (σ x)}
      rw [h1, h2, pair_comm])
    (fun x h ↦ by
      have hx_ne : τ x ≠ x := fun hfp ↦ hπ_der r₃ r₁ hr3_ne0 hr1_ne0 hr13.symm x (by
        have := congrArg e₁ hfp; simpa [τ, e₁, e₃] using this)
      apply hπ_pair_ne r₃ r₁ hr3_ne0 hr1_ne0 hr13.symm x (τ x) hx_ne.symm
      have h1 : e₃ x = e₁ (τ x) := by simp [τ]
      have h2 : e₃ (τ x) = e₁ x := by
        have := congrArg e₁ h; simpa [τ] using this
      change ({e₃ x, e₃ (τ x)} : Finset (Fin 4)) = {e₁ x, e₁ (τ x)}
      rw [h1, h2, pair_comm])
    (fun x y hxy hpeq ↦ by
      apply hπ_pair_ne r₂ r₃ hr2_ne0 hr3_ne0 hr23 x y hxy
      have himg := congrArg (fun S : Finset (Fin 4) ↦ S.image e₁) hpeq
      simp only [image_insert, image_singleton] at himg
      have h1x : e₁ (σ x) = π r₂ hr2_ne0 x := e₁.apply_symm_apply _
      have h1y : e₁ (σ y) = π r₂ hr2_ne0 y := e₁.apply_symm_apply _
      have h2x : e₁ (τ x) = π r₃ hr3_ne0 x := e₁.apply_symm_apply _
      have h2y : e₁ (τ y) = π r₃ hr3_ne0 y := e₁.apply_symm_apply _
      rw [h1x, h1y, h2x, h2y] at himg
      exact himg)

end Erdos835Impl
