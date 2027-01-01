/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.LinearAlgebra.Quaternion.TetrahedralCyclicAction

/-! # Sharp freeness and exact normalization of tetrahedral cyclic products

The effective quotient uses the actual representation kernel. Its reduction to
an odd coprime cyclic product preserves every matrix, hence the standard orientation.
-/

namespace IndexTheory.SphericalCotangentDefect

open scoped Quaternion
open CentralCyclicQuotient

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => Metric.sphere (0 : E4) 1

private theorem tetrahedral_coprime (m : ℕ) (hm : Odd m) (h3 : ¬ 3 ∣ m) :
    m.Coprime (Fintype.card BinaryTetrahedral.Group) := by
  rw [BinaryTetrahedral.card]
  have hc3 : m.Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm
  simpa using (hm.coprime_two_right.pow_right 3).mul_right hc3

private theorem top_subtype_surjective {G : Type*} [Group G] :
    Function.Surjective (⊤ : Subgroup G).subtype := fun g => ⟨⟨g, Subgroup.mem_top g⟩, rfl⟩

/-- At odd left order prime to three, the actual effective product is the original product. -/
noncomputable def tetrahedralCyclicProductOddEquiv (m : ℕ) [NeZero m]
    (hm : Odd m) (h3 : ¬ 3 ∣ m) :
    TetrahedralCyclicEffective m ⊤ ≃* Multiplicative (ZMod m) × BinaryTetrahedral.Group :=
  (QuotientGroup.quotientKerEquivOfComp (⊤ : Subgroup _).subtype top_subtype_surjective
    (circleProductAction m BinaryTetrahedral.representation)).trans
    (QuotientGroup.quotientKerEquivOfInjective _
      (RicciFlow.OrthogonalAction.injective_of_free _
        (circleProductAction_free m BinaryTetrahedral.representation
          BinaryTetrahedral.representation_injective (tetrahedral_coprime m hm h3))))

/-- Odd effective normalization keeps the ambient representative. -/
@[simp] theorem tetrahedralCyclicProductOddEquiv_mk (m : ℕ) [NeZero m]
    (hm : Odd m) (h3 : ¬ 3 ∣ m)
    (g : (⊤ : Subgroup (Multiplicative (ZMod m) × BinaryTetrahedral.Group))) :
    tetrahedralCyclicProductOddEquiv m hm h3 (QuotientGroup.mk g) = g.val := rfl

/-- Odd normalization preserves the actual matrices. -/
theorem tetrahedralCyclicProductOddEquiv_action (m : ℕ) [NeZero m]
    (hm : Odd m) (h3 : ¬ 3 ∣ m) (g : TetrahedralCyclicEffective m ⊤) :
    circleProductAction m BinaryTetrahedral.representation
      (tetrahedralCyclicProductOddEquiv m hm h3 g) = tetrahedralCyclicAction m ⊤ g := by
  induction g using QuotientGroup.induction_on with
  | H g => rfl

/-- The inverse odd normalization preserves the same matrices. -/
theorem tetrahedralCyclicProductOddEquiv_symm_action (m : ℕ) [NeZero m]
    (hm : Odd m) (h3 : ¬ 3 ∣ m) (g : Multiplicative (ZMod m) × BinaryTetrahedral.Group) :
    tetrahedralCyclicAction m ⊤ ((tetrahedralCyclicProductOddEquiv m hm h3).symm g) =
      circleProductAction m BinaryTetrahedral.representation g := by
  simpa only [MulEquiv.apply_symm_apply] using
    (tetrahedralCyclicProductOddEquiv_action m hm h3
      ((tetrahedralCyclicProductOddEquiv m hm h3).symm g)).symm

private def tetrahedralReduction (m : ℕ) (hm : Odd m) :
    (⊤ : Subgroup (Multiplicative (ZMod (2 * m)) × BinaryTetrahedral.Group)) →*
      Multiplicative (ZMod m) × BinaryTetrahedral.Group :=
  (centralMap m hm BinaryTetrahedral.centralSign BinaryTetrahedral.centralSign_sq
    BinaryTetrahedral.centralSign_commute).comp (⊤ : Subgroup _).subtype

private theorem tetrahedralReduction_surjective (m : ℕ) [NeZero m] (hm : Odd m) :
    Function.Surjective (tetrahedralReduction m hm) :=
  (section_rightInverse m hm BinaryTetrahedral.centralSign BinaryTetrahedral.centralSign_sq
    BinaryTetrahedral.centralSign_commute).surjective.comp top_subtype_surjective

private theorem tetrahedralRawAction_reduction (m : ℕ) [NeZero m] (hm : Odd m) :
    tetrahedralCyclicRawAction (2 * m) ⊤ =
      (circleProductAction m BinaryTetrahedral.representation).comp
        (tetrahedralReduction m hm) := by
  unfold tetrahedralCyclicRawAction tetrahedralReduction
  rw [circleProductAction_centralMap m hm BinaryTetrahedral.centralSign
    BinaryTetrahedral.centralSign_sq BinaryTetrahedral.centralSign_commute
    BinaryTetrahedral.representation BinaryTetrahedral.representation_centralSign]
  rfl

/-- At twice an odd order prime to three, absorb the shared central sign into the right factor. -/
noncomputable def tetrahedralCyclicProductEvenEquiv (m : ℕ) [NeZero m]
    (hm : Odd m) (h3 : ¬ 3 ∣ m) :
    TetrahedralCyclicEffective (2 * m) ⊤ ≃*
      Multiplicative (ZMod m) × BinaryTetrahedral.Group :=
  (QuotientGroup.quotientMulEquivOfEq
    (congrArg MonoidHom.ker (tetrahedralRawAction_reduction m hm))).trans
    ((QuotientGroup.quotientKerEquivOfComp (tetrahedralReduction m hm)
      (tetrahedralReduction_surjective m hm)
      (circleProductAction m BinaryTetrahedral.representation)).trans
      (QuotientGroup.quotientKerEquivOfInjective _
        (RicciFlow.OrthogonalAction.injective_of_free _
          (circleProductAction_free m BinaryTetrahedral.representation
            BinaryTetrahedral.representation_injective (tetrahedral_coprime m hm h3)))))

/-- Even effective normalization uses the specified central-sign map on representatives. -/
@[simp] theorem tetrahedralCyclicProductEvenEquiv_mk (m : ℕ) [NeZero m]
    (hm : Odd m) (h3 : ¬ 3 ∣ m)
    (g : (⊤ : Subgroup (Multiplicative (ZMod (2 * m)) × BinaryTetrahedral.Group))) :
    tetrahedralCyclicProductEvenEquiv m hm h3 (QuotientGroup.mk g) =
      centralMap m hm BinaryTetrahedral.centralSign BinaryTetrahedral.centralSign_sq
        BinaryTetrahedral.centralSign_commute g.val := rfl

/-- Even normalization preserves the actual matrices. -/
theorem tetrahedralCyclicProductEvenEquiv_action (m : ℕ) [NeZero m]
    (hm : Odd m) (h3 : ¬ 3 ∣ m) (g : TetrahedralCyclicEffective (2 * m) ⊤) :
    circleProductAction m BinaryTetrahedral.representation
      (tetrahedralCyclicProductEvenEquiv m hm h3 g) = tetrahedralCyclicAction (2 * m) ⊤ g := by
  induction g using QuotientGroup.induction_on with
  | H g => exact (congrArg (fun f => f g) (tetrahedralRawAction_reduction m hm)).symm

/-- The inverse even normalization preserves the same matrices. -/
theorem tetrahedralCyclicProductEvenEquiv_symm_action (m : ℕ) [NeZero m]
    (hm : Odd m) (h3 : ¬ 3 ∣ m) (g : Multiplicative (ZMod m) × BinaryTetrahedral.Group) :
    tetrahedralCyclicAction (2 * m) ⊤ ((tetrahedralCyclicProductEvenEquiv m hm h3).symm g) =
      circleProductAction m BinaryTetrahedral.representation g := by
  simpa only [MulEquiv.apply_symm_apply] using
    (tetrahedralCyclicProductEvenEquiv_action m hm h3
      ((tetrahedralCyclicProductEvenEquiv m hm h3).symm g)).symm

private theorem product_fixed_of_re (n : ℕ) [NeZero n]
    (t : Multiplicative (ZMod n)) (q : BinaryTetrahedral.Group)
    (hq : (BinaryTetrahedral.representation q : ℍ).re ≠ 1 ∧
      (BinaryTetrahedral.representation q : ℍ).re ≠ -1)
    (hre : (cyclicRep n t : ℍ).re = (BinaryTetrahedral.representation q : ℍ).re) :
    ∃ g : TetrahedralCyclicEffective n ⊤, g ≠ 1 ∧ ∃ x : S3,
      tetrahedralCyclicAction n ⊤ g (x : E4) = x := by
  let g : (⊤ : Subgroup (Multiplicative (ZMod n) × BinaryTetrahedral.Group)) :=
    ⟨(t, q), Subgroup.mem_top _⟩
  obtain ⟨x, hx⟩ := (exists_quaternionTwoSidedAction_fixed_iff _ _).mpr hre
  refine ⟨QuotientGroup.mk g, ?_, x, hx⟩
  intro h
  have hk : quaternionTwoSidedAction (cyclicRep n t, BinaryTetrahedral.representation q) = 1 :=
    (QuotientGroup.eq_one_iff g).mp h
  obtain ⟨he, hs⟩ := (quaternionTwoSidedAction_eq_one_iff _ _).mp hk
  rw [he] at hs
  rcases hs with hs | hs
  · exact hq.1 (congrArg (fun q : ℍ => q.re) hs)
  · exact hq.2 (congrArg (fun q : ℍ => q.re) hs)

/-- Every third-turn left factor gives a nonidentity effective sphere stabilizer. -/
theorem exists_tetrahedralCyclicProduct_fixed_of_three_dvd (n : ℕ) [NeZero n] (h3 : 3 ∣ n) :
    ∃ g : TetrahedralCyclicEffective n ⊤, g ≠ 1 ∧ ∃ x : S3,
      tetrahedralCyclicAction n ⊤ g (x : E4) = x := by
  obtain ⟨a, rfl⟩ := h3
  let q : BinaryTetrahedral.Group := ⟨BinaryTetrahedral.unit 16, ⟨16, rfl⟩⟩
  have hq : (BinaryTetrahedral.representation q : ℍ).re = (-1 / 2 : ℝ) := by
    change (((-1 / 2 : ℚ)) : ℝ) = (-1 / 2 : ℝ)
    norm_num
  apply product_fixed_of_re (3 * a) (Multiplicative.ofAdd (a : ZMod (3 * a))) q
  · rw [hq]
    norm_num
  · rw [cyclicRep_re, hq]
    change Real.cos (2 * Real.pi * ((a : ZMod (3 * a)).val : ℝ) /
      ((3 * a : ℕ) : ℝ)) = (-1 / 2 : ℝ)
    have ha : 0 < a := by have h := NeZero.pos (3 * a); omega
    rw [ZMod.val_natCast_of_lt (by omega : a < 3 * a)]
    have hc : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      rw [show 2 * Real.pi / 3 = 2 * (Real.pi / 3) by ring,
        Real.cos_two_mul, Real.cos_pi_div_three]
      norm_num
    rw [← hc]
    congr 1
    have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp

/-- Every quarter-turn left factor gives a nonidentity effective sphere stabilizer. -/
theorem exists_tetrahedralCyclicProduct_fixed_of_four_dvd (n : ℕ) [NeZero n] (h4 : 4 ∣ n) :
    ∃ g : TetrahedralCyclicEffective n ⊤, g ≠ 1 ∧ ∃ x : S3,
      tetrahedralCyclicAction n ⊤ g (x : E4) = x := by
  obtain ⟨a, rfl⟩ := h4
  let q : BinaryTetrahedral.Group := ⟨BinaryTetrahedral.unit 2, ⟨2, rfl⟩⟩
  have hq : (BinaryTetrahedral.representation q : ℍ).re = 0 := by
    change ((0 : ℚ) : ℝ) = 0
    norm_num
  apply product_fixed_of_re (4 * a) (Multiplicative.ofAdd (a : ZMod (4 * a))) q
  · rw [hq]
    norm_num
  · rw [cyclicRep_re, hq]
    change Real.cos (2 * Real.pi * ((a : ZMod (4 * a)).val : ℝ) /
      ((4 * a : ℕ) : ℝ)) = 0
    have ha : 0 < a := by have h := NeZero.pos (4 * a); omega
    rw [ZMod.val_natCast_of_lt (by omega : a < 4 * a), ← Real.cos_pi_div_two]
    congr 1
    have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp
    ring

/-- The actual full-product effective action is free exactly away from third and quarter turns. -/
theorem tetrahedralCyclicProduct_free_iff (n : ℕ) [NeZero n] :
    (∀ g : TetrahedralCyclicEffective n ⊤, ∀ x : S3,
      tetrahedralCyclicAction n ⊤ g (x : E4) = x → g = 1) ↔ ¬ 3 ∣ n ∧ ¬ 4 ∣ n := by
  constructor
  · intro hf
    constructor
    · intro h3
      obtain ⟨g, hg, x, hx⟩ := exists_tetrahedralCyclicProduct_fixed_of_three_dvd n h3
      exact hg (hf g x hx)
    · intro h4
      obtain ⟨g, hg, x, hx⟩ := exists_tetrahedralCyclicProduct_fixed_of_four_dvd n h4
      exact hg (hf g x hx)
  · rintro ⟨h3, h4⟩
    by_cases hn : Odd n
    · intro g x hx
      have he := circleProductAction_free n BinaryTetrahedral.representation
        BinaryTetrahedral.representation_injective (tetrahedral_coprime n hn h3)
        (tetrahedralCyclicProductOddEquiv n hn h3 g) x
        (by rwa [tetrahedralCyclicProductOddEquiv_action])
      exact (tetrahedralCyclicProductOddEquiv n hn h3).injective (he.trans (map_one _).symm)
    · obtain ⟨m, rfl⟩ := (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hn))
      have hm0 : m ≠ 0 := by intro h; simp [h] at h4
      let : NeZero m := ⟨hm0⟩
      have hm : Odd m := Nat.not_even_iff_odd.mp (by
        intro he
        obtain ⟨k, hk⟩ := even_iff_two_dvd.mp he
        apply h4
        exact ⟨k, by omega⟩)
      have hm3 : ¬ 3 ∣ m := fun h => h3 (dvd_mul_of_dvd_right h 2)
      intro g x hx
      have he := circleProductAction_free m BinaryTetrahedral.representation
        BinaryTetrahedral.representation_injective (tetrahedral_coprime m hm hm3)
        (tetrahedralCyclicProductEvenEquiv m hm hm3 g) x
        (by rwa [tetrahedralCyclicProductEvenEquiv_action])
      exact (tetrahedralCyclicProductEvenEquiv m hm hm3).injective (he.trans (map_one _).symm)

/-- Both sharp full-product normalizations give exact equivalences with the accepted odd model. -/
theorem exists_tetrahedralCyclicProduct_equiv (n m : ℕ) [NeZero n] [NeZero m]
    (hcop : m.Coprime (Fintype.card BinaryTetrahedral.Group)) (hn : n = m ∨ n = 2 * m) :
    ∃ e : TetrahedralCyclicEffective n ⊤ ≃*
        Multiplicative (ZMod m) × BinaryTetrahedral.Group,
      (∀ g, circleProductAction m BinaryTetrahedral.representation (e g) =
        tetrahedralCyclicAction n ⊤ g) ∧
      (∀ g, tetrahedralCyclicAction n ⊤ (e.symm g) =
        circleProductAction m BinaryTetrahedral.representation g) := by
  rw [BinaryTetrahedral.card] at hcop
  have hm : Odd m := Nat.coprime_two_right.mp
    (hcop.of_dvd_right (by decide : 2 ∣ 24))
  have h3 : ¬ 3 ∣ m := Nat.prime_three.coprime_iff_not_dvd.mp
    (hcop.of_dvd_right (by decide : 3 ∣ 24)).symm
  rcases hn with hn | hn
  · subst n
    exact ⟨tetrahedralCyclicProductOddEquiv m hm h3,
      tetrahedralCyclicProductOddEquiv_action m hm h3,
      tetrahedralCyclicProductOddEquiv_symm_action m hm h3⟩
  · subst n
    exact ⟨tetrahedralCyclicProductEvenEquiv m hm h3,
      tetrahedralCyclicProductEvenEquiv_action m hm h3,
      tetrahedralCyclicProductEvenEquiv_symm_action m hm h3⟩

/-- The actual normalized full product is free on the unit sphere. -/
theorem tetrahedralCyclicProduct_free (n m : ℕ) [NeZero n] [NeZero m]
    (hcop : m.Coprime (Fintype.card BinaryTetrahedral.Group)) (hn : n = m ∨ n = 2 * m)
    (g : TetrahedralCyclicEffective n ⊤) (x : S3)
    (hx : tetrahedralCyclicAction n ⊤ g (x : E4) = x) : g = 1 := by
  obtain ⟨e, he, _⟩ := exists_tetrahedralCyclicProduct_equiv n m hcop hn
  apply e.injective
  rw [map_one]
  exact circleProductAction_free m BinaryTetrahedral.representation
    BinaryTetrahedral.representation_injective hcop (e g) x (by rwa [he])

/-- The effective full product has the exact order of its normalized odd model. -/
theorem tetrahedralCyclicProduct_card (n m : ℕ) [NeZero n] [NeZero m]
    (hcop : m.Coprime (Fintype.card BinaryTetrahedral.Group)) (hn : n = m ∨ n = 2 * m) :
    Nat.card (TetrahedralCyclicEffective n ⊤) = m * 24 := by
  obtain ⟨e, _, _⟩ := exists_tetrahedralCyclicProduct_equiv n m hcop hn
  rw [Nat.card_congr e.toEquiv]
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_multiplicative,
    ZMod.card, BinaryTetrahedral.card]

end IndexTheory.SphericalCotangentDefect
