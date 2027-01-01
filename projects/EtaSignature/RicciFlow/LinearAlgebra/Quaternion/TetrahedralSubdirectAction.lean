/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.Quaternion.TetrahedralSubdirect
import RicciFlow.LinearAlgebra.Quaternion.TetrahedralSubgroupAction
import RicciFlow.LinearAlgebra.Orthogonal.StandardMatrix

/-! # Oriented normalization and sharp freeness of subdirect tetrahedral actions -/

namespace IndexTheory.SphericalCotangentDefect

open scoped Matrix Quaternion
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => Metric.sphere (0 : E4) 1

private noncomputable def cubicEffectiveEquiv (m : ℕ) [NeZero m] :
    TetrahedralEffective m (BinaryTetrahedral.CubicLink.subgroup m) ≃*
      BinaryTetrahedral.CubicLink.Effective m :=
  QuotientGroup.quotientMulEquivOfEq (tetrahedralCubicLinkRawAction_kernel m)

private theorem cubicEffectiveEquiv_action (m : ℕ) [NeZero m]
    (g : TetrahedralEffective m (BinaryTetrahedral.CubicLink.subgroup m)) :
    tetrahedralCubicLinkAction m (cubicEffectiveEquiv m g) =
      tetrahedralSubgroupAction m (BinaryTetrahedral.CubicLink.subgroup m) g := by
  induction g using QuotientGroup.induction_on with
  | H g => rfl

private noncomputable def inverseEffectiveEquiv (m : ℕ) [NeZero m] :
    TetrahedralEffective m (BinaryTetrahedral.CubicInverseLink.subgroup m) ≃*
      BinaryTetrahedral.CubicLink.Effective m :=
  (QuotientGroup.quotientMulEquivOfEq (tetrahedralInverseLinkRawAction_kernel m)).trans
    (BinaryTetrahedral.CubicInverseLink.effectiveEquiv m)

private theorem inverseEffectiveEquiv_action (m : ℕ) [NeZero m]
    (g : TetrahedralEffective m (BinaryTetrahedral.CubicInverseLink.subgroup m)) :
    tetrahedralCubicLinkAction m (inverseEffectiveEquiv m g) * quaternionSwapFrame =
      quaternionSwapFrame * tetrahedralSubgroupAction m
        (BinaryTetrahedral.CubicInverseLink.subgroup m) g := by
  induction g using QuotientGroup.induction_on with
  | H g => exact tetrahedralInverseLinkRawAction_intertwining m g

/-- Every proper subdirect group has an actual positive intertwiner to the normalized action.
Both directions refer to the specified representations and the same group equivalence. -/
theorem exists_tetrahedralSubdirect_intertwiner (m : ℕ) [NeZero m]
    (H : Subgroup (Multiplicative (ZMod (6 * m)) × BinaryTetrahedral.Group))
    (hleft : Function.Surjective (Prod.fst ∘ H.subtype))
    (hright : Function.Surjective (Prod.snd ∘ H.subtype)) (hproper : H ≠ ⊤) :
    ∃ (e : TetrahedralEffective m H ≃* BinaryTetrahedral.CubicLink.Effective m)
      (C : E4 ≃ₗᵢ[ℝ] E4), LinearMap.det C.toLinearEquiv.toLinearMap = 1 ∧
        (∀ g, tetrahedralCubicLinkAction m (e g) * C = C * tetrahedralSubgroupAction m H g) ∧
        (∀ g, tetrahedralSubgroupAction m H (e.symm g) * C⁻¹ =
          C⁻¹ * tetrahedralCubicLinkAction m g) := by
  have hex : ∃ (e : TetrahedralEffective m H ≃* BinaryTetrahedral.CubicLink.Effective m)
      (C : E4 ≃ₗᵢ[ℝ] E4), LinearMap.det C.toLinearEquiv.toLinearMap = 1 ∧
        ∀ g, tetrahedralCubicLinkAction m (e g) * C = C * tetrahedralSubgroupAction m H g := by
    rcases BinaryTetrahedral.subdirect_eq_top_or_cubic_or_inverse m H hleft hright with
      h | h | h
    · exact False.elim (hproper h)
    · subst H
      refine ⟨cubicEffectiveEquiv m, 1, ?_, ?_⟩
      · exact LinearMap.det_id
      · intro g
        simpa only [mul_one, one_mul] using cubicEffectiveEquiv_action m g
    · subst H
      exact ⟨inverseEffectiveEquiv m, quaternionSwapFrame, det_quaternionSwapFrame,
        inverseEffectiveEquiv_action m⟩
  obtain ⟨e, C, hC, he⟩ := hex
  refine ⟨e, C, hC, he, ?_⟩
  intro g
  have h := he (e.symm g)
  rw [e.apply_symm_apply] at h
  apply mul_left_cancel (a := C)
  rw [← mul_assoc, ← h]
  simp [mul_assoc]

/-- The actual positive matrix conjugacy, in both directions. -/
theorem exists_tetrahedralSubdirect_matrix_conjugacy (m : ℕ) [NeZero m]
    (H : Subgroup (Multiplicative (ZMod (6 * m)) × BinaryTetrahedral.Group))
    (hleft : Function.Surjective (Prod.fst ∘ H.subtype))
    (hright : Function.Surjective (Prod.snd ∘ H.subtype)) (hproper : H ≠ ⊤) :
    ∃ (e : TetrahedralEffective m H ≃* BinaryTetrahedral.CubicLink.Effective m)
      (P : Matrix (Fin 4) (Fin 4) ℝ), Pᵀ * P = 1 ∧ P.det = 1 ∧
        (∀ g, standardMatrix (tetrahedralSubgroupAction m H g).toLinearEquiv.toLinearMap =
          P * standardMatrix (tetrahedralCubicLinkAction m (e g)).toLinearEquiv.toLinearMap * Pᵀ) ∧
        (∀ g, standardMatrix (tetrahedralCubicLinkAction m g).toLinearEquiv.toLinearMap =
          Pᵀ * standardMatrix
            (tetrahedralSubgroupAction m H (e.symm g)).toLinearEquiv.toLinearMap * P) := by
  obtain ⟨e, C, hC, he, _⟩ := exists_tetrahedralSubdirect_intertwiner m H hleft hright hproper
  let P := (standardMatrix C.toLinearEquiv.toLinearMap)ᵀ
  have hP : Pᵀ * P = 1 := by
    exact mul_eq_one_comm.mp (standardMatrix_linearIsometryEquiv_orthogonal C)
  have hmat (g : TetrahedralEffective m H) :
      standardMatrix (tetrahedralSubgroupAction m H g).toLinearEquiv.toLinearMap =
        P * standardMatrix (tetrahedralCubicLinkAction m (e g)).toLinearEquiv.toLinearMap * Pᵀ :=
    standardMatrix_eq_conj_of_intertwining _ _ _ (he g)
  refine ⟨e, P, hP, ?_, hmat, ?_⟩
  · rw [Matrix.det_transpose, det_standardMatrix]
    exact hC
  · intro g
    rw [hmat, e.apply_symm_apply]
    simp only [← Matrix.mul_assoc, hP, Matrix.one_mul]
    rw [Matrix.mul_assoc, hP, Matrix.mul_one]

/-- The full product always has a nonidentity effective stabilizer. -/
theorem exists_tetrahedralSubgroupAction_top_fixed (m : ℕ) [NeZero m] :
    ∃ g : TetrahedralEffective m ⊤, g ≠ 1 ∧ ∃ x : S3,
      tetrahedralSubgroupAction m ⊤ g (x : E4) = x := by
  let q : BinaryTetrahedral.Group := ⟨BinaryTetrahedral.unit 8, ⟨8, rfl⟩⟩
  let g : (⊤ : Subgroup (Multiplicative (ZMod (6 * m)) × BinaryTetrahedral.Group)) :=
    ⟨(Multiplicative.ofAdd (m : ZMod (6 * m)), q), Subgroup.mem_top _⟩
  have hre : (cyclicRep (6 * m) g.val.1 : ℍ).re =
      (BinaryTetrahedral.representation g.val.2 : ℍ).re := by
    have hq : (BinaryTetrahedral.representation g.val.2 : ℍ).re = (1 / 2 : ℝ) := by
      change (((1 / 2 : ℚ)) : ℝ) = (1 / 2 : ℝ)
      norm_num
    rw [cyclicRep_re, hq]
    change Real.cos (2 * Real.pi * ((m : ZMod (6 * m)).val : ℝ) /
      ((6 * m : ℕ) : ℝ)) = (1 / 2 : ℝ)
    rw [ZMod.val_natCast_of_lt (by have h := NeZero.pos m; omega : m < 6 * m),
      ← Real.cos_pi_div_three]
    congr 1
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    push_cast
    field_simp
    ring
  obtain ⟨x, hx⟩ := (exists_quaternionTwoSidedAction_fixed_iff _ _).mpr hre
  refine ⟨QuotientGroup.mk g, ?_, x, hx⟩
  intro hg
  have hk := (mem_tetrahedralSubgroupRawAction_ker_iff m ⊤ g).mp
    ((QuotientGroup.eq_one_iff g).mp hg)
  rcases hk with h | h
  all_goals
    have hh := congrArg (fun a : Multiplicative (ZMod (6 * m)) × BinaryTetrahedral.Group =>
      (a.2.val : ℍ[ℚ]).re) h
    norm_num [g, q, BinaryTetrahedral.unit, BinaryTetrahedral.coordinates,
      BinaryTetrahedral.centralSign] at hh

/-- Sharp freeness for every subdirect subgroup in the specified actual ambient model. -/
theorem tetrahedralSubdirectAction_free_iff (m : ℕ) [NeZero m]
    (H : Subgroup (Multiplicative (ZMod (6 * m)) × BinaryTetrahedral.Group))
    (hleft : Function.Surjective (Prod.fst ∘ H.subtype))
    (hright : Function.Surjective (Prod.snd ∘ H.subtype)) :
    (∀ g : TetrahedralEffective m H, ∀ x : S3,
      tetrahedralSubgroupAction m H g (x : E4) = x → g = 1) ↔
        H ≠ ⊤ ∧ Odd m ∧ 3 ∣ m := by
  by_cases hproper : H = ⊤
  · subst H
    obtain ⟨g, hg, x, hx⟩ := exists_tetrahedralSubgroupAction_top_fixed m
    constructor
    · intro hf
      exact False.elim (hg (hf g x hx))
    · rintro ⟨h, _⟩
      exact False.elim (h rfl)
  · obtain ⟨e, C, _, he, _⟩ := exists_tetrahedralSubdirect_intertwiner m H hleft hright hproper
    rw [RicciFlow.OrthogonalAction.free_iff_of_intertwining _ _ e C he 1,
      tetrahedralCubicLinkAction_free_iff]
    exact (and_iff_right hproper).symm

/-- Freeness on the sharp subdirect domain, with no stabilizer hypotheses supplied. -/
theorem tetrahedralSubdirectAction_free (m : ℕ) [NeZero m]
    (H : Subgroup (Multiplicative (ZMod (6 * m)) × BinaryTetrahedral.Group))
    (hleft : Function.Surjective (Prod.fst ∘ H.subtype))
    (hright : Function.Surjective (Prod.snd ∘ H.subtype))
    (hproper : H ≠ ⊤) (hm : Odd m) (h3 : 3 ∣ m) :
    ∀ g : TetrahedralEffective m H, ∀ x : S3,
      tetrahedralSubgroupAction m H g (x : E4) = x → g = 1 :=
  (tetrahedralSubdirectAction_free_iff m H hleft hright).mpr ⟨hproper, hm, h3⟩

/-- The proper subdirect effective action has exactly `24m` distinct matrices. -/
theorem tetrahedralEffective_card (m : ℕ) [NeZero m]
    (H : Subgroup (Multiplicative (ZMod (6 * m)) × BinaryTetrahedral.Group))
    (hleft : Function.Surjective (Prod.fst ∘ H.subtype))
    (hright : Function.Surjective (Prod.snd ∘ H.subtype)) (hproper : H ≠ ⊤) :
    Nat.card (TetrahedralEffective m H) = 24 * m := by
  obtain ⟨e, _, _, _, _⟩ := exists_tetrahedralSubdirect_intertwiner m H hleft hright hproper
  rw [Nat.card_congr e.toEquiv, BinaryTetrahedral.CubicLink.effective_card]

end IndexTheory.SphericalCotangentDefect
