/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.CanonicalComplexCovectorHeat.Support.CanonicalComplexCovectorHeatProofNormalization

/-! Whole-proof implementation SOURCE. These transports use the produced normalized
isometries and exact supplied real semigroup. They have not yet been compiled. -/
noncomputable section
open Filter Set DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open scoped Topology
namespace DifferentialGeometry.ComplexDifferential.CanonicalComplexCovectorHeatProof
section RealTransport
variable {X Y Z W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Isometric conjugation on the same physical Hilbert spaces. -/
def isometricConjugate (T : X ≃ₗᵢ[ℝ] Y) (R : X →L[ℝ] X) : Y →L[ℝ] Y :=
  T.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (R.comp T.symm.toContinuousLinearEquiv.toContinuousLinearMap)

/-- Isometric transport of a genuine minimal-domain lift. -/
def isometricLift (T : X ≃ₗᵢ[ℝ] Y) (V : Z ≃ₗᵢ[ℝ] W) (U : X →L[ℝ] Z) : Y →L[ℝ] W :=
  V.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (U.comp T.symm.toContinuousLinearEquiv.toContinuousLinearMap)

/-- The defining physical intertwining. -/
theorem isometricConjugate_apply (T : X ≃ₗᵢ[ℝ] Y) (R : X →L[ℝ] X) (x : X) :
    isometricConjugate T R (T x) = T (R x) := by
  simp only [isometricConjugate, ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.symm_apply_apply]

/-- The lift's physical intertwining. -/
theorem isometricLift_apply (T : X ≃ₗᵢ[ℝ] Y) (V : Z ≃ₗᵢ[ℝ] W)
    (U : X →L[ℝ] Z) (x : X) : isometricLift T V U (T x) = V (U x) := by
  simp only [isometricLift, ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.symm_apply_apply]

/-- Composition is preserved exactly, hence so are all Euler powers. -/
theorem isometricConjugate_comp (T : X ≃ₗᵢ[ℝ] Y) (R S : X →L[ℝ] X) :
    isometricConjugate T (R.comp S) =
      (isometricConjugate T R).comp (isometricConjugate T S) := by
  ext y
  obtain ⟨x, rfl⟩ := T.surjective y
  simp only [ContinuousLinearMap.comp_apply, isometricConjugate_apply]

/-- Identity is preserved at the actual initial time. -/
theorem isometricConjugate_id (T : X ≃ₗᵢ[ℝ] Y) :
    isometricConjugate T (ContinuousLinearMap.id ℝ X) = ContinuousLinearMap.id ℝ Y := by
  ext y
  obtain ⟨x, rfl⟩ := T.surjective y
  rw [isometricConjugate_apply]
  rfl

/-- The exact real scalar multiple is preserved. -/
theorem isometricConjugate_smul (T : X ≃ₗᵢ[ℝ] Y) (r : ℝ) (R : X →L[ℝ] X) :
    isometricConjugate T (r • R) = r • isometricConjugate T R := by
  ext y
  obtain ⟨x, rfl⟩ := T.surjective y
  simp only [isometricConjugate_apply, smul_apply, map_smul]

/-- The norm bound passes through the actual isometries, with the same constant. -/
theorem isometricConjugate_norm_le (T : X ≃ₗᵢ[ℝ] Y) (R : X →L[ℝ] X)
    {c : ℝ} (hc : 0 ≤ c) (hR : ‖R‖ ≤ c) : ‖isometricConjugate T R‖ ≤ c := by
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro y
  obtain ⟨x, rfl⟩ := T.surjective y
  rw [isometricConjugate_apply, T.norm_map, T.norm_map]
  exact R.le_of_opNorm_le hR x

/-- Time clipping changes only the otherwise unconstrained negative-time extension. -/
def nonnegativeSemigroup (S : BoundedC0Semigroup X) : BoundedC0Semigroup X where
  toFun t := if 0 ≤ t then S t else ContinuousLinearMap.id ℝ X
  apply_zero := by simp only [le_refl, ite_eq_left, S.apply_zero]
  apply_add t s ht hs := by
    simp only [ite_eq_left ht, ite_eq_left hs, ite_eq_left (add_nonneg ht hs),
      S.apply_add t s ht hs]
  opNorm_le_one t ht := by
    rw [ite_eq_left ht]
    exact S.opNorm_le_one t ht
  continuousOn_apply x := (S.continuousOn_apply x).congr fun t ht => by
    change 0 ≤ t at ht
    rw [ite_eq_left ht]

/-- Literal agreement on the only times entering the heat contract. -/
theorem nonnegativeSemigroup_apply (S : BoundedC0Semigroup X) {t : ℝ}
    (ht : 0 ≤ t) (x : X) : nonnegativeSemigroup S t x = S t x := by
  change (if 0 ≤ t then S t else ContinuousLinearMap.id ℝ X) x = _
  rw [ite_eq_left ht]

/-- The same real semigroup transferred through the produced normalized isometry. -/
def isometricSemigroup (T : X ≃ₗᵢ[ℝ] Y) (S : BoundedC0Semigroup X) :
    BoundedC0Semigroup Y where
  toFun t := isometricConjugate T (S t)
  apply_zero := by rw [S.apply_zero, isometricConjugate_id]
  apply_add t s ht hs := by rw [S.apply_add t s ht hs, isometricConjugate_comp]
  opNorm_le_one t ht := isometricConjugate_norm_le T (S t) zero_le_one (S.opNorm_le_one t ht)
  continuousOn_apply y := by
    obtain ⟨x, rfl⟩ := T.surjective y
    have h := T.continuous.comp_continuousOn (S.continuousOn_apply x)
    exact h.congr fun t _ => isometricConjugate_apply T (S t) x

/-- Normalize the positive-time domain lift's irrelevant nonpositive values to zero. -/
def positiveLift (U : ℝ → X →L[ℝ] Z) (t : ℝ) : X →L[ℝ] Z :=
  if 0 < t then U t else 0

/-- Its exact positive-time value is unchanged. -/
theorem positiveLift_apply (U : ℝ → X →L[ℝ] Z) {t : ℝ} (ht : 0 < t) (x : X) :
    positiveLift U t x = U t x := by rw [positiveLift, ite_eq_left ht]
end RealTransport
end DifferentialGeometry.ComplexDifferential.CanonicalComplexCovectorHeatProof
