/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.CanonicalComplexCovectorHeat.Support.CanonicalComplexCovectorHeatProofMaps

/-! Whole-proof SOURCE. Actual heat maps and positive-time graph lifts are defined
from the SAME real witnesses. No semigroup or complex-linearity conclusion is assumed. -/
noncomputable section
open Filter Set DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open scoped Topology
namespace DifferentialGeometry.ComplexDifferential.CanonicalComplexCovectorHeatProof
variable {X Y Z W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]

/-- Complex heat is the actual real conjugate for nonnegative time, identity otherwise. -/
def complexHeat (T : X ≃ₗᵢ[ℝ] Y) (J : X →L[ℝ] X)
    (hY : ∀ (r : ℝ) (y : Y), (r : ℂ) • y = r • y)
    (hT : ∀ x, T (J x) = Complex.I • T x)
    (S : BoundedC0Semigroup X)
    (hSJ : ∀ t x, 0 ≤ t → S t (J x) = J (S t x)) (t : ℝ) : Y →L[ℂ] Y :=
  if ht : 0 ≤ t then complexTransportBetween T T J J hY hY hT hT (S t)
    (fun x => hSJ t x ht) else ContinuousLinearMap.id ℂ Y

/-- Positive-time lifts use exactly the real lift and its derived J commutation. -/
def complexHeatLift (T : X ≃ₗᵢ[ℝ] Y) (V : Z ≃ₗᵢ[ℝ] W)
    (J : X →L[ℝ] X) (H : Z →L[ℝ] Z)
    (hY : ∀ (r : ℝ) (y : Y), (r : ℂ) • y = r • y)
    (hW : ∀ (r : ℝ) (w : W), (r : ℂ) • w = r • w)
    (hT : ∀ x, T (J x) = Complex.I • T x)
    (hV : ∀ u, V (H u) = Complex.I • V u)
    (U : ℝ → X →L[ℝ] Z)
    (hUJ : ∀ t x, 0 < t → U t (J x) = H (U t x)) (t : ℝ) : Y →L[ℂ] W :=
  if ht : 0 < t then complexTransportBetween T V J H hY hW hT hV (U t)
    (fun x => hUJ t x ht) else 0

/-- Literal positive-time heat intertwining. -/
theorem complexHeat_apply (T : X ≃ₗᵢ[ℝ] Y) (J : X →L[ℝ] X)
    (hY : ∀ (r : ℝ) (y : Y), (r : ℂ) • y = r • y)
    (hT : ∀ x, T (J x) = Complex.I • T x)
    (S : BoundedC0Semigroup X)
    (hSJ : ∀ t x, 0 ≤ t → S t (J x) = J (S t x))
    (t : ℝ) (ht : 0 ≤ t) (x : X) :
    complexHeat T J hY hT S hSJ t (T x) = T (S t x) := by
  rw [complexHeat, dite_eq_left ht]
  exact complexTransportBetween_apply T T J J hY hY hT hT _ _ x

/-- Literal positive-time domain lift intertwining. -/
theorem complexHeatLift_apply (T : X ≃ₗᵢ[ℝ] Y) (V : Z ≃ₗᵢ[ℝ] W)
    (J : X →L[ℝ] X) (H : Z →L[ℝ] Z)
    (hY : ∀ (r : ℝ) (y : Y), (r : ℂ) • y = r • y)
    (hW : ∀ (r : ℝ) (w : W), (r : ℂ) • w = r • w)
    (hT : ∀ x, T (J x) = Complex.I • T x)
    (hV : ∀ u, V (H u) = Complex.I • V u)
    (U : ℝ → X →L[ℝ] Z)
    (hUJ : ∀ t x, 0 < t → U t (J x) = H (U t x))
    (t : ℝ) (ht : 0 < t) (x : X) :
    complexHeatLift T V J H hY hW hT hV U hUJ t (T x) = V (U t x) := by
  rw [complexHeatLift, dite_eq_left ht]
  exact complexTransportBetween_apply T V J H hY hW hT hV _ _ x

/-- A native BoundedC0Semigroup is produced, with pointwise equality at EVERY real time. -/
theorem complexHeat_real_semigroup (T : X ≃ₗᵢ[ℝ] Y) (J : X →L[ℝ] X)
    (hY : ∀ (r : ℝ) (y : Y), (r : ℂ) • y = r • y)
    (hT : ∀ x, T (J x) = Complex.I • T x)
    (S : BoundedC0Semigroup X)
    (hSJ : ∀ t x, 0 ≤ t → S t (J x) = J (S t x)) :
    ∀ t y, isometricSemigroup T (nonnegativeSemigroup S) t y =
      complexHeat T J hY hT S hSJ t y := by
  intro t y
  obtain ⟨x, rfl⟩ := T.surjective y
  by_cases ht : 0 ≤ t
  · change isometricConjugate T (nonnegativeSemigroup S t) (T x) = _
    rw [isometricConjugate_apply, nonnegativeSemigroup_apply S ht,
      complexHeat_apply T J hY hT S hSJ t ht]
  · change isometricConjugate T (if 0 ≤ t then S t else ContinuousLinearMap.id ℝ X) (T x) = _
    rw [ite_eq_right ht, isometricConjugate_id, complexHeat, dite_eq_right ht]
    rfl

/-- The lifted path is continuous in its actual inherited minimal-domain norm. -/
theorem complexHeatLift_continuousOn (T : X ≃ₗᵢ[ℝ] Y) (V : Z ≃ₗᵢ[ℝ] W)
    (J : X →L[ℝ] X) (H : Z →L[ℝ] Z)
    (hY : ∀ (r : ℝ) (y : Y), (r : ℂ) • y = r • y)
    (hW : ∀ (r : ℝ) (w : W), (r : ℂ) • w = r • w)
    (hT : ∀ x, T (J x) = Complex.I • T x)
    (hV : ∀ u, V (H u) = Complex.I • V u)
    (U : ℝ → X →L[ℝ] Z)
    (hUJ : ∀ t x, 0 < t → U t (J x) = H (U t x))
    (hU : ∀ x, ContinuousOn (fun t => U t x) (Ioi 0)) (y : Y) :
    ContinuousOn (fun t => complexHeatLift T V J H hY hW hT hV U hUJ t y) (Ioi 0) := by
  obtain ⟨x, rfl⟩ := T.surjective y
  have hc := V.continuous.comp_continuousOn (hU x)
  exact hc.congr (fun t ht => complexHeatLift_apply T V J H hY hW hT hV U hUJ t ht x)
end DifferentialGeometry.ComplexDifferential.CanonicalComplexCovectorHeatProof
