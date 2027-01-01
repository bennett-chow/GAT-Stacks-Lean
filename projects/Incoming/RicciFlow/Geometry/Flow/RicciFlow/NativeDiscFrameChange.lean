/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscLogLevels

/-! # Projective disc projections in two local frames -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Squared norm of the product of the denominator and the
undivided Jacobian in a single coordinate chart and frame. -/
def nativeDiscProjectionMass {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : E → ℂ) (b : E → E) (x : E) : ℝ :=
  ‖s x‖ ^ 2 * ‖(nativeDiscNumerator s b x).det‖ ^ 2

/-- A common frame change multiplies the undivided numerator
by its square, with the coordinate differential on the right.
The formula includes zeros of the denominator and the minor. -/
def nativeDiscFrameChangeContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (s t a : E → ℂ) (b c ψ : E → E) (x : E),
    DifferentiableAt ℂ a x → DifferentiableAt ℂ ψ x →
    DifferentiableAt ℂ t (ψ x) → DifferentiableAt ℂ c (ψ x) →
    s =ᶠ[𝓝 x] a • (t ∘ ψ) → b =ᶠ[𝓝 x] a • (c ∘ ψ) →
    nativeDiscNumerator s b x =
      a x ^ 2 • (nativeDiscNumerator t c (ψ x)).comp (fderiv ℂ ψ x) ∧
    nativeDiscProjectionMass s b x =
      ‖a x ^ (2 * Module.finrank ℂ E + 1) * (fderiv ℂ ψ x).det‖ ^ 2 *
        nativeDiscProjectionMass t c (ψ x)

private theorem disc_transformed_det {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] (A B : E →L[ℂ] E) (c : ℂ) :
    (c • A.comp B).det = c ^ Module.finrank ℂ E * (A.det * B.det) := by
  change LinearMap.det (c • A.toLinearMap.comp B.toLinearMap) = _
  rw [LinearMap.det_smul, LinearMap.det_comp]

/-- The two frame-derivative terms cancel before any division.
The remaining factor has weight twice the dimension plus one. -/
theorem native_disc_frame_change : nativeDiscFrameChangeContract := by
  intro E _ _ _ s t a b c ψ x ha hp ht hc hs hb
  have hsx : s x = a x * t (ψ x) := hs.eq_of_nhds
  have hbx : b x = a x • c (ψ x) := hb.eq_of_nhds
  have h : nativeDiscNumerator s b x =
      a x ^ 2 • (nativeDiscNumerator t c (ψ x)).comp (fderiv ℂ ψ x) := by
    unfold nativeDiscNumerator
    rw [hs.fderiv_eq, hb.fderiv_eq, hsx, hbx,
      fderiv_smul ha (ht.comp x hp), fderiv_smul ha (hc.comp x hp),
      fderiv_comp x ht hp, fderiv_comp x hc hp]
    ext v
    simp only [Function.comp_apply, smul_apply, sub_apply, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    module
  refine ⟨h, ?_⟩
  unfold nativeDiscProjectionMass
  rw [h, disc_transformed_det, hsx, pow_succ (a x) (2 * Module.finrank ℂ E),
    pow_mul]
  simp only [norm_mul]
  ring

end DifferentialGeometry.PDE.RicciFlow
end
