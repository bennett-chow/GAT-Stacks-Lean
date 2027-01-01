/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscProjectionAt

/-! # Projection masses through zeros -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- A chart formula for a global projection and its weight.
The smooth normalizer is positive even at a zero of the
projective denominator or the undivided determinant. -/
def nativeDiscProjectionChart {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (T : X → OpenPartialHomeomorph X E)
    (U : X → Set E) (d : X → ℝ) (y : X → E) (M : X → E → ℝ)
    (s : X → E → ℂ) (b : X → E → E) : Prop :=
  ∀ p, p ∈ (T p).source ∧ IsOpen (U p) ∧ U p ⊆ (T p).target ∧ T p p ∈ U p ∧
    AnalyticOnNhd ℂ (s p) (U p) ∧ AnalyticOnNhd ℂ (b p) (U p) ∧
    ContDiffOn ℝ ∞ (M p) (U p) ∧ ContDiffOn ℝ ∞ (d ∘ (T p).symm) (U p) ∧
    ∀ z ∈ U p, 0 < M p z ∧
      d ((T p).symm z) = nativeDiscProjectionMass (s p) (b p) z / M p z ∧
      (0 < d ((T p).symm z) → s p z • y ((T p).symm z) = b p z)

/-- Smoothness through zeros and the numerator equation
in any new frame on the locus of positive mass. -/
def nativeDiscProjectionGlueContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (s : E → ℂ) (b : E → E) (x : E),
    AnalyticAt ℂ s x → AnalyticAt ℂ b x →
    ContDiffAt ℝ ∞ (nativeDiscProjectionMass s b) x ∧
      (0 < nativeDiscProjectionMass s b x → ∀ a : ℂ,
        (a * s x) • ((s x)⁻¹ • b x) = a • b x)

/-- Squared complex norms are smooth at zero. Cancel the
section only after positivity of the product has forced it
to be nonzero. -/
theorem native_disc_projection_glue : nativeDiscProjectionGlueContract := by
  intro E _ _ _ s b x hs hb
  have hp := hs.fderiv.prod hb
  have h := ((ContinuousLinearMap.smulRightL ℂ E E).analyticAt_bilinear _).comp hp
  have hw : AnalyticAt ℂ (nativeDiscNumerator s b) x := (hs.smul hb.fderiv).sub h
  have hd := native_disc_analytic_det _ x hw
  refine ⟨?_, fun hm a => ?_⟩
  · exact ((hs.contDiffAt.restrict_scalars ℝ).norm_sq ℂ).mul
      ((hd.contDiffAt.restrict_scalars ℝ).norm_sq ℂ)
  · have hn : s x ≠ 0 := by
      intro hz
      simp [nativeDiscProjectionMass, hz] at hm
    rw [mul_smul, smul_inv_smul₀ hn]

end DifferentialGeometry.PDE.RicciFlow
end
