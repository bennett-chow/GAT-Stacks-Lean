/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted identification of the initial current in the regular atlases.
-/
import AtlasGram
import RegularCurrent

/-! # The density of a top form in two holomorphic atlases -/

noncomputable section

open Bundle Manifold ComplexManifold ComplexManifold.PotentialCurrent Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.DifferentialForm DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold

universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {V U : Type u} [TopologicalSpace V] [TopologicalSpace U]
    [ChartedSpace E V] [ChartedSpace E U]
    [IsManifold 𝓘(ℂ, E) ∞ V] [IsManifold 𝓘(ℂ, E) ∞ U]

local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)

open private moving_real_derivative from MovingGram
open private metricGram_det_change from RicciFlow.Analysis.Complex.ComplexMixedTraceVolume

variable [T2Space V]

omit [IsManifold 𝓘(ℂ, E) ∞ V] [IsManifold 𝓘(ℂ, E) ∞ U] [T2Space V] in
/-- The orientation sign is positive since the real determinant
of the differential is the squared modulus of its complex determinant. -/
theorem atlas_real_det_pos (b : V ≃ₘ⟮II, II⟯ U) (hb : ContMDiff IC IC ∞ b) (v : V) :
    0 < LinearMap.det (mfderiv II II b v : E →L[ℝ] E).toLinearMap := by
  rw [moving_real_derivative b v ((hb v).mdifferentiableAt (by simp))]
  let K : E →L[ℂ] E := mfderiv IC IC b v
  change 0 < LinearMap.det (K.toLinearMap.restrictScalars ℝ)
  rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr (atlas_det_ne_zero b hb v))

/-- The oriented numerator and Riemannian denominator have exactly
the same change of basis factor. No orientation of the chosen basis
has to be fixed in advance. -/
theorem atlas_form_density (b : V ≃ₘ⟮II, II⟯ U) (hb : ContMDiff IC IC ∞ b)
    (h : SmoothRiemannianMetric II U) {N : ℕ} (e : Module.Basis (Fin N) ℝ E)
    (τ : Form E U N) (v : V) :
    formDensity (Diffeomorph.pullbackMetricCross h b) e (pullback b b.contMDiff τ) v =
      formDensity h e τ (b v) := by
  let L : E ≃L[ℝ] E := b.mfderivToContinuousLinearEquiv (by simp) v
  let B := e.map L.toLinearEquiv
  let A : E →ₗ[ℝ] E := (mfderiv II II b v : E →L[ℝ] E).toLinearMap
  have hp : 0 < LinearMap.det A := atlas_real_det_pos b hb v
  have hdet : (e.toMatrix B).det = LinearMap.det A := by
    have ht : e.toMatrix B = LinearMap.toMatrix e e A := by
      ext i j
      rw [Module.Basis.toMatrix_apply, LinearMap.toMatrix_apply]
      rfl
    rw [ht, LinearMap.det_toMatrix]
  have hg : MixedTrace.metricGram (Diffeomorph.pullbackMetricCross h b) v e =
      MixedTrace.metricGram h (b v) B := by
    ext i j
    exact Diffeomorph.pullbackMetricCross_inner h b v (e i) (e j)
  let η : E [⋀^Fin N]→ₗ[ℝ] ℝ := (τ (b v)).toAlternatingMap
  have ht : η (A ∘ e) = η e * e.det (A ∘ e) := by
    simpa only [AlternatingMap.smul_apply, smul_eq_mul] using!
      DFunLike.congr_fun (η.eq_smul_basis_det e) (A ∘ e)
  rw [Module.Basis.det_comp, Module.Basis.det_self, mul_one] at ht
  change η (A ∘ e) /
      Real.sqrt (MixedTrace.metricGram (Diffeomorph.pullbackMetricCross h b) v e).det =
    η e / Real.sqrt (MixedTrace.metricGram h (b v) e).det
  rw [ht, hg, metricGram_det_change h (b v) e B, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq_eq_abs]
  change η e * LinearMap.det A /
      (|(e.toMatrix B).det| * Real.sqrt (MixedTrace.metricGram h (b v) e).det) =
    η e / Real.sqrt (MixedTrace.metricGram h (b v) e).det
  rw [hdet, abs_of_pos hp, mul_comm (η e), mul_div_mul_left _ _ hp.ne']

end MMPCheck
end
