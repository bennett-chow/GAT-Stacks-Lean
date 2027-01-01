/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.ActualUniformGaussianMajorant
import RicciFlow.Analysis.Heat.Evolving.TerminalVolumeWeight
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensityIntegrability

/-! # A fixed-measure Gaussian majorant for moving positive-time windows -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Integration
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The volume-density-weighted absolute functions have one integrable Gaussian
majorant relative to the fixed reference volume, hence one global L1 bound. -/
theorem moving_gaussian_window_majorant
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (hq : RiemannianMetricComplete q) (hn : 2 ≤ Module.finrank ℝ E) (p : M)
    (f : ℝ → M → ℝ) {κ C c δ T Λ : ℝ}
    (hκ : 0 ≤ κ) (hC : 0 ≤ C) (hc : 0 < c) (hδ : 0 < δ) (hδT : δ ≤ T)
    (hΛ : 0 < Λ)
    (hRic : ∀ x v, -κ * q.inner x v v ≤ ricciTensor q x v v)
    (hmetric : ∀ τ ∈ Icc δ T, ∀ x v, (g τ).inner x v v ≤ Λ * q.inner x v v)
    (hm : ∀ τ ∈ Icc δ T, Measurable (f τ))
    (hb : ∀ τ ∈ Icc δ T, ∀ x, |f τ x| ≤
      C * τ ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-(riemannianEDistOf q p x).toReal ^ 2 / (c * τ))) :
    ∃ W : M → ℝ, (∀ x, 0 ≤ W x) ∧ Integrable W (riemannianVolumeMeasure I M q) ∧
      (∀ τ ∈ Icc δ T, ∀ x, riemannianVolumeDensity q (g τ) x * |f τ x| ≤ W x) ∧
      (∀ τ ∈ Icc δ T, Integrable (f τ) (riemannianVolumeMeasure I M (g τ)) ∧
        (∫ x, |f τ x| ∂riemannianVolumeMeasure I M (g τ)) ≤
          ∫ x, W x ∂riemannianVolumeMeasure I M q) := by
  let D := Real.sqrt (Λ ^ Module.finrank ℝ E)
  let W := fun x => (D * C) * δ ^ (-(Module.finrank ℝ E : ℝ) / 2) *
    Real.exp (-(riemannianEDistOf q p x).toReal ^ 2 / (c * T))
  obtain ⟨hW, henv⟩ := actual_uniform_integrable_gaussian_majorant q hq hn p hκ
    (mul_nonneg (Real.sqrt_nonneg _) hC : 0 ≤ D * C) hc hδ hδT hRic
  have hW0 (x : M) : 0 ≤ W x := by dsimp only [W, D]; positivity
  have hbound (τ : ℝ) (hτ : τ ∈ Icc δ T) (x : M) :
      riemannianVolumeDensity q (g τ) x * |f τ x| ≤ W x := by
    have hρ := riemannianVolumeDensity_le_of_inner_le q (g τ) hΛ x (hmetric τ hτ x)
    have hp := mul_le_mul hρ (hb τ hτ x) (abs_nonneg _) (Real.sqrt_nonneg _)
    apply le_trans _ (henv τ hτ x)
    dsimp only [D] at *
    nlinarith only [hp]
  refine ⟨W, hW0, hW, hbound, ?_⟩
  intro τ hτ
  have hmeas : Measurable (fun x => riemannianVolumeDensity q (g τ) x * |f τ x|) :=
    (riemannianVolumeDensity_contMDiff q (g τ)).continuous.measurable.mul
    (continuous_abs.measurable.comp (hm τ hτ))
  have hi : Integrable (fun x => riemannianVolumeDensity q (g τ) x * |f τ x|)
      (riemannianVolumeMeasure I M q) := by
    apply hW.mono' hmeas.aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (riemannianVolumeDensity_pos q (g τ) x).le (abs_nonneg _))]
    exact hbound τ hτ x
  have hfi : Integrable (f τ) (riemannianVolumeMeasure I M (g τ)) := by
    rw [integrable_riemannianVolumeMeasure_iff q (g τ)]
    apply hi.mono' ((riemannianVolumeDensity_contMDiff q (g τ)).continuous.measurable.mul
      (hm τ hτ)).aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    change ‖riemannianVolumeDensity q (g τ) x * f τ x‖ ≤
      riemannianVolumeDensity q (g τ) x * |f τ x|
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (riemannianVolumeDensity_pos q (g τ) x)]
  refine ⟨hfi, ?_⟩
  rw [integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul q (g τ)]
  exact integral_mono_ae hi hW (Eventually.of_forall (hbound τ hτ))

end RicciFlow.Analysis.Integration
