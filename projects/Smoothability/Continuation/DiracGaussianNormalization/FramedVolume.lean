import Continuation.DiracGaussianNormalization.CenterDensity
import Continuation.DiracParametricVolume.FramedVolume

/-! Original metric volume in framed exponential coordinates with Euclidean normalization. -/

noncomputable section
open Bundle Set MeasureTheory IndexTheory.Index DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal

namespace Smoothability.SpinSpinCCompatibility

local notation "E4" => EuclideanSpace ℝ (Fin 4)

private local instance framedModelBorel : MeasurableSpace E4 := borel E4
private local instance framedModelBorelSpace : BorelSpace E4 := ⟨rfl⟩

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] [T2Space M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

/-- The original normalized density multiplies Euclidean volume in the actual exponential chart.
The center Gram factor is absorbed by the proven measure calibration, never replaced by one. -/
theorem map_framedExponential_normalizedDensity_eq_metricVolume :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ (a x : M) (ρ : ℝ), 0 < ρ →
    ∀ (χ : OpenPartialHomeomorph (M × E4) (M × M)), x ∈ c.cover a →
    χ.source = (c.cover a : Set M) ×ˢ Metric.ball 0 (8 * ρ) →
    (∀ p, χ p = (p.1, TauCeti.Manifold.riemannianExp I M p.1
      (((metricCoframe c a p.1).toContinuousLinearEquiv s.metric).symm p.2))) →
    ContMDiffOn (I.prod 𝓘(ℝ, E4)) (I.prod I) ∞ χ χ.source →
    ContMDiffOn (I.prod I) (I.prod 𝓘(ℝ, E4)) ∞ χ.symm χ.target →
    let Φ := fun v => TauCeti.Manifold.riemannianExp I M x
      (((metricCoframe c a x).toContinuousLinearEquiv s.metric).symm v)
    Measure.map Φ ((volume.restrict (Metric.ball (0 : E4) (8 * ρ))).withDensity
      (fun v => ENNReal.ofReal (framedExponentialDensity c a (x, v)))) =
        s.metricVolume.restrict {y | (x, y) ∈ χ.target} := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro a x ρ hρ χ hx hs hf hχ hχi
  have hraw := map_framedExponential_density_eq_metricVolume c a x ρ hρ χ hx hs hf hχ hχi
  have hcenter := paramDensity_metricCoframe_exp_zero_smul_modelHaar s.metric x
    (metricCoframe c a x)
  dsimp only at hcenter
  rw [← hcenter, Measure.restrict_smul, withDensity_smul_measure,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  exact hraw

end Smoothability.SpinSpinCCompatibility
