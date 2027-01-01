import Continuation.DiracParametricVolume.OriginalMetricVolume
import Continuation.DiracNormalDensity.ActualDensity

/-! The same framed exponential chart transports its normalized density
with the actual center factor. -/
noncomputable section
open Bundle Set MeasureTheory IndexTheory.Index DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
namespace Smoothability.SpinSpinCCompatibility
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

/-- Volume in the supplied original exponential chart is center density times normalized density.
The center is evaluated from the actual metric Gram matrix in its original model basis. -/
theorem map_framedExponential_density_eq_metricVolume :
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
    @Measure.map E4 M (borel E4) ‹MeasurableSpace M› Φ
      (((modelHaar (E := E4)).restrict (Metric.ball 0 (8 * ρ))).withDensity
        (fun v => ENNReal.ofReal (paramDensity s.metric Φ 0) *
          ENNReal.ofReal (framedExponentialDensity c a (x, v)))) =
      s.metricVolume.restrict {y | (x, y) ∈ χ.target} := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro a x ρ hρ χ hx hs hf hsm hinv
  let Φ := fun v => TauCeti.Manifold.riemannianExp I M x
    (((metricCoframe c a x).toContinuousLinearEquiv s.metric).symm v)
  have hb : ∀ p ∈ χ.source, (χ p).1 = p.1 := fun p _ => congrArg Prod.fst (hf p)
  let ψ := χ.slice hb x
  have hsource : ψ.source = Metric.ball 0 (8 * ρ) := by
    ext v
    change (x, v) ∈ χ.source ↔ _
    rw [hs]
    exact and_iff_right hx
  have hformula : (ψ : E4 → M) = Φ := by
    funext v
    exact congrArg Prod.snd (hf (x, v))
  have hzero : (x, (0 : E4)) ∈ χ.source := by
    rw [hs]
    exact ⟨hx, by simpa only [Metric.mem_ball, dist_self] using mul_pos (by norm_num) hρ⟩
  have hδ : 0 < paramDensity s.metric Φ 0 := by
    rw [← hformula]
    exact paramDensity_slice_pos s.metric χ hb hsm hinv hzero
  have hraw := map_paramDensity_eq_metricVolume s ψ
    ((χ.contMDiffOn_slice hb hsm x).of_le (by simp))
  change @Measure.map E4 M (borel E4) ‹MeasurableSpace M› ψ
    (((modelHaar (E := E4)).restrict ψ.source).withDensity
      (fun v => ENNReal.ofReal (paramDensity s.metric ψ v))) =
        s.metricVolume.restrict {y | (x, y) ∈ χ.target} at hraw
  rw [hsource, hformula] at hraw
  have hweight : (fun v => ENNReal.ofReal (paramDensity s.metric Φ 0) *
      ENNReal.ofReal (framedExponentialDensity c a (x, v))) =
      (fun v => ENNReal.ofReal (paramDensity s.metric Φ v)) := by
    funext v
    have hJ : framedExponentialDensity c a (x, v) =
        paramDensity s.metric Φ v / paramDensity s.metric Φ 0 := rfl
    rw [hJ, ← ENNReal.ofReal_mul hδ.le]
    congr 1
    field_simp [hδ.ne']
  change @Measure.map E4 M (borel E4) ‹MeasurableSpace M› Φ
    (((modelHaar (E := E4)).restrict (Metric.ball 0 (8 * ρ))).withDensity
      (fun v => ENNReal.ofReal (paramDensity s.metric Φ 0) *
        ENNReal.ofReal (framedExponentialDensity c a (x, v)))) = _
  rw [hweight]
  exact hraw

end Smoothability.SpinSpinCCompatibility
