import Continuation.DiracNativeApproximation.NormalChart
import Continuation.DiracParametricVolume.DensityContinuity

/-! Actual normalized metric density on a prescribed coframe exponential chart. -/
noncomputable section
open Bundle Set MeasureTheory IndexTheory.Index DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
namespace Smoothability.SpinSpinCCompatibility
local notation "E4" => EuclideanSpace ℝ (Fin 4)
private local instance modelBorel : MeasurableSpace E4 := borel E4
private local instance modelBorelSpace : BorelSpace E4 := ⟨rfl⟩
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] [T2Space M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

/-- The actual density of a supplied coframe exponential chart is continuous, positive and
normalized at zero, and transports Euclidean volume to the original metric volume. -/
theorem metricCoframe_normal_chart_density :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ (a x : M) (e : OpenPartialHomeomorph E4 M), (0 : E4) ∈ e.source →
    (∀ v, e v = TauCeti.Manifold.riemannianExp I M x
      (((metricCoframe c a x).toContinuousLinearEquiv s.metric).symm v)) →
    ContMDiffOn 𝓘(ℝ, E4) I ∞ e e.source →
    ContMDiffOn I 𝓘(ℝ, E4) ∞ e.symm e.target →
    let J := normalizedParamDensity s.metric e
    ContinuousOn J e.source ∧ (∀ v ∈ e.source, 0 < J v) ∧ J 0 = 1 ∧
      Measure.map e ((volume.restrict e.source).withDensity
        (fun v => ENNReal.ofReal (J v))) = s.metricVolume.restrict e.target := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro a x e h0 hf he hei
  let d : PartialDiffeomorph 𝓘(ℝ, E4) I E4 M ∞ :=
    { e.toPartialEquiv with
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := he
      contMDiffOn_invFun := hei }
  have hp (v : E4) (hv : v ∈ e.source) : 0 < paramDensity s.metric e v :=
    paramDensity_pos_of_isLocalDiffeomorphAt s.metric
      (PartialDiffeomorph.isLocalDiffeomorphAt 𝓘(ℝ, E4) I ∞ d hv)
  have hc := continuousOn_paramDensity s.metric e.open_source (he.of_le (by simp))
  refine ⟨hc.div_const _, (fun v hv => normalizedParamDensity_pos s.metric e (hp v hv)
    (hp 0 h0)), normalizedParamDensity_zero s.metric e (hp 0 h0).ne', ?_⟩
  have hraw := map_paramDensity_eq_metricVolume s e (he.of_le (by simp))
  have hcenter : ENNReal.ofReal (paramDensity s.metric e 0) • modelHaar (E := E4) =
      volume := by
    rw [show (e : E4 → M) = _ from funext hf]
    exact paramDensity_metricCoframe_exp_zero_smul_modelHaar s.metric x (metricCoframe c a x)
  rw [← hcenter, Measure.restrict_smul, withDensity_smul_measure,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  have hweight : (fun v => ENNReal.ofReal (paramDensity s.metric e 0) *
      ENNReal.ofReal (normalizedParamDensity s.metric e v)) =
      (fun v => ENNReal.ofReal (paramDensity s.metric e v)) := by
    funext v
    rw [normalizedParamDensity_apply, ← ENNReal.ofReal_mul (hp 0 h0).le]
    congr 1
    simpa only [mul_div_assoc] using mul_div_cancel_left₀
      (paramDensity s.metric e v) (hp 0 h0).ne'
  change Measure.map e ((modelHaar.restrict e.source).withDensity
    (fun v => ENNReal.ofReal (paramDensity s.metric e 0) *
      ENNReal.ofReal (normalizedParamDensity s.metric e v))) = _
  rw [hweight]
  exact hraw

end Smoothability.SpinSpinCCompatibility
