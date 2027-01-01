import Continuation.DiracGaussianNormalization.CenterDensity
import Continuation.DiracNormalDensity.NormalizedDensity
import Continuation.DiracParametricVolume.DensityContinuity
import Continuation.DiracParametricVolume.GlobalVolume
import Continuation.SignatureVolumeIntegral.Volume

/-! Metric density and volume in a single orthonormal exponential coordinate system. -/
noncomputable section
open Bundle Set MeasureTheory IndexTheory.Index DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
namespace IndexTheory.Analysis
local notation "E4" => EuclideanSpace ℝ (Fin 4)
private local instance : MeasurableSpace E4 := borel E4
private local instance : BorelSpace E4 := ⟨rfl⟩
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
open DifferentialGeometry

/-- The actual normalized exponential density in a pointwise metric coframe pushes
forward to the partition-defined Riemannian volume on its entire chart target. -/
theorem metricCoframe_normal_density (g : SmoothRiemannianMetric I M) (x : M)
    (q : MetricTangentCoframe g x) (e : OpenPartialHomeomorph E4 M) (h0 : (0 : E4) ∈ e.source)
    (he : ContMDiffOn 𝓘(ℝ, E4) I ∞ e e.source)
    (hei : ContMDiffOn I 𝓘(ℝ, E4) ∞ e.symm e.target) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    (∀ v, e v = TauCeti.Manifold.riemannianExp I M x ((q.toContinuousLinearEquiv g).symm v)) →
    let J := normalizedParamDensity g e
    ContinuousOn J e.source ∧ (∀ v ∈ e.source, 0 < J v) ∧ J 0 = 1 ∧
      Measure.map e ((volume.restrict e.source).withDensity (fun v => ENNReal.ofReal (J v))) =
        (riemannianVolumeMeasure I M g).restrict e.target := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E4 (TangentSpace I : M → Type _) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  dsimp only
  intro hf
  let d : PartialDiffeomorph 𝓘(ℝ, E4) I E4 M ∞ :=
    { e.toPartialEquiv with
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := he
      contMDiffOn_invFun := hei }
  have hp (v : E4) (hv : v ∈ e.source) : 0 < paramDensity g e v :=
    paramDensity_pos_of_isLocalDiffeomorphAt g
      (PartialDiffeomorph.isLocalDiffeomorphAt 𝓘(ℝ, E4) I ∞ d hv)
  have hc := continuousOn_paramDensity g e.open_source (he.of_le (by simp))
  refine ⟨hc.div_const _, (fun v hv => normalizedParamDensity_pos g e (hp v hv) (hp 0 h0)),
    normalizedParamDensity_zero g e (hp 0 h0).ne', ?_⟩
  have hcenter : ENNReal.ofReal (paramDensity g e 0) • modelHaar (E := E4) = volume := by
    rw [show (e : E4 → M) = _ from funext hf]
    exact paramDensity_metricCoframe_exp_zero_smul_modelHaar g x q
  rw [← hcenter, Measure.restrict_smul, withDensity_smul_measure,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  have hweight : (fun v => ENNReal.ofReal (paramDensity g e 0) *
      ENNReal.ofReal (normalizedParamDensity g e v)) =
      (fun v => ENNReal.ofReal (paramDensity g e v)) := by
    funext v
    rw [normalizedParamDensity_apply, ← ENNReal.ofReal_mul (hp 0 h0).le]
    congr 1
    simpa only [mul_div_assoc] using mul_div_cancel_left₀ (paramDensity g e v) (hp 0 h0).ne'
  change Measure.map e ((modelHaar.restrict e.source).withDensity
    (fun v => ENNReal.ofReal (paramDensity g e 0) *
      ENNReal.ofReal (normalizedParamDensity g e v))) = _
  rw [hweight, riemannianVolumeMeasure_eq_riemannianVolume g]
  exact map_paramDensity_eq_riemannianVolume g e (he.of_le (by simp))

end IndexTheory.Analysis
