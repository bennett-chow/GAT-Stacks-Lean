import Continuation.DiracGaussianApproximation.FramedLimit
import Mathlib.Geometry.Manifold.Diffeomorph

/-! Genuine metric-coframe exponential charts on a prescribed original normal ball. -/
noncomputable section
open Bundle Set IndexTheory.Index TauCeti.Manifold
open scoped Manifold ContDiff Topology
namespace Smoothability.SpinSpinCCompatibility
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

/-- Every supplied original normal ball has its actual metric-coframe exponential chart.
The radius is retained exactly; no new normal neighborhood is selected. -/
theorem exists_metricCoframe_normal_chart :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ (a x : M) (R : ℝ), IsNormalDomain I M x (Metric.ball 0 R) →
    ∃ e : OpenPartialHomeomorph E4 M,
      e.source = Metric.ball 0 R ∧
      e.target = riemannianExp I M x '' Metric.ball 0 R ∧
      (∀ v, e v = riemannianExp I M x
        (((metricCoframe c a x).toContinuousLinearEquiv s.metric).symm v)) ∧
      ContMDiffOn 𝓘(ℝ, E4) I ∞ e e.source ∧
      ContMDiffOn I 𝓘(ℝ, E4) ∞ e.symm e.target := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro a x R hn
  let L := ((metricCoframe c a x).toContinuousLinearEquiv s.metric).symm
  let d := L.toDiffeomorph.toPartialDiffeomorph.trans hn.toPartialDiffeomorph
  let e := d.toOpenPartialHomeomorph
  have hs : e.source = Metric.ball 0 R := by
    ext v
    change (v ∈ Set.univ ∧ L v ∈ hn.toPartialDiffeomorph.source) ↔ _
    rw [hn.toPartialDiffeomorph_source]
    simp only [mem_univ, true_and, Metric.mem_ball, dist_zero_right]
    rw [show ‖L v‖ = ‖v‖ from norm_metricCoframe_symm c a x v]
  have ht : e.target = riemannianExp I M x '' Metric.ball 0 R := by
    ext y
    change (y ∈ hn.toPartialDiffeomorph.target ∧ _ ∈ Set.univ) ↔ _
    simp only [mem_univ, and_true, hn.toPartialDiffeomorph_target]
  refine ⟨e, hs, ht, ?_, d.contMDiffOn, d.symm.contMDiffOn⟩
  intro v
  exact congrFun (hn.coe_toPartialDiffeomorph) (L v)

end Smoothability.SpinSpinCCompatibility
