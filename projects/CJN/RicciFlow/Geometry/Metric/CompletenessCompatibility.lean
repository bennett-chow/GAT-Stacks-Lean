/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Metric.Completeness
import DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.NormDiamond

/-! A complete ambient metric compatible with the actual smooth
Riemannian metric supplies its canonical metric completeness. -/

noncomputable section
open Bundle Manifold Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.RiemannianMetricComplete
open DifferentialGeometry.Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Completeness of a compatible ambient metric gives completeness of the
actual smooth Riemannian metric, without a second completeness assumption. -/
theorem of_compatible_complete_metric
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g) :
    RiemannianMetricComplete g := by
  have heq (x y : M) : riemannianEDistOf g x y = edist x y := by
    rw [riemannianEDistOf_eq_riemannianEDist g hEnorm, ← IsRiemannianManifold.out (I := I)]
  have hseq (s : ℕ → M)
      (hs : ∀ ε > (0 : ℝ≥0∞), ∃ N, ∀ m ≥ N, ∀ n ≥ N,
        riemannianEDistOf g (s m) (s n) < ε) :
      ∃ x, Tendsto s atTop (𝓝 x) := by
    apply cauchySeq_tendsto_of_complete
    apply EMetric.cauchySeq_iff.mpr
    simpa only [heq] using hs
  constructor
  let : IsManifold I 1 M := IsManifold.of_le (n := (∞ : WithTop ℕ∞))
    (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  exact EMetric.complete_of_cauchySeq_tendsto fun s hs => hseq s (EMetric.cauchySeq_iff.mp hs)
end DifferentialGeometry.RiemannianMetricComplete
