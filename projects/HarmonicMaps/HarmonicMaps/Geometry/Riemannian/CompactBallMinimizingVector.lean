/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.CompleteMetricExponential
import DifferentialGeometry.Topology.Manifold.ZeroDimensional
import DifferentialGeometry.Geometry.Exponential.MinimizingVector

/-! # Minimizing exponential vectors inside a compact local ball

A complete auxiliary metric retains distances and exponential vectors on the
specified original ball. The resulting vector belongs to the original domain.
-/
noncomputable section
open Set Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.Exponential
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Every point in the open ball has a minimizing exponential vector in the
original metric when the closed ball is compact. Neither curvature nor
injectivity nor source completeness is required. -/
theorem exists_expMap_eq_norm_distance_of_isCompact_closedBall
    (g : SmoothRiemannianMetric I M) (p : M) {R : ℝ}
    (hcompact : IsCompact (riemannianClosedBallOf g p R))
    (q : M) (hq : q ∈ riemannianBallOf g p R) :
    ∃ v : TangentSpace I p, v ∈ expDomain g p ∧ expMap g p v = q ∧
      Real.sqrt (g.inner p v v) = (riemannianEDistOf g p q).toReal := by
  classical
  by_cases hdim : Module.finrank ℝ E = 0
  · let : Subsingleton M := subsingleton_of_preconnected_of_finrank_eq_zero I hdim
    have hqeq : q = p := Subsingleton.elim q p
    refine ⟨0, zero_mem_expDomain g p, (expMap_zero g p).trans hqeq.symm, ?_⟩
    rw [hqeq, riemannianEDistOf_self]
    simp only [map_zero, Real.sqrt_zero, ENNReal.toReal_zero]
  let : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
  obtain ⟨g', W, hcomplete, hW, hball, heq, hle, hd, _, _, _⟩ :=
    Geometry.exists_complete_metric_extension_of_riemannianClosedBall g p hcompact
  have hpW : p ∈ W := hball (by
    change riemannianEDistOf g p p ≤ ENNReal.ofReal R
    rw [riemannianEDistOf_self]
    exact bot_le)
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g'.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨⟨g'.inner, g'.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : CompleteSpace M := hcomplete.complete
  have hEnorm : IsMetricNorm g' := tensor0SBundle_enorm_eq_riemannianBundle_enorm g'
  let v := minimizingVec g' hEnorm p q
  have hlen : Real.sqrt (g.inner p v v) = (riemannianEDistOf g p q).toReal := by
    rw [← heq p hpW, minimizingVec_len,
      ← riemannianEDistOf_eq_riemannianEDist g' hEnorm, hd q hq]
  have hv : Real.sqrt (g.inner p v v) < R :=
    hlen.trans_lt (ENNReal.toReal_lt_of_lt_ofReal hq)
  obtain ⟨hdom, hexp⟩ := expMap_eq_of_dominating_complete_metric g g'
    hcomplete hW hball heq hle hv
  refine ⟨v, hdom, hexp.trans ?_, hlen⟩
  rw [expMap_eq_expMapIntrinsic g' hEnorm p]
  exact minimizingVec_exp g' hEnorm p q

end DifferentialGeometry.Geometry.Riemannian.Exponential
end
