/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.DistanceHessianBounds
import DifferentialGeometry.Geometry.Metric.Distance.LocalCompletion

import HarmonicMaps.Geometry.Riemannian.CompleteMetricExponential
import HarmonicMaps.Geometry.Riemannian.SquaredDistanceHessianTransport

/-! # Squared-distance Hessian bounds from a retained compact local ball

Source: Chapter4, `l:stationary:local_radial_hessian_error` in the complete
working V151 manuscript. This local estimate does not close Theorem 5.5.
-/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.Exponential
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A compact local ball, actual exponential injectivity and sectional control
give the squared-distance Hessian bound on the same radius. The original
connected source need not be complete; zero dimension is included. -/
theorem abs_squaredDistance_hess_sub_inner_le_of_isCompact_closedBall
    (g : SmoothRiemannianMetric I M) (p : M) {K R : ℝ} (hR : 0 < R)
    (hcompact : IsCompact (riemannianClosedBallOf g p R))
    (hsmall : K ^ 2 * R ^ 2 < (Real.pi / 2) ^ 2)
    (hinj : InjOn (expMap g p) {v : TangentSpace I p | Real.sqrt (g.inner p v v) < R})
    (hsec : ∀ z ∈ riemannianBallOf g p R, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2)
    {q : M} (hq : q ∈ riemannianBallOf g p R) (Y : TangentSpace I q) :
    |hessFun g (fun z => (1 / 2 : ℝ) * (riemannianEDistOf g p z).toReal ^ 2) q Y Y -
        g.inner q Y Y| ≤
      (K ^ 2 * (riemannianEDistOf g p q).toReal ^ 2) * g.inner q Y Y := by
  classical
  by_cases hdim : Module.finrank ℝ E = 0
  · have hsub : Subsingleton E := (Module.finrank_zero_iff (R := ℝ)).mp hdim
    have hY : Y = 0 := @Subsingleton.elim E hsub Y 0
    simp only [hY, map_zero, sub_self, abs_zero, mul_zero, le_refl]
  let : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
  obtain ⟨g', W, hcomplete, hW, hball, heq, hle, hd, _, _, _⟩ :=
    Geometry.exists_complete_metric_extension_of_riemannianClosedBall g p hcompact
  have hinj' := (injOn_expMap_iff_of_dominating_complete_metric
    g g' hcomplete hW hball heq hle).mp hinj
  have hhess := squaredDistance_hess_congr_metric g g' hW hball heq hle hq
  have hqW : q ∈ W := by
    apply hball
    change riemannianEDistOf g p q ≤ ENNReal.ofReal R
    exact le_of_lt hq
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g'.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨⟨g'.inner, g'.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : CompleteSpace M := hcomplete.complete
  have hEnorm : IsMetricNorm g' := tensor0SBundle_enorm_eq_riemannianBundle_enorm g'
  have hdist (x y : M) : riemannianEDistOf g' x y = riemannianEDist I x y :=
    riemannianEDistOf_eq_riemannianEDist g' hEnorm x y
  have hqin : (riemannianEDist I p q).toReal < R := by
    rw [← hdist p q, hd q hq]
    exact ENNReal.toReal_lt_of_lt_ofReal hq
  rw [expMap_eq_expMapIntrinsic g' hEnorm p] at hinj'
  have hsec' : ∀ z : M, (riemannianEDist I p z).toReal < R →
      ∀ v w : TangentSpace I z, LinearIndependent ℝ ![v, w] →
        |sectionalCurvature g' z v w| ≤ K ^ 2 := by
    intro z hz v w hvw
    have hz' : riemannianEDistOf g' p z < ENNReal.ofReal R := by
      apply (ENNReal.toReal_lt_toReal (riemannianEDistOf_ne_top g' p z)
        ENNReal.ofReal_ne_top).mp
      rwa [hdist, ENNReal.toReal_ofReal hR.le]
    have hzg : z ∈ riemannianBallOf g p R :=
      (edistOf_mono g g' hle p z).trans_lt hz'
    have hzW : z ∈ W := hball (show riemannianEDistOf g p z ≤ ENNReal.ofReal R from hzg.le)
    have hcurv : sectionalCurvature g' z v w = sectionalCurvature g z v w := by
      rw [sectionalCurvature_eq_metricRm04StandardAt_div,
        sectionalCurvature_eq_metricRm04StandardAt_div,
        metricRm04StandardAt_congr_metric g g' hW heq hzW, heq z hzW]
    rw [hcurv]
    exact hsec z hzg v w hvw
  have hb := abs_squaredDistance_hess_sub_inner_le_on_intrinsic_ball
    g' hEnorm p hR hsmall hinj' hsec' q hqin Y
  have hfun : (fun z => (1 / 2 : ℝ) * (riemannianEDist I p z).toReal ^ 2) =
      (fun z => (1 / 2 : ℝ) * (riemannianEDistOf g' p z).toReal ^ 2) := by
    funext z
    rw [hdist]
  rw [hfun, hhess, heq q hqW, ← hdist p q, hd q hq] at hb
  exact hb

end DifferentialGeometry.Geometry.Riemannian.Exponential
end
