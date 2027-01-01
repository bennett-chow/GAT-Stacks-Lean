/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Geometry.Exponential.Intrinsic.Agreement
import DifferentialGeometry.Geometry.Exponential.MinimizingGeodesic
import DifferentialGeometry.Geometry.Metric.Distance.LocalCompletion

import HarmonicMaps.Geometry.Riemannian.ExponentialMetricLocality

/-! # Exponential windows retained by a dominating complete metric

Source: Chapter4, `l:stationary:local_radial_hessian_error` in the complete
working V151 manuscript. This local estimate does not close Theorem 5.5.
-/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.Exponential
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A complete dominating metric that agrees near a retained closed ball
preserves the original exponential on the whole metric-length tangent ball,
and supplies its actual original exponential-domain membership. -/
theorem expMap_eq_of_dominating_complete_metric
    (g g' : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g')
    {p : M} {R : ℝ} {W : Set M} (hW : IsOpen W)
    (hball : riemannianClosedBallOf g p R ⊆ W)
    (heq : ∀ z ∈ W, g'.inner z = g.inner z)
    (hle : ∀ z (w : TangentSpace I z), g.inner z w w ≤ g'.inner z w w)
    {v : TangentSpace I p} (hv : Real.sqrt (g.inner p v v) < R) :
    v ∈ expDomain g p ∧ expMap g p v = expMap g' p v := by
  classical
  by_cases hdim : Module.finrank ℝ E = 0
  · have hsub : Subsingleton E := (Module.finrank_zero_iff (R := ℝ)).mp hdim
    have hz : v = 0 := @Subsingleton.elim E hsub v 0
    rw [hz]
    exact ⟨zero_mem_expDomain g p, (expMap_zero g p).trans (expMap_zero g' p).symm⟩
  let : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g'.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨⟨g'.inner, g'.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : CompleteSpace M := hcomplete.complete
  have hEnorm : IsMetricNorm g' := tensor0SBundle_enorm_eq_riemannianBundle_enorm g'
  have hpW : p ∈ W := by
    apply hball
    change riemannianEDistOf g p p ≤ ENNReal.ofReal R
    rw [riemannianEDistOf_self]
    exact bot_le
  have hv' : v ∈ expDomain g' p := by
    rw [expDomain_eq_univ_of_completeSpace g' hEnorm p]
    trivial
  apply expMap_eq_of_metric_eqOn_segment g' g hW heq hv'
  intro t ht
  apply hball
  change riemannianEDistOf g p (expMap g' p (t • v)) ≤ ENNReal.ofReal R
  have hrad : expMap g' p (t • v) = intrinsicGeodesic g' hEnorm p v t :=
    (expMap_smul g' p v t).trans
      (congrFun (maximalGeodesic_eq_intrinsicGeodesic g' hEnorm p v) t)
  have hbound := intrinsicGeodesic_riemannianEDist_le g' hEnorm p v ht.1
  rw [intrinsicGeodesic_zero, sub_zero, heq p hpW] at hbound
  calc
    _ ≤ riemannianEDistOf g' p (expMap g' p (t • v)) := edistOf_mono g g' hle _ _
    _ = riemannianEDist I p (intrinsicGeodesic g' hEnorm p v t) := by
      rw [hrad, riemannianEDistOf_eq_riemannianEDist g' hEnorm]
    _ ≤ ENNReal.ofReal (Real.sqrt (g.inner p v v) * t) := hbound
    _ ≤ ENNReal.ofReal R := ENNReal.ofReal_le_ofReal
      ((mul_le_of_le_one_right (Real.sqrt_nonneg _) ht.2).trans hv.le)

/-- Injectivity is transported on exactly the same metric-length tangent
window; no numerical supremum or new injectivity-radius definition is needed. -/
theorem injOn_expMap_iff_of_dominating_complete_metric
    (g g' : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g')
    {p : M} {R : ℝ} {W : Set M} (hW : IsOpen W)
    (hball : riemannianClosedBallOf g p R ⊆ W)
    (heq : ∀ z ∈ W, g'.inner z = g.inner z)
    (hle : ∀ z (w : TangentSpace I z), g.inner z w w ≤ g'.inner z w w) :
    InjOn (expMap g p) {v : TangentSpace I p | Real.sqrt (g.inner p v v) < R} ↔
      InjOn (expMap g' p) {v : TangentSpace I p | Real.sqrt (g'.inner p v v) < R} := by
  have hpW : p ∈ W := by
    apply hball
    change riemannianEDistOf g p p ≤ ENNReal.ofReal R
    rw [riemannianEDistOf_self]
    exact bot_le
  have hpair := heq p hpW
  simp only [hpair]
  have hagree : EqOn (expMap g p) (expMap g' p)
      {v : TangentSpace I p | Real.sqrt (g.inner p v v) < R} :=
    fun _ hv => (expMap_eq_of_dominating_complete_metric g g' hcomplete hW hball heq hle hv).2
  exact hagree.injOn_iff

end DifferentialGeometry.Geometry.Riemannian.Exponential
end
