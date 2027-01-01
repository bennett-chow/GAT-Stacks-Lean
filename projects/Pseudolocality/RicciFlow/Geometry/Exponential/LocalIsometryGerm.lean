/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.LocalExponential
import RicciFlow.Geometry.Exponential.ModelGeodesicBound

/-! # Actual exponential naturality near the zero vector of a fixed core -/
noncomputable section
open Bundle Manifold Set TopologicalSpace DifferentialGeometry Filter
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Exponential
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NeZero (Module.finrank ℝ F)]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]

/-- A genuine local metric isometry commutes with the actual exponential map
for all sufficiently small tangent vectors. Confinement is proved from the
zero-vector neighborhood, rather than assumed as an extra geodesic hypothesis. -/
theorem eventually_expMap_map_partialIso
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (G : SmoothRiemannianMetric J N) (hG : RiemannianMetricComplete G)
    (e : PartialDiffeomorph I J M N ∞) (U : Opens M) (hU : (U : Set M) ⊆ e.source)
    (hpres : ∀ x ∈ U, ∀ v w : TangentSpace I x,
      g.inner x v w = G.inner (e x) (mfderiv I J e x v) (mfderiv I J e x w))
    (p : M) (hp : p ∈ U) :
    ∀ᶠ v : E in 𝓝 0,
      e (expMap g p (show TangentSpace I p from v)) =
        expMap G (e p) (mfderiv I J e p (show TangentSpace I p from v)) := by
  let _ : MetrizableSpace M := Manifold.metrizableSpace I M
  let _ : T3Space M := inferInstance
  let _ : MetrizableSpace N := Manifold.metrizableSpace J N
  let _ : T3Space N := inferInstance
  let _ : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let modelMetric : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let _ : PseudoEMetricSpace M := modelMetric.toPseudoEMetricSpace
  let _ : @CompleteSpace M modelMetric.toUniformSpace := hg.complete
  have hnorm : IsMetricNorm (I := I) g :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
  let _ : RiemannianBundle (fun x : N => TangentSpace J x) := ⟨G.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle F (fun x : N => TangentSpace J x) :=
    ⟨G.inner, G.contMDiff.continuous, fun _ _ _ => rfl⟩
  let targetMetric : EMetricSpace N := EMetricSpace.ofRiemannianMetric J N
  let _ : PseudoEMetricSpace N := targetMetric.toPseudoEMetricSpace
  let _ : @CompleteSpace N targetMetric.toUniformSpace := hG.complete
  have hnormG : IsMetricNorm (I := J) G :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := J) G x v
  have hnear : ∀ᶠ v : E in 𝓝 0, expMap g p (show TangentSpace I p from v) ∈ U := by
    have hc : ContinuousAt (fun v : E => expMap g p
        (show TangentSpace I p from v)) 0 := (expMap_contMDiffAt_zero g p).continuousAt
    apply hc.preimage_mem_nhds
    change (U : Set M) ∈ 𝓝 (expMap g p (0 : TangentSpace I p))
    rw [expMap_zero (I := I) g p]
    exact U.isOpen.mem_nhds hp
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp hnear
  filter_upwards [Metric.ball_mem_nhds (0 : E) hδ] with v hv
  have hstay : MapsTo (intrinsicGeodesic g hnorm p (show TangentSpace I p from v))
      (Icc (-1 : ℝ) 1) U := by
    intro t ht
    have htv : t • v ∈ Metric.ball (0 : E) δ := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
      have hh := mul_le_mul_of_nonneg_right (abs_le.mpr ht) (norm_nonneg v)
      simp only [one_mul] at hh
      exact hh.trans_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hv)
    have he : expMap g p (show TangentSpace I p from t • v) ∈ U := hδU htv
    rw [expMap_eq_expMapIntrinsic g hnorm p] at he
    change intrinsicGeodesic g hnorm p (t • (show TangentSpace I p from v)) 1 ∈ U at he
    rw [intrinsicGeodesic_smul] at he
    exact he
  have he := expMapIntrinsic_map_partialIso g G hnorm hnormG e U hU hpres p
    (show TangentSpace I p from v) hstay
  simpa only [expMap_eq_expMapIntrinsic g hnorm p,
    expMap_eq_expMapIntrinsic G hnormG (e p)] using he

end RicciFlow.Geometry.Exponential
