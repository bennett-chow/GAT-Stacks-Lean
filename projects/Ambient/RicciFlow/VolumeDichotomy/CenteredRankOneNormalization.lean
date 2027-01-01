/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.FlatFactorCurvatureRank
import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.TensorConvergence

/-! # Intrinsic normalization for the original rank-one escaping sequence -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle Manifold MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Convex DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

set_option backward.isDefEq.respectTransparency true in
/-- The actual centered limit detects rank one by the scalar invariant
|Rm| at its original normalized center. -/
theorem CenteredPotentialLine.center_norm_eq_one_of_rank_one
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (v : ℕ → ScalarSectionalFrame g f) {D : Matrix (Fin 3) (Fin 3) ℝ}
    (hD : Tendsto (fun n => (v n).matrix) atTop (𝓝 D)) (hpos : D.PosSemidef) (hr : D.rank = 1)
    (hf : Tendsto (fun n => f (v n).center) atTop atTop) {h r R : ℝ} (hh : 0 < h)
    (c : CenteredSmoothFlowChart (fun n => scalarBlowupMetric hn (v n).scalar_pos)
      (fun n => (v n).center) (-h) h (by linarith) r R) (L : CenteredPotentialLine hn c) :
    curvDerivNorm 0 (c.flow.base.metric 0) c.domain.basepoint = 1 := by
  have h₀ : (0 : ℝ) ∈ Ioo (-L.a) L.a := ⟨by linarith [L.a_pos],L.a_pos⟩
  have hJ : Ioo (-L.a) L.a ⊆ (RealTimeInterval.closed (-h) h (by linarith)).regular := by
    intro t ht
    change -h < t ∧ t < h
    constructor <;> linarith [L.le_chart,ht.1,ht.2]
  obtain ⟨hd,U,O,p,z,φ,hφ,F,_,hc,_,hprod,hv⟩ :=
    exists_threeFactor_patch_of_common_parallel_normal c.flow c.solution hdim h₀ hJ
      c.domain.basepoint L.open_U L.center L.V L.unit L.parallel L.dual
  let P := perpSpace (c.flow.family.metric 0) c.domain.basepoint (L.V c.domain.basepoint)
  let J := perpModel (c.flow.family.metric 0) c.domain.basepoint (L.V c.domain.basepoint)
  let : J.Boundaryless := ⟨by ext k; exact ⟨fun _ => trivial,fun _ => ⟨k,rfl⟩⟩⟩
  obtain ⟨b,hb,horth,hmat⟩ := L.center_hodge_eq_at (E := E) (M := M) hn v hD hf hh c (φ (p,z)) hc
  have hs : metricScalarAt (c.flow.family.metric 0) (φ (p,z)) = 1 := by
    rw [hc]
    exact c.scalar_basepoint_eq_one hn (fun n => (v n).scalar_pos) ⟨by linarith,hh.le⟩
  have he := ambient_curvNorm_eq_scalar_of_adapted_rank_one
    (E := P) (I := J) (B := 𝓘(ℝ, E)) (M := U) (P := c.domain.M) (F.family.metric 0)
    (c.flow.family.metric 0) O φ hφ (hprod 0 h₀) hd (p,z) b horth ((hv p z).trans hb.symm)
    (by rw [hs]; exact zero_lt_one) hmat hpos hr
  exact hc ▸ he.trans hs

set_option backward.isDefEq.respectTransparency true in
/-- Smooth convergence in the actual chart transfers an unframed norm at
the pointed center to the original scalar-normalized soliton metrics. -/
theorem CenteredSmoothFlowChart.center_norm_tendsto
    (hn : normalizedGradientRicciSoliton g f) (p : ℕ → M) (hp : ∀ n, 0 < metricScalarAt g (p n))
    {a b r R : ℝ} {hab : a ≤ b} (c : CenteredSmoothFlowChart
      (fun n => scalarBlowupMetric hn (hp n)) p a b hab r R) (ht : 0 ∈ Icc a b) :
    Tendsto (fun n => curvDerivNorm 0 (localSignScaledMetric hn (metricScalarAt g (p (c.seq n)))
      (hp (c.seq n)) 0) (p (c.seq n))) atTop (𝓝 (curvDerivNorm 0 (c.flow.base.metric 0)
        c.domain.basepoint)) := by
  let y := c.domain.basepoint
  have htend := ((c.metricConvergence ht) {y} isCompact_singleton 2).tendsto_curvDerivNorm_zero
    isCompact_singleton (mem_singleton y)
  simpa only [y,curvDerivNorm_localPullMetric,c.center_eq,scalarBlowupMetric,localSignScaledMetric]
    using htend

end RicciFlow.VolumeDichotomy
