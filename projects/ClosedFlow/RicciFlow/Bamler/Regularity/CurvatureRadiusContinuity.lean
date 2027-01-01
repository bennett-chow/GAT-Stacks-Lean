/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.CurvatureRadiusSpatial
import RicciFlow.Bamler.Regularity.CurvatureRadiusTime
import DifferentialGeometry.Geometry.Comparison.DistanceFamily
import Mathlib.Topology.Order.LiminfLimsup
/-! # Joint continuity of the original extended curvature radius
The explicit spatial plus square-root time modulus uses the actual metric at t.
Joint continuity holds on the original admitted carrier, including endpoints and
infinite radius, without converting the radius to a real-valued function.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open scoped ENNReal Topology Manifold ContDiff
namespace DifferentialGeometry.PDE.RicciFlow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {D : RealTimeInterval}
/-- A bidirectional spacetime modulus for the actual extended curvature radius. -/
theorem curvatureRadius_spacetime_comparison
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hi : D.carrier.OrdConnected) (hreg : interior D.carrier ⊆ D.regular)
    (x y : M) {s t : ℝ} (hs : s ∈ D.carrier) (ht : t ∈ D.carrier) :
    let δ := riemannianEDistOf (S.base.metric t) x y +
      ENNReal.ofReal (Real.sqrt (2 * ((Module.finrank ℝ E : ℝ)^2 + 1) * |s - t|))
    curvatureRadius S x t ≤ curvatureRadius S y s + δ ∧
      curvatureRadius S y s ≤ curvatureRadius S x t + δ := by
  intro δ
  constructor
  · have hh := curvatureRadius_le_add_sqrt_time S hS hi hreg hs ht y
    have hx := curvatureRadius_le_add_riemannianEDistOf S x y t
    exact hx.trans ((add_le_add hh le_rfl).trans_eq (by dsimp only [δ]; ac_rfl))
  · have hh := curvatureRadius_le_add_sqrt_time S hS hi hreg ht hs y
    rw [abs_sub_comm t s] at hh
    have hx := curvatureRadius_le_add_riemannianEDistOf S y x t
    rw [riemannianEDistOf_comm] at hx
    exact hh.trans ((add_le_add hx le_rfl).trans_eq (by dsimp only [δ]; ac_rfl))

private theorem radius_tendsto_of_errors {α : Type*} {l : Filter α}
    {f e : α → ℝ≥0∞} {r : ℝ≥0∞} (he : Tendsto e l (𝓝 0))
    (hf : ∀ᶠ i in l, f i ≤ r + e i ∧ r ≤ f i + e i) : Tendsto f l (𝓝 r) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_ (by isBoundedDefault) (by isBoundedDefault)
  · calc
      r = liminf (fun _ : α => r) l := (liminf_const r).symm
      _ ≤ liminf (fun i => f i + e i) l := liminf_le_liminf (hf.mono fun _ h => h.2)
      _ = liminf f l := ENNReal.liminf_add_of_right_tendsto_zero he f
  · calc
      limsup f l ≤ limsup (fun i => r + e i) l := limsup_le_limsup (hf.mono fun _ h => h.1)
      _ = limsup (fun _ : α => r) l := ENNReal.limsup_add_of_right_tendsto_zero he _
      _ = r := limsup_const r

/-- The extended curvature radius is jointly continuous on the actual admitted spacetime. -/
theorem continuousOn_curvatureRadius
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hi : D.carrier.OrdConnected) (hreg : interior D.carrier ⊆ D.regular) :
    ContinuousOn (fun p : ℝ × M => curvatureRadius S p.2 p.1) (D.carrier ×ˢ univ) := by
  intro p hp
  let l := 𝓝[D.carrier ×ˢ univ] p
  have hd : Tendsto (fun q : ℝ × M => riemannianEDistOf (S.base.metric q.1) p.2 q.2)
      l (𝓝 0) := by
    have hh := Geometry.Riemannian.continuousOn_riemannianEDistOf S.base.metric hi
      hS.smoothMetric.metricTensor_cont (fun _ _ => RiemannianMetricComplete.of_compact _) p.2
    have hc : Tendsto
        (fun q : ℝ × M => riemannianEDistOf (S.base.metric q.1) p.2 q.2) l
        (𝓝 (riemannianEDistOf (S.base.metric p.1) p.2 p.2)) := hh p hp
    simpa only [riemannianEDistOf_self] using hc
  have ht : Tendsto (fun q : ℝ × M => |p.1 - q.1|) l (𝓝 0) := by
    have hh := ((tendsto_const_nhds (x := p.1)).sub
      (continuous_fst.continuousWithinAt (s := D.carrier ×ˢ univ) (x := p))).abs
    simpa only [sub_self, abs_zero] using hh
  let e := fun q : ℝ × M => riemannianEDistOf (S.base.metric q.1) q.2 p.2 +
    ENNReal.ofReal (Real.sqrt (2 * ((Module.finrank ℝ E : ℝ)^2 + 1) * |p.1 - q.1|))
  have he : Tendsto e l (𝓝 0) := by
    have hh := ENNReal.tendsto_ofReal
      (((tendsto_const_nhds (x := 2 * ((Module.finrank ℝ E : ℝ)^2 + 1))).mul ht).sqrt)
    have hzero : Tendsto
        (fun q : ℝ × M => ENNReal.ofReal
          (Real.sqrt (2 * ((Module.finrank ℝ E : ℝ)^2 + 1) * |p.1 - q.1|))) l (𝓝 0) := by
      simpa only [mul_zero, Real.sqrt_zero, ENNReal.ofReal_zero] using hh
    simpa only [e, riemannianEDistOf_comm, add_zero] using hd.add hzero
  apply radius_tendsto_of_errors he
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact curvatureRadius_spacetime_comparison S hS hi hreg q.2 p.2 hp.1 hq.1

end DifferentialGeometry.PDE.RicciFlow
