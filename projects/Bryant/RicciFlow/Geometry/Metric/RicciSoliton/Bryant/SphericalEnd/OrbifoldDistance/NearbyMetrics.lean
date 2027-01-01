/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.QuadraticBounds.Unit
import DifferentialGeometry.Geometry.Metric.RestrictionDistance
import DifferentialGeometry.Geometry.Metric.DistancePullback

/-! # Comparing intrinsic distances of two metrics which agree at one point -/
noncomputable section
open Bundle Filter Set Manifold
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
namespace BryantOrbifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
local notation "I" => 𝓘(ℝ, E)

/-- Agreement at a point gives a common neighborhood of quadratic comparison,
uniformly in tangent vectors. -/
theorem eventually_inner_le_of_inner_eq_at (g h : SmoothRiemannianMetric I M) (p : M)
    (heq : ∀ v : TangentSpace I p, g.inner p v v = h.inner p v v) {c : ℝ} (hc : 1 < c) :
    ∀ᶠ x in 𝓝 p, ∀ v : TangentSpace I x, g.inner x v v ≤ c * h.inner x v v := by
  let e := trivializationAt E (TangentSpace I) p
  let Q (G : SmoothRiemannianMetric I M) (y : M × E) :=
    G.inner y.1 (e.symmL ℝ y.1 y.2) (e.symmL ℝ y.1 y.2)
  let D := e.baseSet ×ˢ (univ : Set E)
  have hp : p ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) p
  have hco (G : SmoothRiemannianMetric I M) : ContinuousOn (Q G) D := by
    have hS : ContinuousOn (fun y : M × E => TotalSpace.mk' E
      (E := fun x : M => TangentSpace I x) y.1 (e.symm y.1 y.2)) D := e.continuousOn_symm
    apply ContinuousOn.congr ((metricQuad_cont G).comp_continuousOn hS)
    intro y hy
    change G.inner y.1 (e.symmL ℝ y.1 y.2) (e.symmL ℝ y.1 y.2) =
      G.inner y.1 (e.symm y.1 y.2) (e.symm y.1 y.2)
    rw [e.symmL_apply hy.1]
  have hu := (isCompact_sphere (0 : E) 1).eventually_forall_of_forall_eventually
    (x₀ := p) (P := fun x u => Q g (x,u) < c * Q h (x,u)) (fun u hu => by
      have hn : D ∈ 𝓝 (p,u) := (e.open_baseSet.prod isOpen_univ).mem_nhds ⟨hp,mem_univ _⟩
      apply ((hco g).continuousAt hn).eventually_lt
        (continuousAt_const.mul ((hco h).continuousAt hn))
      change g.inner p _ _ < c * h.inner p _ _
      rw [heq]
      apply lt_mul_of_one_lt_left ?_ hc
      apply h.pos
      intro hz
      have hh := e.continuousLinearMapAt_symmL (R := ℝ) hp u
      rw [hz,map_zero] at hh
      exact (ne_zero_of_mem_unit_sphere (⟨u,hu⟩ : Metric.sphere (0 : E) 1)) hh.symm)
  filter_upwards [hu,e.open_baseSet.mem_nhds hp] with x hx hxbase
  intro v
  let w := e.continuousLinearMapAt ℝ x v
  have hv : e.symmL ℝ x w = v := e.symmL_continuousLinearMapAt (R := ℝ) hxbase v
  by_cases hn : w = 0
  · rw [← hv,hn]
    simp
  have hnorm := norm_pos_iff.mpr hn
  have hunit : ‖w‖⁻¹ • w ∈ Metric.sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hnorm),
      inv_mul_cancel₀ hnorm.ne']
  have hb := hx _ hunit
  dsimp only [Q] at hb
  rw [map_smul,hv,metric_smul2,metric_smul2] at hb
  have hpos : 0 < ‖w‖⁻¹ * ‖w‖⁻¹ := by positivity
  calc
    g.inner x v v ≤ c * h.inner x v v := (le_of_mul_le_mul_left (a := ‖w‖⁻¹ * ‖w‖⁻¹)
      (by linarith only [hb]) hpos)

/-- Near a point where two metrics agree, each unrestricted intrinsic distance
is bounded by any factor strictly larger than one times the other. -/
theorem exists_nhds_edistOf_le_of_inner_eq_at [T3Space M]
    (g h : SmoothRiemannianMetric I M) (p : M)
    (heq : ∀ v : TangentSpace I p, g.inner p v v = h.inner p v v) {c : ℝ} (hc : 1 < c) :
    ∃ W ∈ 𝓝 p, ∀ x ∈ W, ∀ y ∈ W,
      riemannianEDistOf g x y ≤ ENNReal.ofReal c * riemannianEDistOf h x y := by
  obtain ⟨V,hV,hVo,hp⟩ := mem_nhds_iff.mp (eventually_inner_le_of_inner_eq_at g h p heq
    (c := c ^ 2) (by nlinarith))
  let U : TopologicalSpace.Opens M := ⟨V,hVo⟩
  obtain ⟨N,hN,hNres⟩ := exists_mem_nhds_riemannianEDistOf_restrictOpen_eq h U ⟨p,hp⟩
  refine ⟨N ∩ V,inter_mem hN (hVo.mem_nhds hp),fun x hx y hy => ?_⟩
  let x' : U := ⟨x,hx.2⟩
  let y' : U := ⟨y,hy.2⟩
  have hq (z : U) (v : TangentSpace I z) : (g.restrictOpen U).inner z v v ≤
      c ^ 2 * (h.restrictOpen U).inner z v v := hV z.2 v
  have hxy := edistOf_le_of_quad (h.restrictOpen U) (g.restrictOpen U)
    (sq_pos_of_pos (zero_lt_one.trans hc)) hq x' y'
  rw [Real.sqrt_sq (zero_le_one.trans hc.le),hNres x' y' hx.1 hy.1] at hxy
  exact (riemannianEDistOf_le_restrictOpen g U x' y').trans hxy

end BryantOrbifold
