/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.FlatKillingFieldGrowthChildren
import DifferentialGeometry.Geometry.Metric.InfinitesimalDistance

/-! # (β1a-2-i-a): a chart in which the distance is Euclidean is a Riemannian isometry

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, line 7138.
Proves the child `FlatChartMetricNormStatement` (`FlatKillingFieldGrowthChildren.lean`). For
`u = Ψ⁻¹` at `Ψ y`, `|t| d(u(Ψ y), u(Ψ y + w / t)) = |w|` once `Ψ y + w / t` is in the target,
and the left side tends to `|du w|_g` (`tendsto_riemannianEDistOf_ray`). Then `du dΨ = id`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry Topology
open scoped Manifold ContDiff ENNReal
universe u
namespace RicciFlow.Bamler.Structure

/-- **(β1a-2-i-a) proved.** In a chart in which the Riemannian distance is Euclidean,
`|v|_g = |dΨ v|`. -/
theorem flatChartMetricNorm : FlatChartMetricNormStatement.{u} := by
  intro d _ M _ _ _ _ g Ψ hdist y hy v
  have hxt : Ψ y ∈ Ψ.target := Ψ.toPartialEquiv.map_source hy
  have hux : Ψ.symm (Ψ y) = y := Ψ.toPartialEquiv.left_inv hy
  have hs : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d) Ψ.symm (Ψ y) :=
    Ψ.symm.mdifferentiableAt (by simp) hxt
  have hf : MDifferentiableAt (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) Ψ y :=
    Ψ.mdifferentiableAt (by simp) hy
  have hnormw : ∀ w : EuclideanSpace ℝ (Fin d),
      Real.sqrt (g.inner (Ψ.symm (Ψ y))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d) Ψ.symm (Ψ y) w)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d) Ψ.symm (Ψ y) w)) = ‖w‖ := by
    intro w
    have hlim := Geometry.tendsto_riemannianEDistOf_ray g hs w
    refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
    have hi : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hray : Tendsto (fun t : ℝ => Ψ y + t⁻¹ • w) atTop (𝓝 (Ψ y)) := by
      simpa only [zero_smul, add_zero] using
        (tendsto_const_nhds (x := Ψ y)).add (hi.smul (tendsto_const_nhds (x := w)))
    have hev := hray.eventually (Ψ.open_target.mem_nhds hxt)
    filter_upwards [hev, eventually_gt_atTop 0] with t ht htpos
    have h1 : Ψ (Ψ.symm (Ψ y)) = Ψ y := Ψ.toPartialEquiv.right_inv hxt
    have h2 : Ψ (Ψ.symm (Ψ y + t⁻¹ • w)) = Ψ y + t⁻¹ • w := Ψ.toPartialEquiv.right_inv ht
    have hm1 : Ψ.symm (Ψ y) ∈ Ψ.source := Ψ.toPartialEquiv.map_target hxt
    have hm2 : Ψ.symm (Ψ y + t⁻¹ • w) ∈ Ψ.source := Ψ.toPartialEquiv.map_target ht
    rw [hdist _ hm1 _ hm2, h1, h2, edist_dist, ENNReal.toReal_ofReal dist_nonneg,
      dist_self_add_right, norm_smul, norm_inv, Real.norm_eq_abs, ← mul_assoc,
      mul_inv_cancel₀ (abs_pos.mpr htpos.ne').ne', one_mul]
  have hev2 : (Ψ.symm ∘ Ψ) =ᶠ[𝓝 y] id := by
    filter_upwards [Ψ.open_source.mem_nhds hy] with z hz
    exact Ψ.toPartialEquiv.left_inv hz
  have hc := mfderiv_comp y hs hf
  rw [hev2.mfderiv_eq, mfderiv_id] at hc
  have hv : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d) Ψ.symm (Ψ y)
      (mfderiv (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) Ψ y v) = v :=
    (DFunLike.congr_fun hc v).symm
  have key := hnormw (mfderiv (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) Ψ y v)
  rw [hv, hux] at key
  exact key

end RicciFlow.Bamler.Structure
