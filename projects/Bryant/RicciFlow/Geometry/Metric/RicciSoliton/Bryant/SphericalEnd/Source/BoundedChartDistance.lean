/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularChartTimeSlab

/-! # Native slice-distance distortion under a chartwise Riemann curvature bound -/
noncomputable section
open Set Filter Real Bamler DifferentialGeometry Manifold
open DifferentialGeometry.CheegerGromovCompactness
open Bamler.MetricFlow
open scoped Topology ENNReal Manifold ContDiff
namespace BryantBlueprint

/-- Conversion of the metric comparison factor to a distance comparison factor. -/
def curvatureMoveFactor (n : ℕ) (C t s : ℝ) : ℝ :=
  sqrt (exp (2 * ((n:ℝ)^2 * C) * (max t s - min t s)))

theorem curvatureMoveFactor_nonneg (n : ℕ) (C t s : ℝ) : 0 ≤ curvatureMoveFactor n C t s :=
  sqrt_nonneg _

/-- The neighborhood depends on the chart and the point. The factor depends only on
dimension, curvature bound and elapsed time. The distances are those in the true fibers. -/
theorem exists_chart_distance_nhds_of_curvature {I : Set ℝ} {F : MetricFlow I}
    (φ : F.RegularChart) (s t : φ.times) (p : φ.Carrier) (C : ℝ)
    (hcurv : ∀ v ∈ uIcc (t : ℝ) s, ∀ y, curvDerivNorm 0 (φ.metric v) y ≤ C) :
    ∃ U ∈ 𝓝 p, ∀ x ∈ U, ∀ y ∈ U, dist (φ.slice s x) (φ.slice s y) ≤
      curvatureMoveFactor φ.dim C t s * dist (φ.slice t x) (φ.slice t y) := by
  by_cases heq : t = s
  · subst s
    exact ⟨univ,univ_mem,fun _ _ _ _ => by simp [curvatureMoveFactor]⟩
  have hdiff : (t : ℝ) ≠ s := fun h => heq (Subtype.ext h)
  have hlo : min (t:ℝ) s < max (t:ℝ) (s:ℝ) := min_lt_max.mpr hdiff
  let c := exp (2 * ((φ.dim:ℝ)^2 * C) * (max (t:ℝ) (s:ℝ) - min (t:ℝ) (s:ℝ)))
  have hquad (x : φ.Carrier) (v : TangentSpace (𝓡 φ.dim) x) :
      (φ.metric s).inner x v v ≤ c * (φ.metric t).inner x v v := by
    have hspan : Icc (min (t:ℝ) s) (max (t:ℝ) s) ⊆ φ.times :=
      φ.ordConnected_times.uIcc_subset t.2 s.2
    have h := RicciFlow.Geometry.ChartCutoff.metric_inner_le_of_curvDerivNorm_le φ.metric
      φ.isRicciFlowOn hlo hspan (x := x) (fun τ hτ => hcurv τ hτ x) right_mem_uIcc left_mem_uIcc v
    simpa only [c,finrank_euclideanSpace_fin] using h
  obtain ⟨U,hU,hUt⟩ := φ.localIsometry t p
  obtain ⟨V,hV,hVs⟩ := φ.localIsometry s p
  refine ⟨U ∩ V,inter_mem hU hV,fun x hx y hy => ?_⟩
  have h := edistOf_le_of_quad (φ.metric t) (φ.metric s) (exp_pos _) hquad x y
  rw [← hUt x hx.1 y hy.1,← hVs x hx.2 y hy.2] at h
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (edist_ne_top _ _)) h
  simpa only [curvatureMoveFactor,c,ENNReal.toReal_mul,ENNReal.toReal_ofReal (sqrt_nonneg _),
    edist_dist,ENNReal.toReal_ofReal dist_nonneg] using h'
end BryantBlueprint
