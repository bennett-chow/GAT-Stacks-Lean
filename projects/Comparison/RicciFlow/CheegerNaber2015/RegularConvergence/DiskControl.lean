/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularConvergence.LocalComparison
import RicciFlow.CheegerNaber2015.RegularConvergence.StableDisk

/-! A uniform disk of injectivity and a common inner image near each comparison point. -/
noncomputable section
open Manifold Metric Set Filter Function
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.HarmonicRadius
variable {n : ℕ} {N : Type*} [MetricSpace N] [ChartedSpace (Coordinates n) N]
  {J : Type*} {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Coordinates n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)} {C : RegularChartFamily J N M g}
  {P : ∀ i, M i → N} {O : Set N}
local notation "E" => Coordinates n

theorem RegularChartFamily.IsLocalComparison.exists_stable_disk (h : C.IsLocalComparison P O)
    (ho : IsOpen O) (j : J) {x : E} (hx : x ∈ ball 0 (C.middle j)) (he : C.model j x ∈ O)
    {U : Set E} (hU : U ∈ 𝓝 x) :
    ∃ R > 0, ‖x‖ + R < C.radius j ∧ closedBall x R ⊆ U ∧
      ∀ᶠ i in atTop, InjOn (P i ∘ C.chart j i) (closedBall x R) ∧
      C.model j '' closedBall x (R/2) ⊆ P i '' (C.chart j i '' closedBall x R) := by
  let e := C.model j
  have ha := (C.middle_lt j).le.trans (C.outer_le j)
  have hxs : x ∈ e.source := C.source_eq j ▸ ball_subset_ball (C.middle_lt j).le hx
  have hnear : e ⁻¹' O ∈ 𝓝 x := (e.continuousAt hxs).tendsto (ho.mem_nhds he)
  obtain ⟨d, hd, hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (inter_mem hU (isOpen_ball.mem_nhds hx)) hnear)
  let R := min (d/2) ((C.radius j - ‖x‖)/2)
  have hxR := (mem_ball_zero_iff.mp hx).trans_le ha
  have hR : 0 < R := lt_min (by positivity) (by linarith)
  have h1 := min_le_left (d/2) ((C.radius j - ‖x‖)/2)
  have h2 := min_le_right (d/2) ((C.radius j - ‖x‖)/2)
  have hb : closedBall x R ⊆ (U ∩ ball 0 (C.middle j)) ∩ e ⁻¹' O :=
    (closedBall_subset_ball (by dsimp only [R]; linarith : R < d)).trans hsub
  obtain ⟨hsm, _, hval, hD⟩ := h.estimates j _ (isCompact_closedBall x R)
    (fun z hz => (hb hz).1.2) (fun z hz => (hb hz).2)
  refine ⟨R, hR, by dsimp only [R]; linarith, fun z hz => (hb hz).1.1, ?_⟩
  filter_upwards [hsm, Metric.tendstoUniformlyOn_iff.mp hval (R/2) (by positivity),
    Metric.tendstoUniformlyOn_iff.mp hD (1/2) (by norm_num)] with i hi hvi hDi
  let T := e.symm ∘ P i ∘ C.chart j i
  have hdif z (hz : z ∈ closedBall x R) : DifferentiableAt ℝ T z := by
    have h₁ := (C.harmonic j i).chart.smooth.contMDiffAt
      (isOpen_ball.mem_nhds (ball_subset_ball ha (hb hz).1.2))
    have h₂ := (C.smooth_inverse j).contMDiffAt (e.open_target.mem_nhds (hi z hz).2)
    exact (contMDiffAt_iff_contDiffAt.mp ((h₂.comp _ (hi z hz).1).comp _ h₁)).differentiableAt
      (by simp)
  have hinj := DifferentialGeometry.Coordinates.injOn_of_fderiv_near_id (convex_closedBall x R)
    (by norm_num : (1/2 : ℝ) < 1) hdif (fun z hz => by
      simpa only [dist_eq_norm] using (hDi z hz).le)
  refine ⟨fun z hz w hw hh => hinj hz hw (congrArg e.symm hh), ?_⟩
  rintro y ⟨u, hu, rfl⟩
  have hu' : u ∈ closedBall x (R - R/2) := by rwa [show R-R/2=R/2 by ring]
  obtain ⟨z, hz, hzu⟩ := closedBall_subset_image_of_close_id x hR T
    (fun z hz => (hdif z hz).continuousAt.continuousWithinAt)
    (fun z hz => by rw [dist_comm]; exact (hvi z hz).le) hu'
  exact ⟨_, ⟨z, hz, rfl⟩, (e.right_inv (hi z hz).2).symm.trans (congrArg e hzu)⟩

end DifferentialGeometry.HarmonicRadius
