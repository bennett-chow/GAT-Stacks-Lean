/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.LevelContactTrace
import DifferentialGeometry.Geometry.Metric.Distance.Ball

/-!
# Compactness of the inward side of a weighted mean-convex level

The frontier of the chosen side lies in a compact regular level. A metric
ball about any interior point with radius its distance from the level is
connected, so every point of this ball remains on the inward side. A nearest
point on the level is therefore an oriented contact point for the Calabi
upper support. The two drift comparisons bound the radius uniformly.
-/

open Bundle Set Manifold Filter Metric
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian.Exponential

noncomputable section
namespace BryantBlueprint.SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [MetricSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [SigmaCompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M ↦ TangentSpace I₄ x)] [IsRiemannianManifold I₄ M]
  [CompleteSpace M] [IsContinuousRiemannianBundle (Euc 4) (fun x : M ↦ TangentSpace I₄ x)]

/-- A uniform positive excess of weighted mean curvature over the Hamilton
speed forces a compact inward side. The compact level need only describe the
frontier of this side, and the potential inequality is local at the frontier. -/
theorem isCompact_closure_of_weighted_inward_side [ProperSpace M] (g : SmoothRiemannianMetric I₄ M)
    (hg : IsMetricNorm (I := I₄) (M := M) g) (f : C^∞⟮I₄, M; ℝ⟯)
    (hsol : gradientRicciSoliton g (-f) 0) {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ)
    (hE : ∀ x, hamiltonEnergy g f x = B ^ 2) (hR : ∀ x, 0 ≤ metricScalarAt g x)
    {K U : Set M} (hK : IsCompact K) (hne : K.Nonempty) (hU : IsOpen U)
    (hfront : frontier U ⊆ K) (hin : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, y ∈ U → f y < f x)
    (hgap : ∀ x ∈ K, ∃ (v : ℝ) (n : TangentSpace I₄ x), 0 < v ∧ g.inner x n n = 1 ∧
      gradientFun g f x = v • n ∧
      δ ≤ (laplacian (LeviCivita g) g f x - hessFun g f x n n) / v + v - B) :
    IsCompact (closure U) := by
  by_contra h
  obtain ⟨O, hO, hfar⟩ := Geometry.Topology.exists_infDist_gt_of_not_isCompact_closure
    hK hne h (6 / δ)
  have hr : 0 < infDist O K := (div_pos (by norm_num : (0 : ℝ) < 6) hδ).trans hfar
  obtain ⟨x, hx, hd⟩ := hK.exists_infDist_eq_dist hne O
  have hr' := hd ▸ hr
  have hball : IsPreconnected (ball O (infDist O K)) := by
    have hballEq : riemannianBallOf g O (infDist O K) = ball O (infDist O K) := by
      ext y
      change riemannianEDistOf g O y < ENNReal.ofReal _ ↔ dist y O < _
      rw [riemannianEDistOf_eq_riemannianEDist g hg, ← IsRiemannianManifold.out (I := I₄),
        edist_dist, ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg, dist_comm]
    rw [← hballEq]
    exact (isPathConnected_riemannianBallOf g O hr).isConnected.isPreconnected
  have hsub : ball O (infDist O K) ⊆ U := by
    apply hball.subset_of_closure_inter_subset hU ⟨O, mem_ball_self hr, hO⟩
    rintro y ⟨hy, hb⟩
    by_contra hout
    have hf : y ∈ frontier U := by
      rw [frontier, hU.interior_eq]
      exact ⟨hy, hout⟩
    have hle := infDist_le_dist_of_mem (x := O) (hfront hf)
    exact (not_lt_of_ge hle) (by simpa only [mem_ball, dist_comm y O] using hb)
  have hdist (y : M) : (riemannianEDist I₄ O y).toReal = dist O y := by
    rw [← IsRiemannianManifold.out (I := I₄), edist_dist, ENNReal.toReal_ofReal dist_nonneg]
  have hfin : riemannianEDist I₄ O x ≠ ⊤ := by
    rw [← IsRiemannianManifold.out (I := I₄)]
    exact edist_ne_top O x
  obtain ⟨r, hreg, hrx, hup, hunit, hrad, hcomp⟩ :=
    exists_steady_distance_upper_support g hg f hsol hB hE hR (dist_pos.mp hr') hfin
  rw [hdist, ← hd] at hrx hcomp
  have hc : ∀ᶠ y in 𝓝 x, f x ≤ f y → r x ≤ r y := by
    filter_upwards [hup, hin x hx] with y hle hin' hf
    rw [hrx]
    by_contra! hlt
    rw [hdist] at hle
    have hm : y ∈ ball O (infDist O K) := by
      simpa only [mem_ball, dist_comm y O] using hle.trans_lt hlt
    exact hf.not_gt (hin' (hsub hm))
  obtain ⟨v, n, hv, hn, hf, hgap'⟩ := hgap x hx
  let R : C^∞⟮I₄, M; ℝ⟯ := ⟨r, hreg⟩
  have hlow := drift_laplacian_ge_at_superlevel_contact g f R x n hv hn hf hunit hrad hc
  change _ ≤ laplacian (LeviCivita g) g r x + g.inner x (gradFun g f x) (gradientFun g r x) at hlow
  have hbound : δ ≤ 6 / infDist O K := by linarith [hlow.trans hcomp]
  exact (not_lt_of_ge ((le_div_iff₀ hr).mp hbound))
    (by simpa only [mul_comm δ] using (div_lt_iff₀ hδ).mp hfar)

end BryantBlueprint.SphericalEnd
