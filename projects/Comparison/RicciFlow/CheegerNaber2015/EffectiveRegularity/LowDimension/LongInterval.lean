/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.EffectiveRegularity.LowDimension.LineChart

/-! Large distances in a complete one-manifold give an injective harmonic interval. -/
noncomputable section
open Set Metric Function Manifold Filter
open scoped Manifold ContDiff Topology
namespace Metric

theorem separation_of_periodic_line_cover {X : Type*} [MetricSpace X]
    {F : ℝ → X} (h : ∀ a r, 0 < r → F '' ball a r = ball (F a) r)
    (hp : ∀ u v, F u = F v → u ≠ v → Periodic F (v - u)) (a b : ℝ) {u v : ℝ}
    (he : F u = F v) (hne : u ≠ v) : 2 * dist (F a) (F b) ≤ dist u v := by
  let d := dist u v
  have hd : 0 < d := dist_pos.mpr hne
  have hper : Periodic F d := by
    unfold d
    rw [Real.dist_eq]
    rcases le_total v u with H | H
    · rw [abs_of_nonneg (sub_nonneg.mpr H)]; exact hp v u he.symm hne.symm
    · rw [abs_of_nonpos (sub_nonpos.mpr H), neg_sub]; exact hp u v he hne
  obtain ⟨t, ht, hFt⟩ := hper.exists_mem_Ico hd b (a - d / 2)
  have hdist := dist_le_of_image_ball F h a t
  rw [← hFt, Real.dist_eq] at hdist
  have hab : |a - t| ≤ d / 2 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
  linarith

theorem dist_eq_of_short_line_lifts {X : Type*} [MetricSpace X] {F : ℝ → X}
    (h : ∀ a r, 0 < r → F '' ball a r = ball (F a) r) {L : ℝ}
    (hs : ∀ u v, F u = F v → u ≠ v → L ≤ dist u v) {a b : ℝ} (hab : 2 * dist a b < L) :
    dist (F a) (F b) = dist a b := by
  obtain ⟨w, hw, hd⟩ := exists_exact_lift_of_image_ball F h a (F b)
  have hw' : w = b := by
    by_contra hn
    have := hs w b hw hn
    linarith [dist_triangle_left w b a, dist_le_of_image_ball F h a b]
  exact hd ▸ (congrArg (dist a) hw')

end Metric
namespace DifferentialGeometry
open HarmonicRadius
local notation "E₁" => EuclideanSpace ℝ (Fin 1)

theorem hasEllipticChart_of_one_dimensional_diameter {M : Type*} [TopologicalSpace M]
    [ChartedSpace E₁ M] [IsManifold (𝓡 1) ∞ M] [T2Space M]
    [T2Space (TangentBundle (𝓡 1) M)] [SigmaCompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric (𝓡 1) M) (hg : RiemannianMetricComplete g)
    (p x y : M) {r : ℝ} (hr : 0 < r) (hxy : r < (riemannianEDistOf g x y).toReal) :
    HasEllipticChart g (1 / 2) 2 p r := by
  let := Manifold.metrizableSpace (𝓡 1) M
  let := g.toPseudoMetricSpace
  let := MetricSpace.ofT0PseudoMetricSpace M
  let : NeZero (Module.finrank ℝ E₁) := ⟨by simp⟩
  obtain ⟨F, hsur, hB, hper⟩ := exists_metric_line_cover_of_complete g hg p
  obtain ⟨a, rfl⟩ := hsur p
  obtain ⟨b, rfl⟩ := hsur x
  obtain ⟨c, rfl⟩ := hsur y
  let L := 2 * dist (F b) (F c)
  have hsep (u v : ℝ) (he : F u = F v) (hne : u ≠ v) : L ≤ dist u v :=
    separation_of_periodic_line_cover hB hper b c he hne
  change r < dist (F b) (F c) at hxy
  let f (z : E₁) := z 0 + a
  have hf : Isometry f := Isometry.of_dist_eq (fun z w => by
    rw [EuclideanSpace.dist_eq]; simp [f, Real.sqrt_sq dist_nonneg])
  let G (z : closedBall (0 : E₁) r) := F (f z)
  have hLip : LipschitzWith 1 F := LipschitzWith.of_dist_le_mul (fun u v => by
    simpa using dist_le_of_image_ball F hB u v)
  have hG : Continuous G := hLip.continuous.comp (hf.continuous.comp continuous_subtype_val)
  have hI : Injective G := by
    intro z w he
    by_contra hn
    have hn' : f z ≠ f w := fun eq => hn (Subtype.ext (hf.injective eq))
    have hh := hsep (f z) (f w) he hn'
    rw [hf.dist_eq] at hh
    have H := dist_triangle_right z.val w.val 0
    dsimp only [L] at hh
    linarith [mem_closedBall.mp z.property, mem_closedBall.mp w.property]
  obtain ⟨e, hs, he⟩ := exists_manifold_chart_of_injective_closedBall_map hr.le G hG hI
  have hforward z (hz : z ∈ e.source) : e z = F (f z) := by
    rw [hs] at hz
    exact he ⟨z, ball_subset_closedBall hz⟩ hz
  have hh := isEllipticChart_of_local_euclidean_distance g hr e hs (by
    intro z hz
    let V := e.source ∩ ball z (r / 4)
    refine ⟨V, inter_mem (e.open_source.mem_nhds hz) (ball_mem_nhds z (by positivity)), ?_⟩
    intro u hu w hw
    have hh' : 2 * dist (f u) (f w) < L := by
      rw [hf.dist_eq]
      dsimp [L]
      linarith [dist_triangle_right u w z, mem_ball.mp hu.2, mem_ball.mp hw.2]
    rw [hforward _ hu.1, hforward _ hw.1]
    change edist (F (f u)) (F (f w)) = edist u w
    rw [edist_dist, edist_dist, dist_eq_of_short_line_lifts hB hsep hh', hf.dist_eq])
  have h0 : e 0 = F a := by
    have := hforward 0 (hs ▸ mem_ball_self hr)
    simpa [f] using this
  exact ⟨e, h0 ▸ hh⟩

end DifferentialGeometry
