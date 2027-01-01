/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularConvergence.EuclideanCover.Alignment

/-! A fixed marked source chart covers a genuine neighborhood in the Euclidean target. -/
noncomputable section
open Manifold Metric Filter Set
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.HarmonicRadius
universe u
local notation:max "Euc" d:arg => EuclideanSpace ℝ (Fin d)
variable {n : ℕ} {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
variable {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)} {p c : ∀ i, M i}
  {φ : ∀ i, OpenPartialHomeomorph (Euc n) (M i)} {r : ℝ} {y : Euc n}
  {e : OpenPartialHomeomorph (Euc n) (Euc n)}
  (W : TwoBallComparisons g p) (hr : 0 < r)
  (h : ∀ i, IsEllipticChart (g i) (1 / 2) 2 (c i) r (φ i))
  (hc : ∀ i, (riemannianEDistOf (g i) (c i) (p i)).toReal ≤ 3 / 2)
  (he : ∀ i, dist (W.map i (c i)) y ≤ 2 * W.error i)
  (A : IsAlignedTwoBallChart g φ W.map r e)

include h hr hc he in
theorem TwoBallComparisons.eventually_mem_source_disk :
    ∀ᶠ i in atTop, ∀ x, (riemannianEDistOf (g i) x (p i)).toReal ≤ 2 →
      dist (W.map i x) y < r / 4096 → x ∈ φ i '' ball 0 (r / 1024) := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  filter_upwards [W.error_zero.eventually_lt_const (show 0 < r / 16384 by positivity)]
    with i hi x hx hxy
  have hd := (abs_le.mp (W.distortion i x hx (c i) ((hc i).trans (by norm_num)))).1
  have ht := dist_triangle (W.map i x) y (W.map i (c i))
  rw [dist_comm y] at ht
  have H : riemannianEDistOf (g i) (φ i 0) x < ENNReal.ofReal ((r / 1024) * (1 / 2)) := by
    rw [(h i).chart.center]
    apply (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top _ _ _)).mpr
    change dist (c i) x < _
    change -W.error i ≤ dist (W.map i x) (W.map i (c i)) - dist x (c i) at hd
    rw [dist_comm]
    linarith [he i]
  exact ((h i).chart.mem_image_and_edist_symm_of_edist_lt (h i).ellipticity 0
    (by positivity) (by simp; linarith) H).1

omit [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)] in
include h he hr A in
theorem IsAlignedTwoBallChart.center_eq : e 0 = y := by
  by_contra hn
  have hp : 0 < dist (e 0) y / 4 := by have := dist_pos.mpr hn; positivity
  obtain ⟨i, hu, hε⟩ := ((A.uniform _ hp).and (W.error_zero.eventually_lt_const hp)).exists
  have hi := hu 0 (mem_closedBall_self (by positivity))
  rw [(h i).chart.center] at hi
  linarith [dist_triangle (e 0) (W.map i (c i)) y, he i]

include h he hr hc A in
theorem IsAlignedTwoBallChart.ball_subset_image {z : Euc n} (hz : z ∈ closedBall 0 (2 : ℝ))
    (hzy : dist z y < r / 8192) : z ∈ e '' closedBall (0 : Euc n) (r / 1024) := by
  have heC := e.continuousOn.mono
    (show closedBall (0 : Euc n) (r / 1024) ⊆ e.source by
      rw [A.source_eq]; exact closedBall_subset_ball (by linarith))
  have hcl := ((isCompact_closedBall (0 : Euc n) (r / 1024)).image_of_continuousOn heC).isClosed
  rw [← hcl.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨i, hi, ha, hδ⟩ := ((W.eventually_mem_source_disk hr h hc he).and
    ((A.uniform (ε / 2) (half_pos hε)).and (W.error_zero.eventually_lt_const
      (lt_min (half_pos hε) (show 0 < r / 8192 by positivity))))).exists
  obtain ⟨x, hx, hxz⟩ := W.dense i z hz
  obtain ⟨w, hw, hwx⟩ := hi x hx (by linarith [dist_triangle (W.map i x) z y, (lt_min_iff.mp hδ).2])
  have hal := ha w (ball_subset_closedBall (ball_subset_ball (by linarith : r / 1024 ≤ r / 128) hw))
  rw [hwx] at hal
  refine ⟨e w, mem_image_of_mem e (ball_subset_closedBall hw), ?_⟩
  rw [dist_comm]
  linarith [dist_triangle (e w) (W.map i x) z, (lt_min_iff.mp hδ).1]

end DifferentialGeometry.HarmonicRadius
