/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.ConeBallMaps

/-! Based compact-ball maps from local relations and pointed convergence. -/

noncomputable section

open Set Filter GromovHausdorff
open scoped NNReal Topology

namespace Metric

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {x : X} {y : Y} {S R δ : ℝ}

/-- Radial trimming in the source produces a genuine based map into the exact target ball. -/
theorem BallCorrespondence.exists_based_ballMap (C : BallCorrespondence x y S δ)
    (hR : 0 ≤ R) (hRS : R ≤ S) (hδ : δ ≤ R) (hRδ : R + δ ≤ S)
    (hseg : ∀ a : X, ∃ γ : Path x a, ∀ s t, dist (γ s) (γ t) = dist s t * dist x a) :
    ∃ f : closedBall x R → closedBall y R, IsBasedBallApproximation hR f (5 * δ) := by
  classical
  choose F hF using fun a : closedBall x S => C.cover_left a a.property
  let f (a : closedBall x S) := if a.val = x then y else F a
  have hf (a : closedBall x S) : C.rel a (f a) := by
    by_cases ha : a.val = x
    · simpa only [f, ite_eq_left ha, ha] using C.center
    · simpa only [f, ite_eq_right ha] using hF a
  have h₀ : f ⟨x, mem_closedBall_self (hR.trans hRS)⟩ = y := by simp [f]
  have hd (a b : closedBall x S) : |dist (f a) (f b) - dist a b| ≤ δ := by
    rw [abs_sub_comm]; exact C.distortion (hf a) (hf b)
  have hn (z : Y) (hz : z ∈ closedBall y R) : ∃ a, dist (f a) z ≤ δ := by
    obtain ⟨w, hw⟩ := C.cover_right z (hz.trans hRS)
    have hh := (abs_le.mp (C.distortion hw C.center)).2
    have hrad : dist z y ≤ R := hz
    let a : closedBall x S := ⟨w, by change dist w x ≤ S; linarith⟩
    have he := (abs_le.mp (C.distortion (hf a) hw)).1
    change -δ ≤ dist w w - dist (f a) z at he
    rw [dist_self] at he
    exact ⟨a, by linarith⟩
  obtain ⟨g, hg, hgd, hgn⟩ := exists_closedBall_approximation_of_source_radial_geodesics
    x y hR hRS hδ hseg f h₀ hd hn
  have hnon : 0 ≤ δ := (abs_nonneg _).trans (C.distortion C.center C.center)
  refine ⟨g, ⟨?_, fun a b => (hgd a b).trans (by linarith), fun z => ?_⟩⟩
  · rw [hg, dist_self]; positivity
  · obtain ⟨a, ha⟩ := hgn z
    exact ⟨a, ha.trans (by linarith)⟩

/-- Pointed GH convergence gives based correspondences covering both exact closed balls at every
fixed radius. The relation is allowed to extend slightly beyond the balls. -/
theorem TendstoPointedGromovHausdorff.eventually_ballCorrespondence {A : ℕ → Type*}
    [∀ i, MetricSpace (A i)] {o : ∀ i, A i} {q : Y} (h : TendstoPointedGromovHausdorff A o q)
    {R η : ℝ} (hR : 0 ≤ R) (hη : 0 < η) :
    ∀ᶠ i in atTop, Nonempty (BallCorrespondence (o i) q R η) := by
  let t := min (η / 5) (1 / 4)
  have ht : 0 < t := lt_min (by positivity) (by norm_num)
  have h₁ : t ≤ η / 5 := min_le_left _ _
  have h₂ : t ≤ 1 / 4 := min_le_right _ _
  filter_upwards [h (R + 1) (by linarith) t ht] with i hi
  obtain ⟨f, hf, hd, hn⟩ := hi
  let S (x : A i) (y : Y) := ∃ hx : x ∈ ball (o i) (R + 1), f ⟨x, hx⟩ = y
  have hc : S (o i) q := ⟨_, hf⟩
  let C := BallCorrespondence.ofDense (R := R) ht.le S
    (q := o i) (p := q) ⟨o i, q, hc, (dist_self _).le.trans ht.le, (dist_self _).le.trans ht.le⟩
    (by rintro x a y b ⟨hx, rfl⟩ ⟨hy, rfl⟩; rw [abs_sub_comm]; exact hd ⟨x, hx⟩ ⟨y, hy⟩)
    (by
      intro x hx
      have hm : x ∈ ball (o i) (R + 1) := (show dist x (o i) ≤ R from hx).trans_lt (by linarith)
      exact ⟨x, _, ⟨hm, rfl⟩, (dist_self _).le.trans ht.le⟩)
    (by
      intro y hy
      have hm : y ∈ ball q (R + 1 - t) := (show dist y q ≤ R from hy).trans_lt (by linarith)
      obtain ⟨x, hx⟩ := hn y hm
      exact ⟨x.val, f x, ⟨x.property, rfl⟩, (dist_comm y (f x)).trans_le hx⟩)
  exact ⟨C.weaken le_rfl (by linarith)⟩

end Metric
