/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.ApproximateDilations
import RicciFlow.CheegerNaber2015.Stratification.BasedConeBalls

/-! Placing approximate radial pairs and their test points in common pointed correspondences. -/

noncomputable section
open Set Filter
open scoped Topology
namespace Metric

/-- An approximate dilation centered near z passes to a uniformly bounded candidate in the
target, with one correspondence available both for the endpoints and for every interior test. -/
theorem exists_related_dilation_pair {M : ℕ → Type*} [∀ i, MetricSpace (M i)] {o : ∀ i, M i}
    {Y : Type*} [MetricSpace Y] {p : Y} (h : TendstoPointedGromovHausdorff M o p)
    (H : HasApproximateDilations o) (z : Y) {c R ε : ℝ} (hc : 0 < c)
    (hR : dist z p + 2 ≤ R) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    let T := R + c * (R + 2) + 2
    ∃ (i : ℕ) (C : BallCorrespondence (o i) p T ε) (u x w : M i) (b : Y),
      C.rel u z ∧ C.rel w b ∧ dist x u < ε ∧ dist b p ≤ c * (dist z p + 2) + 1 ∧
      ∀ y ∈ ball (o i) R, |radialDilationError (o i) c x w y| ≤ ε := by
  intro T
  have hRpos : 0 < R := by linarith [dist_nonneg (x := z) (y := p)]
  have hRT : R ≤ T := by dsimp [T]; linarith [mul_nonneg hc.le (show 0 ≤ R + 2 by linarith)]
  obtain ⟨i, ⟨C⟩, hd⟩ := ((h.eventually_ballCorrespondence (le_trans hRpos.le hRT) hε).and
    (H c hc R hRpos ε hε)).exists
  obtain ⟨u, hu⟩ := C.cover_right z (show dist z p ≤ T by linarith)
  have hdu := (abs_le.mp (C.distortion hu C.center)).2
  have hzu : dist u (o i) < R := by linarith
  obtain ⟨x, w, hx, hw, hall⟩ := hd u hzu
  have hxo : dist x (o i) ≤ dist z p + 2 := by linarith [dist_triangle x u (o i)]
  have hwo : dist w (o i) ≤ c * (dist z p + 2) := by
    rw [dist_comm, hw, dist_comm (o i) x]
    exact mul_le_mul_of_nonneg_left hxo hc.le
  obtain ⟨b, hb⟩ := C.cover_left w (show dist w (o i) ≤ T by
    dsimp [T]; nlinarith [mul_le_mul_of_nonneg_left hR hc.le])
  have hdb := (abs_le.mp (C.distortion hb C.center)).1
  exact ⟨i, C, u, x, w, b, hu, hb, hx, by linarith, hall⟩

/-- A fixed target point has related source representatives eventually on each expanding ball. -/
theorem exists_test_representatives {A : ℕ → Type*} [∀ j, MetricSpace (A j)] {q : ∀ j, A j}
    {Y : Type*} [MetricSpace Y] {p : Y} {R T ε : ℕ → ℝ}
    (hR : Tendsto R atTop atTop) (hRT : ∀ j, R j ≤ T j) (hε : ∀ j, ε j ≤ 1)
    (C : ∀ j, BallCorrespondence (q j) p (T j) (ε j)) (y : Y) :
    ∃ v : ∀ j, A j, ∀ᶠ j in atTop, (C j).rel (v j) y ∧ v j ∈ ball (q j) (R j) := by
  classical
  let v := fun j => if hy : y ∈ closedBall p (T j) then ((C j).cover_right y hy).choose else q j
  refine ⟨v, ?_⟩
  filter_upwards [hR.eventually_ge_atTop (dist y p + 2)] with j hj
  have hy : y ∈ closedBall p (T j) := show dist y p ≤ T j by linarith [hRT j]
  have hrel : (C j).rel (v j) y := by
    simpa only [v, dite_eq_left hy] using ((C j).cover_right y hy).choose_spec
  have hl := (abs_le.mp ((C j).distortion hrel (C j).center)).2
  exact ⟨hrel, show dist (v j) (q j) < R j by linarith [hε j]⟩

end Metric
