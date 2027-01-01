/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.CorrespondenceBalls
import RicciFlow.CheegerNaber2015.Stratification.ModelClosure

/-! Transfer of finite-scale quantitative stratum membership through a pointed correspondence. -/
noncomputable section
open Set
open scoped NNReal
universe u
namespace Metric

/-- A point bad at all scales in [r,1] gives a source representative bad throughout the
same interval, at half the tolerance. The comparison is uniform over the scale parameter. -/
theorem BallCorrespondence.mem_source_quantitativeStratum {A X : Type u}
    [MetricSpace A] [ProperSpace A] [MetricSpace X] [ProperSpace X] {o : A} {p : X}
    {r : ℝ≥0} {δ ε : ℝ} (hε : 0 < ε) (hδr : δ ≤ r) (hδ₁ : δ ≤ 1 / 4)
    (hδε : 13 * δ / 2 ≤ ε * (r : ℝ) / 2) (C : BallCorrespondence o p 4 δ)
    (hseg : ∀ a b : A, ∃ γ : Path a b, ∀ s t, dist (γ s) (γ t) = dist s t * dist a b)
    {k : ℕ} {x : A} {y : X} (hxy : C.rel x y) (hy : y ∈ closedBall p (1 / 2 : ℝ))
    (hs : y ∈ quantitativeStratum k ε r X) : x ∈ quantitativeStratum k (ε / 2) r A ∩ ball o 1 := by
  have hyo : dist y p ≤ 1 / 2 := hy
  have hxo := (abs_le.mp (C.distortion hxy C.center)).2
  refine ⟨?_, show dist x o < 1 by linarith⟩
  intro s hsr hsym
  obtain ⟨Z, mZ, cZ, hz⟩ := hsym
  apply hs s hsr
  let D := C.recenter hxy (show 2 + dist x o ≤ 4 by linarith) (show 2 + dist y p ≤ 4 by linarith)
  have hrs : (r : ℝ) ≤ s := hsr.1
  have hs₁ : (s : ℝ) ≤ 1 := hsr.2
  have HG := D.ghDistClosedBalls_le s (by linarith) (hδr.trans hrs) (by linarith) (hseg x)
  refine ⟨Z, mZ, cZ, ?_⟩
  have ht := ghDistClosedBalls_triangle y x (SplitCone.vertex : SplitCone (k + 1) Z) s
  rw [ghDistClosedBalls_comm y x] at ht
  obtain h := mul_le_mul_of_nonneg_left hrs hε.le
  linarith

end Metric
