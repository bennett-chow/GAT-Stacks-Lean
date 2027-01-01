/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeLongitudinalSelection

/-! # Lifting projected segments by finite comparison -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace DifferentialGeometry.PDE.RicciFlow

/-- A segment lifts with the finite distortion constant. The image has
unit speed and the length parameter is still the projected distance. -/
def nativeSegmentLiftContract {X Q : Type*} [MetricSpace X] [MetricSpace Q]
    (p : X → Q) : Prop :=
  ∀ C : ℝ, Function.Surjective p → Function.Injective p →
    (∀ x y, dist x y ≤ C * dist (p x) (p y)) →
    (∀ x y : Q, ∃ γ : ℝ → Q,
      LipschitzWith 1 γ ∧ γ 0 = x ∧ γ (dist x y) = y ∧
      ∀ s ∈ Icc (0 : ℝ) (dist x y), ∀ t ∈ Icc (0 : ℝ) (dist x y),
        dist (γ s) (γ t) = |s - t|) →
    ∀ x y : X, let l := dist (p x) (p y)
      ∃ γ : ℝ → X, LipschitzWith C.toNNReal γ ∧ γ 0 = x ∧ γ l = y ∧
        ∀ s ∈ Icc 0 l, ∀ t ∈ Icc 0 l, dist (p (γ s)) (p (γ t)) = |s - t|

/-- Lift all times at once. Injectivity fixes the endpoints, even at
zero length, and finite comparison gives the global Lipschitz bound. -/
theorem native_segment_lift {X Q : Type*} [MetricSpace X] [MetricSpace Q]
    (p : X → Q) : nativeSegmentLiftContract p := by
  intro C hs hi hd hgeo x y l
  obtain ⟨g, hL, h0, hl, hg⟩ := hgeo (p x) (p y)
  choose γ hγ using fun t => hs (g t)
  refine ⟨γ, ?_, hi ((hγ 0).trans h0), hi ((hγ l).trans hl), ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro s t
    have h := hd (γ s) (γ t)
    rw [hγ s, hγ t] at h
    have hst := hL.dist_le_mul s t
    rw [NNReal.coe_one, one_mul] at hst
    exact h.trans (mul_le_mul (Real.le_coe_toNNReal _) hst dist_nonneg (by positivity))
  · intro s hs' t ht
    rw [hγ s, hγ t]
    exact hg s hs' t ht

end DifferentialGeometry.PDE.RicciFlow
end
