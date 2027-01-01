/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The two limits in the curvature argument

The maps to the interval and the screw formula are supplied by geometry.
The metric estimate uses a common target and does not assert convergence of jets.
-/

namespace RicciFlow.ScrewLimits

/-- Two onto maps with small distance errors give a correspondence over the common target. -/
theorem common_target {X Y I : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace I]
    (f : X → I) (g : Y → I) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (a b : ℝ) (hx : ∀ x x', |dist x x' - dist (f x) (f x')| ≤ a)
    (hy : ∀ y y', |dist y y' - dist (g y) (g y')| ≤ b) :
    (∀ x, ∃ y, f x = g y) ∧ (∀ y, ∃ x, f x = g y) ∧
      ∀ x x' y y', f x = g y → f x' = g y' →
        |dist x x' - dist y y'| ≤ a + b := by
  refine ⟨fun x => ?_, fun y => hf (g y), ?_⟩
  · obtain ⟨y, h⟩ := hg (f x)
    exact ⟨y, h.symm⟩
  · intro x x' y y' h h'
    have h₁ := hx x x'
    rw [h, h'] at h₁
    have h₂ := hy y y'
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> linarith

/-- A real number is within half a mesh of an integral multiple of a positive spacing. -/
theorem nearest_multiple (x δ : ℝ) (hδ : 0 < δ) :
    ∃ m : ℤ, |x - m * δ| ≤ δ / 2 := by
  refine ⟨round (x / δ), ?_⟩
  have h := mul_le_mul_of_nonneg_right (abs_sub_round (x / δ)) hδ.le
  rw [← abs_of_pos hδ, ← abs_mul] at h
  rw [abs_of_pos hδ, sub_mul, div_mul_cancel₀ _ hδ.ne'] at h
  linarith

/-- Choose one power controlling both height and angle, with an explicit angular winding. -/
theorem simultaneous_return (a θ c δ : ℝ) (hc : 0 < c) (hδ : 0 < δ) :
    ∃ j m : ℤ, |a - j * δ| ≤ Real.pi / c + δ / 2 ∧
      |c * (j * δ) - (θ + m * (2 * Real.pi))| ≤ c * δ / 2 := by
  obtain ⟨m, hm⟩ := nearest_multiple (c * a - θ) (2 * Real.pi) (by positivity)
  let b := (θ + m * (2 * Real.pi)) / c
  have hb : c * b = θ + m * (2 * Real.pi) := mul_div_cancel₀ _ hc.ne'
  obtain ⟨j, hj⟩ := nearest_multiple b δ hδ
  refine ⟨j, m, ?_, ?_⟩
  · have h : |a - b| ≤ Real.pi / c := by
      apply (le_div_iff₀ hc).2
      rw [← abs_of_pos hc, ← abs_mul, sub_mul, mul_comm b, hb]
      rw [abs_le] at hm ⊢
      constructor <;> linarith
    exact (abs_sub_le a b (j * δ)).trans (add_le_add h hj)
  · rw [← hb, ← mul_sub, abs_mul, abs_of_pos hc, abs_sub_comm]
    exact (mul_le_mul_of_nonneg_left hj hc.le).trans_eq (by ring)

/-- A multiplicative arc of elements squaring to one is trivial without continuity. -/
theorem half_turn_arc {G : Type*} [Monoid G] (g : ℝ → G)
    (h : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s + t ≤ 1 → g (s + t) = g s * g t)
    (h₂ : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ^ 2 = 1) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, g t = 1 := by
  rintro t ⟨ht, ht'⟩
  have hl : 0 ≤ t / 2 := by linarith
  have eq := h (t / 2) (t / 2) hl hl (by linarith)
  rw [add_halves, ← pow_two] at eq
  exact eq.trans (h₂ _ ⟨hl, by linarith⟩)

/-- Bound the ordered product of a normalized Jacobi matrix and an inverse at another radius. -/
theorem jacobi_product {E : Type*} [NormedRing E] (U V W : E) (d : ℝ)
    (hU : ‖U - 1‖ ≤ d / 5) (hV : ‖V - 1‖ ≤ d / 5)
    (hW : ‖W‖ ≤ 5 / 4) (hVW : V * W = 1) :
    ‖U * W - 1‖ ≤ d / 2 := by
  have hd : 0 ≤ d := by linarith [norm_nonneg (U - 1)]
  have huv : ‖U - V‖ ≤ 2 * d / 5 := by
    have h := norm_sub_le_norm_sub_add_norm_sub U 1 V
    rw [norm_sub_rev (1 : E) V] at h
    linarith
  have he : U * W - 1 = (U - V) * W := by rw [sub_mul, hVW]
  rw [he]
  apply (norm_mul_le _ _).trans
  apply (mul_le_mul huv hW (norm_nonneg _) (by positivity)).trans
  exact le_of_eq (by ring)

end RicciFlow.ScrewLimits
