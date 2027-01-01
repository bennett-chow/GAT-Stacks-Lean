/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Weighted rigidity and models for the Ricci soliton course

The manifold integrations by parts are proved in the text. The vanishing
lemma below takes a family of integral inequalities and works without
assuming integrability of the limiting function.
-/
namespace RicciFlow.Geometry.SolitonRigidity

open MeasureTheory Filter
open scoped Topology

/-- The quartic in the equation for Ricci divided by scalar curvature.
The sectional curvatures a,b,c face the three Ricci eigenvectors. -/
-- BEGIN READER curvature_squares
theorem curvature_squares (a b c : ℝ) :
    let x := b + c
    let y := c + a
    let z := a + b
    (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 -
      (x + y + z) * (2 * (a * y * z + b * z * x + c * x * y)) =
    2 * ((a * (b - c)) ^ 2 + (b * (c - a)) ^ 2 + (c * (a - b)) ^ 2) := by
  dsimp
  ring
-- END READER curvature_squares

/-- The zero set consists of the diagonal and three axes, including their common origin. -/
-- BEGIN READER zero_set
theorem zero_set (a b c : ℝ) :
    (a * (b - c)) ^ 2 + (b * (c - a)) ^ 2 + (c * (a - b)) ^ 2 = 0 ↔
    (a = b ∧ b = c) ∨ (b = 0 ∧ c = 0) ∨ (a = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 0) := by
  constructor
  · intro h
    have ha : (a * (b - c)) ^ 2 = 0 := by
      nlinarith [sq_nonneg (b * (c - a)), sq_nonneg (c * (a - b))]
    have hb : (b * (c - a)) ^ 2 = 0 := by
      nlinarith [sq_nonneg (c * (a - b))]
    have hc : (c * (a - b)) ^ 2 = 0 := by linarith
    simp only [sq_eq_zero_iff, mul_eq_zero, sub_eq_zero] at ha hb hc
    grind
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
-- END READER zero_set

/-- The product terms in the weighted divergence cancel before division by the scalar. -/
-- BEGIN READER ratio_reaction
theorem ratio_reaction {R l r v A B : ℝ} (hR : 0 < R)
    (hscalar : A = 2 * l * R - 2 * r) (hric : B = 2 * l * r - 2 * v) :
    B - r * A / R = 2 * (r ^ 2 - R * v) / R := by
  rw [hscalar, hric]
  field_simp
  ring
-- END READER ratio_reaction

/-- Increasing localized defects vanish everywhere if the boundary norms
tend to zero. Only the localized functions must be integrable. -/
-- BEGIN READER cutoff_rigidity
theorem cutoff_rigidity {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    {μ : Measure X} [Measure.IsOpenPosMeasure μ]
    {q : ℕ → X → ℝ} {F : X → ℝ} {D E : ℕ → ℝ}
    (hc : ∀ i, Continuous (q i)) (hi : ∀ i, Integrable (q i) μ)
    (hn : ∀ i, 0 ≤ q i) (hm : Monotone q)
    (hcover : ∀ x, ∃ i, q i x = F x)
    (hest : ∀ i, (∫ x, q i x ∂μ) + E i ^ 2 ≤ 4 * D i * E i)
    (hd : Tendsto D atTop (𝓝 0)) :
    ∀ x, F x = 0 := by
  intro x
  obtain ⟨i, hi'⟩ := hcover x
  rw [← hi']
  by_contra h
  have hp := integral_pos_of_integrable_nonneg_nonzero (hc i) (hi i) (hn i) h
  have hlim : Tendsto (fun j => 4 * D j ^ 2) atTop (𝓝 0) := by
    simpa using (hd.pow 2).const_mul 4
  obtain ⟨j, hij, hj⟩ := ((eventually_ge_atTop i).and
    (hlim.eventually (gt_mem_nhds hp))).exists
  have hle := integral_mono (hi i) (hi j) (hm hij)
  have hbound : (∫ x, q j x ∂μ) ≤ 4 * D j ^ 2 := by
    nlinarith [sq_nonneg (E j - 2 * D j), hest j]
  exact (not_lt_of_ge (hle.trans hbound)) hj
-- END READER cutoff_rigidity

/-- Completing the gradient square in the ground state transform.
G is the squared norm after conjugating, U the squared test function,
B the cross term and L the ordinary Laplacian of the potential. -/
-- BEGIN READER ground_state
theorem ground_state {n f R L V G U B E : ℝ} (ht : L = n / 2 - R) (hf : V = f - R)
    (he : E = G + B + V * U / 4) :
    E - (B + L * U / 2) = G + (f + R - n) * U / 4 := by
  rw [he, ht, hf]
  ring
-- END READER ground_state

/-- The height of a translated Gaussian, expressed relative to the centered measure. -/
-- BEGIN READER translated_gaussian
theorem translated_gaussian (x a : ℝ) :
    (Real.exp (a * x / 4 - a ^ 2 / 8)) ^ 2 * Real.exp (-(x ^ 2) / 4) =
      Real.exp (-((x - a) ^ 2) / 4) := by
  rw [sq, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring
-- END READER translated_gaussian

/-- At a normalized upper pole the outward speed at depth t is explicit. -/
-- BEGIN READER expander_speed
theorem expander_speed {K t : ℝ} (hk : -1 ≤ K) (ht : 0 < t) :
    0 < 2 * (t + K * (1 - Real.exp (-t))) := by
  have he := Real.add_one_lt_exp (show -t ≠ 0 by linarith)
  have he' : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  nlinarith [mul_nonneg (show 0 ≤ K + 1 by linarith) (sub_nonneg.mpr he'.le)]
-- END READER expander_speed

end RicciFlow.Geometry.SolitonRigidity
