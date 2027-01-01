/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.RelaxedSlopeBlend
import RicciFlow.Analysis.Sobolev.MinimalRelaxedSlope
import RicciFlow.MeasureTheory.Function.LipschitzWeightApproximation

/-!
# Pointwise minimality of the canonical relaxed slope

On a proper metric Borel space, the actual relaxed slopes of a fixed L2 class
are stable under measurable convex blending and lattice minimum. Approximate
measurable weights using the finite measure weighted by the squared difference
of the slopes. Uniqueness of the norm minimizer then gives pointwise minimality
in the actual almost-everywhere L2 order. No finite total volume is required.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [ProperSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X]

/-- Measurable spatial blending preserves actual relaxed slopes of the same function. -/
theorem IsRelaxedSlope.measurable_blend {μ : Measure X} {u G H : Lp ℝ 2 μ}
    (hG : IsRelaxedSlope μ u G) (hH : IsRelaxedSlope μ u H)
    {θ : X → ℝ} (hθ : Measurable θ) (h01 : ∀ x, θ x ∈ Icc (0 : ℝ) 1) :
    IsRelaxedSlope μ u
      (((Lp.memLp (G - H)).unitInterval_mul hθ h01).toLp
        (fun x => θ x * (G - H) x) + H) := by
  obtain ⟨χ, L, hL, hχ01, hlim⟩ := exists_lipschitz_weight_mulL2_tendsto (G - H) hθ h01
  have he (n : ℕ) : (χ n).mulL2 μ (G - H) + H =
      (χ n).mulL2 μ G + (1 - χ n).mulL2 μ H := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add ((χ n).mulL2 μ (G - H)) H,
      Lp.coeFn_add ((χ n).mulL2 μ G) ((1 - χ n).mulL2 μ H),
      (χ n).coeFn_mulL2 μ (G - H), (χ n).coeFn_mulL2 μ G,
      (1 - χ n).coeFn_mulL2 μ H, Lp.coeFn_sub G H] with x ha hb hc hd he hf
    simp only [ha, hb, Pi.add_apply, hc, hd, he, hf, Pi.sub_apply,
      BoundedContinuousFunction.coe_sub, BoundedContinuousFunction.coe_one, Pi.one_apply]
    ring
  apply (isClosed_relaxedSlopes μ u).mem_of_tendsto (hlim.add_const H)
  apply Eventually.of_forall
  intro n
  change IsRelaxedSlope μ u ((χ n).mulL2 μ (G - H) + H)
  rw [he]
  exact hG.blend hH (χ n) (hL n) (hχ01 n)

/-- The pointwise minimum of two relaxed slopes is again a relaxed slope. -/
theorem IsRelaxedSlope.inf {μ : Measure X} {u G H : Lp ℝ 2 μ}
    (hG : IsRelaxedSlope μ u G) (hH : IsRelaxedSlope μ u H) :
    IsRelaxedSlope μ u (G ⊓ H) := by
  classical
  let s : Set X := {x | G x ≤ H x}
  have hs : MeasurableSet s := measurableSet_le (Lp.stronglyMeasurable G).measurable
    (Lp.stronglyMeasurable H).measurable
  let θ : X → ℝ := s.indicator (fun _ => 1)
  have hθ : Measurable θ := measurable_const.indicator hs
  have h01 (x : X) : θ x ∈ Icc (0 : ℝ) 1 := by
    by_cases hx : x ∈ s
    · simp [θ, hx]
    · simp [θ, hx]
  have hh := hG.measurable_blend hH hθ h01
  have he : (((Lp.memLp (G - H)).unitInterval_mul hθ h01).toLp
      (fun x => θ x * (G - H) x) + H) = G ⊓ H := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add
      (((Lp.memLp (G - H)).unitInterval_mul hθ h01).toLp
        (fun x => θ x * (G - H) x)) H,
      ((Lp.memLp (G - H)).unitInterval_mul hθ h01).coeFn_toLp,
      Lp.coeFn_sub G H, Lp.coeFn_inf G H] with x ha hb hc hd
    simp only [ha, Pi.add_apply, hb, hc, Pi.sub_apply, hd, Pi.inf_apply]
    by_cases hx : G x ≤ H x
    · simp only [θ, Set.indicator_of_mem (show x ∈ s from hx), one_mul, inf_eq_left.mpr hx]
      ring
    · simp only [θ, Set.indicator_of_notMem (show x ∉ s from hx), zero_mul, zero_add,
        inf_eq_right.mpr (le_of_not_ge hx)]
  rwa [he] at hh

/-- The canonical norm-minimal relaxed slope is also almost-everywhere minimal. -/
theorem minimalRelaxedSlope_le {μ : Measure X} (u : Lp ℝ 2 μ)
    (hu : cheegerEnergy μ u ≠ ∞) {H : Lp ℝ 2 μ} (hH : IsRelaxedSlope μ u H) :
    minimalRelaxedSlope u hu ≤ H := by
  let G := minimalRelaxedSlope u hu
  have hG := (minimalRelaxedSlope_spec u hu).1
  have hmin := hG.inf hH
  have h0 : 0 ≤ G ⊓ H := le_inf hG.nonneg hH.nonneg
  have hn : ‖G ⊓ H‖ ≤ ‖G‖ := norm_le_norm_of_abs_le_abs
    (by rw [abs_of_nonneg h0, abs_of_nonneg hG.nonneg]; exact inf_le_left)
  have hn' : ‖G‖ ≤ ‖G ⊓ H‖ := minimalRelaxedSlope_norm_le u hu hmin
  have hnEq : ‖G ⊓ H‖ = ‖G‖ := le_antisymm hn hn'
  have henergy : cheegerEnergy μ u = (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (‖G ⊓ H‖ ^ 2) := by
    rw [hnEq]
    exact (minimalRelaxedSlope_spec u hu).2
  have he : G ⊓ H = G := hmin.eq_of_energy_eq hG henergy
    (minimalRelaxedSlope_spec u hu).2
  exact inf_eq_left.mp he

end MeasureTheory
