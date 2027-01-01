/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/


import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.CylinderEstimate
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.BlockContinuity
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.TraceClock

/-! # The round four-dimensional cylinder Lichnerowicz estimate

This is the translation-invariant shrinking-cylinder estimate used in Brendle's
symmetry argument and Law's Proposition 3.4. Its constant is universal and its
Ricci coefficient depends only on the solution at the fixed reference time.
-/

noncomputable section
open Set Manifold
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Laplacian
namespace BryantLaw
private local instance : Fact (Module.finrank ℝ LinkAmbient = 3 + 1) := ⟨by simp [LinkAmbient]⟩
local notation "I₃" => 𝓡 3
local notation "P" => ModelWithCorners.prod (𝓡 3) 𝓘(ℝ)
local notation "g₃" => roundLinkMetric
local notation "PField" => Tensor0SField (I := P) (M := RoundLink × ℝ) (n := ∞)

/-- The coefficient of the nondecaying horizontal Ricci mode is half the
spherical average of the normalized horizontal trace. -/
def roundCylinderCoefficient (A₀ : PField 2) : ℝ :=
  let u := horizontalTrace (horizontalBlock A₀)
  sphericalMean ⟨u, u.contMDiff⟩ / 2

/-- On the round cylinder, every continuous, spatially smooth,
translation-invariant symmetric solution of the Lichnerowicz heat equation
with norm at most `B` at the reference time obeys the dimensional
`(1-t)^{-1/4}` estimate after subtraction of a fixed Ricci multiple.
The coefficient is independent of the time at which the estimate is evaluated. -/
theorem exists_round_cylinder_lichnerowicz_estimate :
    ∃ N ≥ 0, ∀ (A : ℝ → PField 2) (T B : ℝ) (hT : 1 / 2 ≤ T) (hT' : T < 1), 0 ≤ B →
      SolvesShrinkingCylinderLichnerowicz A (1 / 2) T →
      tensor0SFamilyContinuousOnSet (I := P) 2 (Icc (1 / 2) T) (fun t x => A t x) →
      (∀ t ∈ Icc (1 / 2) T, AxiallyInvariant (A t)) →
      (∀ x, Real.sqrt (normSq0S (roundShrinkingMetric (1 / 2) (by norm_num)) (x, 0) 2
        (A (1 / 2) (x, 0))) ≤ B) →
      |roundCylinderCoefficient (A (1 / 2))| ≤ B ∧ ∀ (x : RoundLink) (z : ℝ),
        Real.sqrt (normSq0S (roundShrinkingMetric T hT') (x, z) 2 (A T (x, z) -
          roundCylinderCoefficient (A (1 / 2)) • metricRicciAt (roundShrinkingMetric T hT') (x, z)))
          ≤ N * B * (1 - T) ^ (-1 / 4 : ℝ) := by
  obtain ⟨C, hC, htrace⟩ := exists_shrinking_trace_estimate
  refine ⟨2 * (8 * C + 8), by positivity, ?_⟩
  intro A T B hT hT' hB sol hAc inv hinit
  let H r := horizontalBlock (A r)
  let σ r := mixedBlock (A r)
  let χ r := axialBlock (A r)
  let J := Icc (1 / 2 : ℝ) T
  have hs : (1 / 2 : ℝ) ∈ J := ⟨le_rfl, hT⟩
  have hor (r) (hr : r ∈ J) := (inv r hr).horizontal
  have mix (r) (hr : r ∈ J) := (inv r hr).mixed (fun x => sol.symmetric r hr (x, 0))
  have ax (r) (hr : r ∈ J) := (inv r hr).axial
  obtain ⟨hφ, hk, hσ, hχ⟩ := cylinder_block_continuity hAc hor mix ax
  have hφ₀ (x) : |horizontalTrace (H (1 / 2)) x| ≤ 2 * B :=
    (cylinder_initial_block_bounds (hor _ hs) (mix _ hs) (ax _ hs) x 0 (sol.symmetric _ hs (x, 0))
      (by simpa only [roundShrinkingMetric, show (4 * (1 - 1 / 2) : ℝ) = 2 by norm_num]
          using hinit x)).1
  let u := horizontalTrace (H (1 / 2))
  let μ := sphericalMean ⟨u, u.contMDiff⟩
  have hμ : |μ| ≤ 2 * B := abs_sphericalMean_le _ hφ₀
  constructor
  · change |μ / 2| ≤ B
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [hμ]
  intro x z
  have he (y) := htrace (fun r => horizontalTrace (H r)) (1 / 2) T (2 * B) hT hT'
    (mul_nonneg (by norm_num) hB) hφ (sol.trace_heat hT' hor) hφ₀ y
  have hbound (y) : |horizontalTrace (H T) y - μ| ≤ (8 * C) * B * (1 - T) ^ (3 / 4 : ℝ) := by
    apply (he y).trans
    rw [show (1 - T) / (1 - 1 / 2) = 2 * (1 - T) by ring,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (sub_nonneg.mpr hT'.le)]
    have hp := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (3 / 4 : ℝ) ≤ 2)
    rw [Real.rpow_two] at hp
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp
      (mul_nonneg hC hB)) (Real.rpow_nonneg (sub_nonneg.mpr hT'.le) (3 / 4))]
  have h := shrinking_cylinder_estimate_of_trace hT hT' hB (mul_nonneg (by norm_num) hC)
    sol hor mix ax hσ hk hχ hinit hbound x z
  change _ ≤ 2 * (8 * C + 8) * B * (1 - T) ^ (-1 / 4 : ℝ)
  exact h.trans_eq (by ring)

end BryantLaw
