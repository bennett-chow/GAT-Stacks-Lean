/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Distribution.TentIntegration
import Mathlib.MeasureTheory.Integral.Prod

/-! # Spatial tests commute with the three tent operations

The weight can be signed. Restricting both variables to compact sets
before interchanging them avoids assumptions about growth outside the chart.
-/

open Set MeasureTheory Function

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsLocallyFiniteMeasure μ]
    {ρ : E → ℝ} {u : E → ℝ → ℝ} {d : ℝ}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [IsLocallyFiniteMeasure μ] in
private theorem restrict_weight (_hc : HasCompactSupport ρ) (g : E → ℝ) :
    (∫ y in tsupport ρ, ρ y * g y ∂μ) = ∫ y, ρ y * g y ∂μ := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  rw [show ρ y = 0 from Classical.byContradiction fun h => hy (subset_tsupport ρ h), zero_mul]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Continuity of a spatial pairing with a compactly supported weight. -/
theorem continuous_spatial_pairing (hρ : Continuous ρ) (hc : HasCompactSupport ρ)
    (hu : Continuous (uncurry u)) : Continuous (fun r => ∫ y, ρ y * u y r ∂μ) := by
  simp_rw [← restrict_weight (μ := μ) hc]
  apply continuous_parametric_integral_of_continuous _ hc
  exact (hρ.comp continuous_snd).mul (hu.comp continuous_swap)

private theorem swap_weight (hρ : Continuous ρ) (hc : HasCompactSupport ρ)
    (hu : Continuous (uncurry u)) (hd : 0 < d) :
    (∫ r in (0 : ℝ)..d, ∫ y, ρ y * u y r ∂μ) =
      ∫ y, ρ y * (∫ r in (0 : ℝ)..d, u y r) ∂μ := by
  let G (r : ℝ) (y : E) := ρ y * u y r
  have hG : Continuous (uncurry G) :=
    (hρ.comp continuous_snd).mul (hu.comp continuous_swap)
  have int : Integrable (uncurry G)
      ((volume.restrict (Icc (0 : ℝ) d)).prod (μ.restrict (tsupport ρ))) := by
    rw [Measure.prod_restrict]
    exact hG.continuousOn.integrableOn_compact (isCompact_Icc.prod hc)
  simp_rw [intervalIntegral.integral_of_le hd.le, ← integral_Icc_eq_integral_Ioc,
    ← restrict_weight (μ := μ) hc]
  rw [integral_integral_swap int]
  simp only [G, integral_const_mul]

/-- The spatial entry is the test of the averaged potential. -/
theorem tentValue_integral (hρ : Continuous ρ) (hc : HasCompactSupport ρ)
    (hu : Continuous (uncurry u)) (hd : 0 < d) :
    Real.tentValue (fun r => ∫ y, ρ y * u y r ∂μ) d =
      ∫ y, ρ y * Real.tentValue (u y) d ∂μ := by
  have int (r : ℝ) : Integrable (fun y => ρ y * u y r) μ :=
    (hρ.mul (hu.comp (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport
      hc.mul_right
  let g := fun y : E => fun r : ℝ => (d - r) * (u y r + u y (-r))
  have hg : Continuous (uncurry g) :=
    (continuous_const.sub continuous_snd).mul (hu.add
      (hu.comp (continuous_fst.prodMk continuous_snd.neg)))
  have eq (r : ℝ) :
      (d - r) * ((∫ y, ρ y * u y r ∂μ) + ∫ y, ρ y * u y (-r) ∂μ) =
        ∫ y, ρ y * g y r ∂μ := by
    rw [← integral_add (int r) (int (-r)), ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    dsimp [g]
    ring
  unfold Real.tentValue
  simp only [eq, swap_weight (μ := μ) hρ hc hg hd]
  simp_rw [← mul_div_assoc, integral_div]
  rfl

/-- The mixed entry uses the first difference integrated over the half interval. -/
theorem tentSlope_integral (hρ : Continuous ρ) (hc : HasCompactSupport ρ)
    (hu : Continuous (uncurry u)) (hd : 0 < d) :
    Real.tentSlope (fun r => ∫ y, ρ y * u y r ∂μ) d =
      ∫ y, ρ y * Real.tentSlope (u y) d ∂μ := by
  have int (r : ℝ) : Integrable (fun y => ρ y * u y r) μ :=
    (hρ.mul (hu.comp (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport
      hc.mul_right
  let g := fun y : E => fun r : ℝ => u y r - u y (-r)
  have hg : Continuous (uncurry g) := hu.sub
    (hu.comp (continuous_fst.prodMk continuous_snd.neg))
  have eq (r : ℝ) : ((∫ y, ρ y * u y r ∂μ) - ∫ y, ρ y * u y (-r) ∂μ) =
      ∫ y, ρ y * g y r ∂μ := by
    simp only [g, mul_sub, integral_sub (int r) (int (-r))]
  unfold Real.tentSlope
  simp only [eq, swap_weight (μ := μ) hρ hc hg hd]
  simp_rw [← mul_div_assoc, integral_div]
  rfl

/-- The last entry commutes with spatial testing by linearity. -/
theorem tentDiagonal_integral (hρ : Continuous ρ) (hc : HasCompactSupport ρ)
    (hu : Continuous (uncurry u)) (d : ℝ) :
    Real.tentDiagonal (fun r => ∫ y, ρ y * u y r ∂μ) d =
      ∫ y, ρ y * Real.tentDiagonal (u y) d ∂μ := by
  have int (r : ℝ) : Integrable (fun y => ρ y * u y r) μ :=
    (hρ.mul (hu.comp (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport
      hc.mul_right
  unfold Real.tentDiagonal
  simp only [← mul_div_assoc, mul_sub, mul_add, mul_left_comm (ρ _) (2 : ℝ), integral_div]
  have a : Integrable (fun y => ρ y * u y d + ρ y * u y (-d)) μ := (int d).add (int (-d))
  rw [integral_sub a ((int 0).const_mul 2),
    integral_add (int d) (int (-d)), integral_const_mul]

end MeasureTheory
