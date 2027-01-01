/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.PotentialSplittingParameters
import RicciFlow.Bamler.Structure.DistanceExpansionCoefficientContinuity
/-! # Joint continuity of the original splitting cardinality threshold

The unchanged coefficient uses fixed internal time bands. Its finite iteration
count is constant as the entropy and transport budgets vary. No continuity of
selected selfsimilarity cutoffs is asserted here.
-/

set_option autoImplicit false
noncomputable section
open Set
namespace RicciFlow.Bamler.Structure

private theorem continuous_crossPoleTransferBound_fixed_bands
    {n : ℕ} (hn : 0 < n) {β θ : ℝ} (hβ : 0 < β) (hθ : 0 < θ) :
    Continuous (fun z : ℝ × ℝ => crossPoleTransferBound n z.1 z.2 β θ) := by
  let σ := crossPoleTransferCutoff n β θ
  have hσ : 0 < σ := (crossPoleTransferCutoff_pos_le n hβ hθ).1
  have hi : Continuous (fun z : ℝ × ℝ =>
      distanceExpansionIteratedBound n z.1 z.2 σ (distanceExpansionStepCount σ)) :=
    (continuousOn_distanceExpansionIteratedBound hn (distanceExpansionStepCount σ)).comp_continuous
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)) (fun _ => hσ)
  have hd : Continuous (fun z : ℝ × ℝ => distanceExpansionBound n z.1 z.2 σ) :=
    (continuous_const.max continuous_snd.abs).max hi
  have ht : Continuous (fun z : ℝ × ℝ =>
      (crossPoleTransferTransportBudget n z.1 z.2 β θ : ℝ)) :=
    (continuous_const.mul hd).div_const (Real.sqrt |θ|)
  unfold crossPoleTransferBound
  exact continuous_weightedKernelComparisonConstant hn continuous_const continuous_const
    continuous_const continuous_fst ht continuous_const continuous_const
    (fun _ => (crossPoleTransferExponent_spec n).1.1)
    (fun _ => (crossPoleTransferExponent_spec n).1.2)
    (fun _ => (crossPoleTransferLateBudget β θ).coe_nonneg)
    (fun _ => (crossPoleTransferEarlyBudget n β θ).coe_nonneg)

private theorem continuous_potentialDifferenceBaseGradientEnergyBound
    {n : ℕ} (hn : 0 < n) :
    Continuous (fun z : ℝ × ℝ => potentialDifferenceBaseGradientEnergyBound n z.1 z.2) := by
  have ht₀ := continuous_crossPoleTransferBound_fixed_bands hn
    (β := (1 : ℝ)) (θ := (1 : ℝ)) zero_lt_one zero_lt_one
  have hF : Continuous (fun z : ℝ × ℝ => (z.1 + 1, 2 * z.2)) := by fun_prop
  have ht : Continuous (fun z : ℝ × ℝ => crossPoleTransferBound n (z.1 + 1) (2 * z.2) 1 1) :=
    ht₀.comp (f := fun z : ℝ × ℝ => (z.1 + 1, 2 * z.2)) hF
  unfold potentialDifferenceBaseGradientEnergyBound potentialDifferenceLargeBudgetBound
    potentialDifferenceEighthMomentBound potentialDifferenceGradientFourthBound
    potentialDifferenceHeatSquareBound weightedBracketSecondMomentBound
    weightedPotentialMomentBound selfsimilarPotentialMomentBound selfsimilarWeightedEnergyBound
    improvedL2TimeConstant weightedCurvatureTimeConstant weightedEnergySourceConstant
    weightedEnergyBoundaryConstant weightedPotentialLowerConstant
  fun_prop

/-- The original cardinality coefficient is jointly continuous in both real budgets. -/
theorem continuous_potentialSplittingCardinalityThreshold (n : ℕ) :
    Continuous (fun z : ℝ × ℝ => potentialSplittingCardinalityThreshold n z.1 z.2) := by
  cases n with
  | zero =>
    simpa only [potentialSplittingCardinalityThreshold, pow_zero, mul_one] using
      (continuous_const : Continuous (fun _ : ℝ × ℝ => (2 : ℝ)))
  | succ n =>
    have h := continuous_potentialDifferenceBaseGradientEnergyBound (Nat.succ_pos n)
    exact continuous_const.mul
      (((continuous_const.mul (continuous_const.add h.abs)).add continuous_const).pow (n + 1))

end RicciFlow.Bamler.Structure
