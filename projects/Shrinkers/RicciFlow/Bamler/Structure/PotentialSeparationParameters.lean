/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Variance.Centers
import RicciFlow.Bamler.Kernel.BootstrapConstants
import RicciFlow.Bamler.Structure.SplittingWeightedComparisonParameters
import RicciFlow.Bamler.Structure.PotentialDifferenceInnerParameters
import RicciFlow.Bamler.Structure.ScalarTraceSolitonThreshold

/-! # Uniform constants for the potential-difference separation argument

The pole-gap cap depends only on dimension, the separation threshold only
on dimension and the entropy bound, and the selfsimilarity threshold may
also depend on the transport bound and squared separation scale.
-/

set_option autoImplicit false
noncomputable section
open RicciFlow.Bamler.Variance RicciFlow.Bamler.HeatKernelBootstrap

namespace RicciFlow.Bamler.Structure

/-- The original pole offsets may be at most this multiple of the squared
separation scale. -/
def potentialSeparationPoleGap (n : ℕ) : ℝ :=
  min (1 / 10) (splittingWeightedComparisonGap n (-1) 0)

theorem potentialSeparationPoleGap_pos (n : ℕ) : 0 < potentialSeparationPoleGap n :=
  lt_min (by norm_num) (splittingWeightedComparisonGap_spec n (-1) 0).1

/-- A separation coefficient fixed before the transport bound, small
scale and geometric data. The logarithmic potential bound uses scaled
scalar deficit two and the original Nash bound with loss one. -/
def potentialSeparationDistanceThreshold (n : ℕ) (Y : ℝ) : ℝ :=
  let Z := 2 * ((n : ℝ) + 1 + Real.log 8)
  let B := max 0 (Y + 1 + Real.log (kernelBound n 2) + (n : ℝ) / 2 * Real.log (4 * Real.pi))
  let C := 22 * (1 + |Y| + |Z|) + B
  max (8 * Real.sqrt (2 * Hn n)) (Real.sqrt (256 * Hn n * Real.exp C))

theorem potentialSeparationDistanceThreshold_pos (n : ℕ) (Y : ℝ) :
    0 < potentialSeparationDistanceThreshold n Y :=
  (mul_pos (by norm_num : (0 : ℝ) < 8)
    (Real.sqrt_pos.mpr (mul_pos (by norm_num) (Hn_pos n)))).trans_le (le_max_left _ _)

/-- The same separation threshold supplies the center-separation budget
and makes the density-adjusted other-pole mass at most one eighth. -/
theorem potentialSeparationDistanceThreshold_spec (n : ℕ) (Y : ℝ) {D₀ : ℝ}
    (hD : potentialSeparationDistanceThreshold n Y ≤ D₀) :
    let Z := 2 * ((n : ℝ) + 1 + Real.log 8)
    let B := max 0 (Y + 1 + Real.log (kernelBound n 2) + (n : ℝ) / 2 * Real.log (4 * Real.pi))
    let C := 22 * (1 + |Y| + |Z|) + B
    0 < D₀ ∧ 8 * Real.sqrt (2 * Hn n) ≤ D₀ ∧
      32 * Hn n * Real.exp C / D₀ ^ 2 ≤ 1 / 8 := by
  dsimp only
  let Z := 2 * ((n : ℝ) + 1 + Real.log 8)
  let B := max 0 (Y + 1 + Real.log (kernelBound n 2) + (n : ℝ) / 2 * Real.log (4 * Real.pi))
  let C := 22 * (1 + |Y| + |Z|) + B
  have hD0 := (potentialSeparationDistanceThreshold_pos n Y).trans_le hD
  have hleft : 8 * Real.sqrt (2 * Hn n) ≤ D₀ := (le_max_left _ _).trans hD
  have hright : Real.sqrt (256 * Hn n * Real.exp C) ≤ D₀ := (le_max_right _ _).trans hD
  have hH := Hn_pos n
  have ha : 0 ≤ 256 * Hn n * Real.exp C := by positivity
  have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) hright 2
  rw [Real.sq_sqrt ha] at hs
  refine ⟨hD0, hleft, (div_le_iff₀ (sq_pos_of_pos hD0)).mpr ?_⟩
  change 32 * Hn n * Real.exp C ≤ (1 / 8 : ℝ) * D₀ ^ 2
  nlinarith only [hs]

/-- One positive threshold supplies negative-weight comparison, the three
pairing estimates, and both fourth scalar-error estimates. No center,
potential, flow, number of poles or separation coefficient enters it. -/
def potentialSeparationSelfsimilarThreshold (n : ℕ) (Y D ρ : ℝ) : ℝ :=
  let Z := 2 * ((n : ℝ) + 1 + Real.log 8)
  let M := Real.exp Z * splittingWeightedComparisonBound n Y D ρ (-1) 0
  let ξ := ρ ^ 2 / (128 * (1 + M))
  let ε := min (ρ / 2) (ρ / (32 * (1 + M)))
  min (splittingWeightedComparisonThreshold n Y D ρ (2 * ρ) (-1) 0)
    (min (potentialDifferenceInnerThreshold n Y D (ρ / 2) ξ)
      (weightedScalarTraceSolitonThreshold n Y ε))

theorem potentialSeparationSelfsimilarThreshold_pos (n : ℕ) (Y D : ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) : 0 < potentialSeparationSelfsimilarThreshold n Y D ρ := by
  let Z := 2 * ((n : ℝ) + 1 + Real.log 8)
  let M := Real.exp Z * splittingWeightedComparisonBound n Y D ρ (-1) 0
  let ξ := ρ ^ 2 / (128 * (1 + M))
  let ε := min (ρ / 2) (ρ / (32 * (1 + M)))
  have hM : 0 < M := mul_pos (Real.exp_pos _) (splittingWeightedComparisonBound_pos _ _ _ _ _ _)
  have hξ : 0 < ξ := by dsimp only [ξ]; positivity
  have hε : 0 < ε := by dsimp only [ε]; positivity
  exact lt_min (splittingWeightedComparisonThreshold_pos n Y D (2 * ρ) (-1) 0 hρ)
    (lt_min (potentialDifferenceInnerThreshold_spec n Y D (by positivity) hξ).1
      (weightedScalarTraceSolitonThreshold_pos n Y hε))

/-- The three threshold components and the two numerical error budgets
needed for selecting a good time. The approximate gradient constant needs
only an upper bound, since four times the pairing tolerance is at most rho. -/
theorem potentialSeparationSelfsimilarThreshold_spec (n : ℕ) (Y D : ℝ) {ρ δ : ℝ}
    (hρ : ρ ∈ Set.Ioc (0 : ℝ) 1)
    (hδ : δ ≤ potentialSeparationSelfsimilarThreshold n Y D ρ) :
    let Z := 2 * ((n : ℝ) + 1 + Real.log 8)
    let M := Real.exp Z * splittingWeightedComparisonBound n Y D ρ (-1) 0
    let ξ := ρ ^ 2 / (128 * (1 + M))
    let ε := min (ρ / 2) (ρ / (32 * (1 + M)))
    0 < ξ ∧ ε ∈ Set.Ioo (0 : ℝ) 1 ∧ ε ≤ ρ / 2 ∧
      δ ≤ splittingWeightedComparisonThreshold n Y D ρ (2 * ρ) (-1) 0 ∧
      δ ≤ potentialDifferenceInnerThreshold n Y D (ρ / 2) ξ ∧
      δ ≤ weightedScalarTraceSolitonThreshold n Y ε ∧
      (1 + M) * ε + (4 * M / ρ) * ξ ≤ ρ / 16 ∧ 4 * ξ ≤ ρ := by
  dsimp only
  let Z := 2 * ((n : ℝ) + 1 + Real.log 8)
  let M := Real.exp Z * splittingWeightedComparisonBound n Y D ρ (-1) 0
  let ξ := ρ ^ 2 / (128 * (1 + M))
  let ε := min (ρ / 2) (ρ / (32 * (1 + M)))
  have hM : 0 < M := mul_pos (Real.exp_pos _) (splittingWeightedComparisonBound_pos _ _ _ _ _ _)
  have hc : 0 < 1 + M := by positivity
  have hden : 0 < 128 * (1 + M) := by positivity
  have hden' : 0 < 32 * (1 + M) := by positivity
  have hξ : 0 < ξ := by dsimp only [ξ]; exact div_pos (sq_pos_of_pos hρ.1) hden
  have hε : 0 < ε := lt_min (div_pos hρ.1 (by norm_num)) (div_pos hρ.1 hden')
  have hεcap : ε ≤ ρ / 2 := min_le_left _ _
  have hεone : ε < 1 := by linarith only [hεcap, hρ.2]
  have hscalar : (1 + M) * ε ≤ ρ / 32 := by
    have hh := (le_div_iff₀ hden').mp (show ε ≤ ρ / (32 * (1 + M)) from min_le_right _ _)
    nlinarith only [hh]
  have hpair : (4 * M / ρ) * ξ ≤ ρ / 32 := by
    calc
      _ = (ρ / 32) * (M / (1 + M)) := by
        dsimp only [ξ]
        field_simp [hρ.1.ne', hc.ne']
        ring
      _ ≤ (ρ / 32) * 1 := mul_le_mul_of_nonneg_left
        ((div_le_one hc).mpr (by linarith)) (div_nonneg hρ.1.le (by norm_num))
      _ = _ := mul_one _
  have hbudget : (1 + M) * ε + (4 * M / ρ) * ξ ≤ ρ / 16 := by
    linarith only [hscalar, hpair]
  have hxi : ξ * (128 * (1 + M)) = ρ ^ 2 := div_mul_cancel₀ _ hden.ne'
  have hrhosq : ρ ^ 2 ≤ ρ := by nlinarith only [hρ.1, hρ.2]
  have hξM := mul_nonneg hξ.le hM.le
  have hfour : 4 * ξ ≤ ρ := by nlinarith only [hxi, hrhosq, hξM, hξ]
  have hcomp : δ ≤ splittingWeightedComparisonThreshold n Y D ρ (2 * ρ) (-1) 0 :=
    hδ.trans (min_le_left _ _)
  have hrest := hδ.trans (min_le_right _ _)
  exact ⟨hξ, ⟨hε, hεone⟩, hεcap, hcomp, hrest.trans (min_le_left _ _),
    hrest.trans (min_le_right _ _), hbudget, hfour⟩

end RicciFlow.Bamler.Structure
