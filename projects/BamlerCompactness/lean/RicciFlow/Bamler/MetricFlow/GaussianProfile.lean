/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Probability.Distributions.Gaussian.CDF
import Mathlib.Tactic.NormNum

/-!
# The Gaussian profile in Bamler's metric-flow definition

The normal distribution has mean zero and variance two. This fixes the heat
normalization: the profile derivative is exp(-x²/4) / sqrt(4*pi).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace Bamler
/-- The normalized one-dimensional heat profile, the CDF of the centered
Gaussian of variance two. -/
noncomputable def gaussianProfile (x : ℝ) : ℝ := cdf (gaussianReal 0 2) x

/-- The profile has exactly the derivative used in Bamler's definition. -/
theorem hasDerivAt_gaussianProfile (x : ℝ) :
    HasDerivAt gaussianProfile
      ((Real.sqrt (4 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 4)) x := by
  have h := hasDerivAt_cdf_gaussianReal 0 (by norm_num : (2 : NNReal) ≠ 0) x
  have hd : gaussianPDFReal 0 2 x =
      (Real.sqrt (4 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 4) := by
    change (Real.sqrt (2 * Real.pi * 2))⁻¹ * Real.exp (-(x - 0)^2 / (2 * 2)) = _
    rw [show (2 : ℝ) * Real.pi * 2 = 4 * Real.pi by ring]
    norm_num
  rw [hd] at h
  exact h

/-- The normalized profile is continuous. -/
theorem continuous_gaussianProfile : Continuous gaussianProfile :=
  continuous_cdf_gaussianReal 0 (by norm_num : (2 : NNReal) ≠ 0)

/-- The normalized profile is strictly increasing. -/
theorem strictMono_gaussianProfile : StrictMono gaussianProfile :=
  strictMono_cdf_gaussianReal 0 (by norm_num : (2 : NNReal) ≠ 0)

/-- Every finite profile value is strictly between zero and one. -/
theorem gaussianProfile_mem_Ioo (x : ℝ) : gaussianProfile x ∈ Ioo (0 : ℝ) 1 :=
  cdf_gaussianReal_mem_Ioo 0 (by norm_num : (2 : NNReal) ≠ 0) x

/-- The profile tends to zero at negative infinity. -/
theorem tendsto_gaussianProfile_atBot : Tendsto gaussianProfile atBot (𝓝 0) :=
  tendsto_cdf_atBot _

/-- The profile tends to one at positive infinity. -/
theorem tendsto_gaussianProfile_atTop : Tendsto gaussianProfile atTop (𝓝 1) :=
  tendsto_cdf_atTop _
end Bamler
