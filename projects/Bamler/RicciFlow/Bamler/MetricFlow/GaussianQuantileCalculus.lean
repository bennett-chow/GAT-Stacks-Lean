/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.GaussianQuantile
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Calculus of the normalized Gaussian density and inverse profile

Shared calculus for Gaussian mixture estimates and two-point metric flows.
The density is that of N(0,2); the real inverse is extended by zero outside (0,1).
Derivative and inverse laws are stated on their exact natural domains.
-/

open Set Filter Topology
noncomputable section
namespace Bamler

/-- The density `φ(z) = exp(-z²/4) / √(4π)` of the normalized profile. -/
def gaussianDensity (z : ℝ) : ℝ := (Real.sqrt (4 * Real.pi))⁻¹ * Real.exp (-(z ^ 2) / 4)

/-- The profile density is positive. -/
theorem gaussianDensity_pos (z : ℝ) : 0 < gaussianDensity z := by
  unfold gaussianDensity
  positivity

/-- The profile density is Mathlib's Gaussian density with mean `0` and variance `2`. -/
theorem gaussianDensity_eq_gaussianPDFReal :
    gaussianDensity = ProbabilityTheory.gaussianPDFReal 0 2 := by
  funext z
  simp only [gaussianDensity, ProbabilityTheory.gaussianPDFReal, sub_zero, NNReal.coe_ofNat]
  congr 2 <;> ring_nf

/-- The profile has derivative `φ`. -/
theorem hasDerivAt_gaussianProfile_density (z : ℝ) :
    HasDerivAt gaussianProfile (gaussianDensity z) z :=
  hasDerivAt_gaussianProfile z

/-- The density has derivative `-(z/2) φ(z)`. -/
theorem hasDerivAt_gaussianDensity (z : ℝ) :
    HasDerivAt gaussianDensity (gaussianDensity z * (-z / 2)) z := by
  have h1 : HasDerivAt (fun y : ℝ => -(y ^ 2) / 4) (-(2 * z) / 4) z := by
    have h := ((hasDerivAt_pow 2 z).neg).div_const 4
    convert h using 1
    norm_num
  have h2 := h1.exp.const_mul (Real.sqrt (4 * Real.pi))⁻¹
  have he : gaussianDensity z * (-z / 2) =
      (Real.sqrt (4 * Real.pi))⁻¹ * (Real.exp (-(z ^ 2) / 4) * (-(2 * z) / 4)) := by
    unfold gaussianDensity
    ring
  rw [he]
  exact h2

/-- The inverse profile, extended by zero outside the open unit interval. -/
def gaussianQuantileReal (y : ℝ) : ℝ :=
  if h : y ∈ Ioo (0 : ℝ) 1 then gaussianQuantile ⟨y, h⟩ else 0

/-- On `(0, 1)` the real inverse profile is the inverse profile. -/
theorem gaussianQuantileReal_of_mem {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    gaussianQuantileReal y = gaussianQuantile ⟨y, hy⟩ := by
  simp [gaussianQuantileReal, hy]

/-- The real inverse profile is a right inverse of `Φ` on `(0, 1)`. -/
theorem gaussianProfile_gaussianQuantileReal {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    gaussianProfile (gaussianQuantileReal y) = y := by
  rw [gaussianQuantileReal_of_mem hy, gaussianProfile_gaussianQuantile]

/-- The real inverse profile is a left inverse of `Φ`. -/
@[simp] theorem gaussianQuantileReal_gaussianProfile (x : ℝ) :
    gaussianQuantileReal (gaussianProfile x) = x := by
  rw [gaussianQuantileReal_of_mem (gaussianProfile_mem_Ioo x), gaussianQuantile_gaussianProfile]

/-- The real inverse profile is nondecreasing on `(0, 1)`. -/
theorem monotoneOn_gaussianQuantileReal : MonotoneOn gaussianQuantileReal (Ioo 0 1) := by
  intro a ha b hb hab
  rw [gaussianQuantileReal_of_mem ha, gaussianQuantileReal_of_mem hb]
  exact monotone_gaussianQuantile (show (⟨a, ha⟩ : Ioo (0 : ℝ) 1) ≤ ⟨b, hb⟩ from hab)

/-- The real inverse profile is continuous on `(0, 1)`. -/
theorem continuousOn_gaussianQuantileReal : ContinuousOn gaussianQuantileReal (Ioo 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h : (Ioo (0 : ℝ) 1).domRestrict gaussianQuantileReal = gaussianQuantile := by
    funext p
    exact gaussianQuantileReal_of_mem p.2
  rw [h]
  exact gaussianProfileOrderIso.symm.continuous

/-- The inverse profile has derivative `1 / φ(K(y))` on the open unit interval. -/
theorem hasDerivAt_gaussianQuantileReal {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt gaussianQuantileReal (gaussianDensity (gaussianQuantileReal y))⁻¹ y := by
  refine HasDerivAt.of_local_left_inverse
    (continuousOn_gaussianQuantileReal.continuousAt (isOpen_Ioo.mem_nhds hy))
    (hasDerivAt_gaussianProfile_density _) (gaussianDensity_pos _).ne' ?_
  filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
  exact gaussianProfile_gaussianQuantileReal hz

/-- The inverse normalized Gaussian density. -/
theorem inv_gaussianDensity (x : ℝ) :
    (gaussianDensity x)⁻¹ = Real.sqrt (4 * Real.pi) * Real.exp (x ^ 2 / 4) := by
  rw [gaussianDensity, mul_inv, inv_inv, neg_div, Real.exp_neg, inv_inv]

/-- The inverse Gaussian profile is strictly increasing on its natural domain. -/
theorem strictMonoOn_gaussianQuantileReal : StrictMonoOn gaussianQuantileReal (Ioo (0 : ℝ) 1) := by
  intro y hy z hz hyz
  rw [← strictMono_gaussianProfile.lt_iff_lt, gaussianProfile_gaussianQuantileReal hy,
    gaussianProfile_gaussianQuantileReal hz]
  exact hyz

/-- The inverse Gaussian profile is continuous on the open unit interval. -/
theorem continuous_gaussianQuantile : Continuous gaussianQuantile :=
  gaussianProfileOrderIso.symm.continuous

end Bamler
