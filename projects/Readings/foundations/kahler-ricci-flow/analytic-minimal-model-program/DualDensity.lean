/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.EntropyPowers
import RicciFlow.Analysis.Elliptic.ResolutionRatio
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! # The logarithm of a density in the reference measure

Reversing the measures changes a positive moment of the reciprocal
into a negative moment of the density. The change of measure costs
exactly one power.
-/

open Filter

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X} {r s : X → ℝ}

/-- Both identities are needed. In particular they imply positivity
almost everywhere even if the chosen representatives vanish somewhere. -/
theorem reciprocal_densities [SigmaFinite μ]
    (mr : Measurable r) (ms : Measurable s) (hr : ∀ x, 0 ≤ r x)
    (forward : ν = μ.withDensity (fun x => ENNReal.ofReal (r x)))
    (reverse : μ = ν.withDensity (fun x => ENNReal.ofReal (s x))) :
    ∀ᵐ x ∂μ, 0 < r x ∧ s x = (r x)⁻¹ := by
  rw [forward, ← withDensity_mul _ mr.ennreal_ofReal ms.ennreal_ofReal] at reverse
  have eq := (withDensity_eq_iff_of_sigmaFinite
    (mr.ennreal_ofReal.mul ms.ennreal_ofReal).aemeasurable
    (f := (fun x => ENNReal.ofReal (r x)) * (fun x => ENNReal.ofReal (s x)))
    (g := 1) measurable_const.aemeasurable).mp (reverse.symm.trans withDensity_one.symm)
  filter_upwards [eq] with x hx
  rw [Pi.mul_apply, Pi.one_apply, ← ENNReal.ofReal_mul (hr x), ENNReal.ofReal_eq_one] at hx
  exact ⟨lt_of_le_of_ne (hr x) (left_ne_zero_of_mul_eq_one hx).symm,
    (inv_eq_of_mul_eq_one_right hx).symm⟩

/-- Integrating the reciprocal to the power q in the weighted measure
is equivalent to integrating the power 1 − q in the reference measure. -/
theorem integrable_inverse_density_iff [SigmaFinite μ]
    (mr : Measurable r) (ms : Measurable s) (hr : ∀ x, 0 ≤ r x)
    (forward : ν = μ.withDensity (fun x => ENNReal.ofReal (r x)))
    (reverse : μ = ν.withDensity (fun x => ENNReal.ofReal (s x))) (q : ℝ) :
    Integrable (fun x => s x ^ q) ν ↔ Integrable (fun x => r x ^ (1 - q)) μ := by
  have ae := reciprocal_densities mr ms hr forward reverse
  rw [forward, integrable_withDensity_iff_integrable_smul' mr.ennreal_ofReal
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  apply integrable_congr
  filter_upwards [ae] with x hx
  rw [smul_eq_mul, ENNReal.toReal_ofReal (hr x), hx.2, Real.inv_rpow (hr x),
    Real.rpow_sub hx.1, Real.rpow_one, div_eq_mul_inv]

/-- Power bounds in both directions give all finite integer moments
of the unweighted logarithm, as well as the forward power bound. -/
theorem HasHigherDensity.log_moments [SigmaFinite μ]
    (forward : HasHigherDensity ν μ) (reverse : HasHigherDensity μ ν) :
    ∃ (r : X → ℝ) (p : ℝ), Measurable r ∧ (∀ᵐ x ∂μ, 0 < r x) ∧ 1 < p ∧
      Integrable (fun x => r x ^ p) μ ∧
      (∀ k : ℕ, Integrable (fun x => |Real.log (r x)| ^ k) μ) ∧
      ν = μ.withDensity (fun x => ENNReal.ofReal (r x)) := by
  obtain ⟨r, p, mr, hr, hp, ip, f⟩ := forward
  obtain ⟨s, q, ms, _, hq, iq, g⟩ := reverse
  have pos := (reciprocal_densities mr ms hr f g).mono fun _ h => h.1
  have neg := (integrable_inverse_density_iff mr ms hr f g q).mp iq
  refine ⟨r, p, mr, pos, hp, ip, fun k => ?_, f⟩
  simpa only [Real.rpow_zero, one_mul] using integrable_log_moment_between
    (sub_neg.mpr hq) (zero_lt_one.trans hp) mr pos neg ip k

end MeasureTheory
