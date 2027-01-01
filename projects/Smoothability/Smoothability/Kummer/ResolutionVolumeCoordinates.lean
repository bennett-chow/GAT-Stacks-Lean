/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.ResolutionSmooth
public import Mathlib.Topology.Algebra.Module.Alternating.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # The actual Jacobian identities for the Kummer resolution's complex volume form

The two resolution coordinates carry respectively `1/2 ds ∧ dt` and `-1/2 ds' ∧ dt'`.
These signs and the factor of two are checked on the derivatives of the actual formulas.
-/

public section
noncomputable section

open Set

namespace Smoothability.Kummer

/-- The standard complex alternating area form on the original two-dimensional model. -/
@[expose] def complexAreaForm : (ℂ × ℂ) [⋀^Fin 2]→L[ℂ] ℂ where
  toFun v := (v 0).1 * (v 1).2 - (v 0).2 * (v 1).1
  map_update_add' v i x y := by fin_cases i <;> simp <;> ring
  map_update_smul' v i c x := by fin_cases i <;> simp <;> ring
  map_eq_zero_of_eq' v i j hij hne := by
    fin_cases i <;> fin_cases j <;> simp_all <;> ring
  cont := by fun_prop

@[simp]
theorem complexAreaForm_apply (v : Fin 2 → ℂ × ℂ) :
    complexAreaForm v = (v 0).1 * (v 1).2 - (v 0).2 * (v 1).1 := rfl

/-- The coordinate form is nonzero, including at every exceptional point. -/
theorem complexAreaForm_ne_zero : complexAreaForm ≠ 0 := by
  intro h
  have he := congrArg (fun ω : (ℂ × ℂ) [⋀^Fin 2]→L[ℂ] ℂ => ω ![(1, 0), (0, 1)]) h
  norm_num [complexAreaForm_apply] at he

/-- The original resolution transition, now on the ambient coordinate space. -/
@[expose] def resolutionCoordinateChange (z : ℂ × ℂ) : ℂ × ℂ :=
  (z.1 * z.2 ^ 2, z.2⁻¹)

@[simp]
theorem resolutionCoordinateChange_overlap (z : resolutionOverlap) :
    resolutionCoordinateChange z.1 = (resolutionTransition z).1 := rfl

/-- The actual derivative of the resolution transition, including along `s = 0`. -/
@[expose] def resolutionCoordinateDerivative (z : ℂ × ℂ) : (ℂ × ℂ) →L[ℂ] ℂ × ℂ :=
  ((z.2 ^ 2) • ContinuousLinearMap.fst ℂ ℂ ℂ +
    (z.1 * (2 * z.2)) • ContinuousLinearMap.snd ℂ ℂ ℂ).prod
      (-(z.2 ^ 2)⁻¹ • ContinuousLinearMap.snd ℂ ℂ ℂ)

theorem hasFDerivAt_resolutionCoordinateChange (z : ℂ × ℂ) (hz : z.2 ≠ 0) :
    HasFDerivAt resolutionCoordinateChange (resolutionCoordinateDerivative z) z := by
  convert ((hasFDerivAt_fst (𝕜 := ℂ) (p := z)).mul
    ((hasFDerivAt_snd (𝕜 := ℂ) (p := z)).pow 2)).prodMk
    ((hasDerivAt_inv hz).comp_hasFDerivAt z (hasFDerivAt_snd (𝕜 := ℂ) (p := z))) using 1
  · rfl
  · simp [resolutionCoordinateDerivative, smul_smul, add_comm]

/-- The transition reverses the coordinate complex area form. -/
theorem complexAreaForm_resolutionCoordinateDerivative (z : ℂ × ℂ) (hz : z.2 ≠ 0) :
    complexAreaForm.compContinuousLinearMap (resolutionCoordinateDerivative z) =
      -complexAreaForm := by
  ext v
  change (z.2 ^ 2 * (v 0).1 + z.1 * (2 * z.2) * (v 0).2) *
      (-(z.2 ^ 2)⁻¹ * (v 1).2) - (-(z.2 ^ 2)⁻¹ * (v 0).2) *
      (z.2 ^ 2 * (v 1).1 + z.1 * (2 * z.2) * (v 1).2) =
    -((v 0).1 * (v 1).2 - (v 0).2 * (v 1).1)
  field_simp [hz]
  ring

/-- The half-area forms in the two actual resolution charts agree on their transition. -/
theorem resolution_halfArea_transition (z : ℂ × ℂ) (hz : z.2 ≠ 0) :
    ((-1 / 2 : ℂ) • complexAreaForm).compContinuousLinearMap
      (fderiv ℂ resolutionCoordinateChange z) = (1 / 2 : ℂ) • complexAreaForm := by
  rw [(hasFDerivAt_resolutionCoordinateChange z hz).fderiv]
  ext v
  have h := congrArg (fun ω : (ℂ × ℂ) [⋀^Fin 2]→L[ℂ] ℂ => ω v)
    (complexAreaForm_resolutionCoordinateDerivative z hz)
  simpa only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.neg_apply,
    smul_eq_mul, neg_div, neg_mul_neg] using congrArg (fun c : ℂ => (-1 / 2) * c) h

end Smoothability.Kummer
