/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Compact Euclidean integration by parts against the position vector -/
set_option autoImplicit false
noncomputable section
open MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace
namespace RicciFlow.Analysis.Euclidean

/-- Integrating the actual radial differential of a compact C1 function gives
minus the dimension times its integral. No positivity is required. -/
theorem integral_fderiv_apply_self {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    (∫ x, fderiv ℝ f x x) = -(n : ℝ) * ∫ x, f x := by
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))
  have hdf := hf.continuous_fderiv (by simp)
  have hdi (i) : Integrable (fun x => ⟪b i, x⟫ * fderiv ℝ f x (b i)) := by
    have hh : Continuous (fun x => ⟪b i, x⟫ * fderiv ℝ f x (b i)) := by fun_prop
    apply hh.integrable_of_hasCompactSupport
    exact ((hc.fderiv ℝ).comp_left (g := fun L => L (b i)) (by simp)).mul_left
  have hi (i) : (∫ x, ⟪b i, x⟫ * fderiv ℝ f x (b i)) = - ∫ x, f x := by
    let L := innerSL ℝ (b i)
    have hdL (x) : fderiv ℝ L x = L := L.fderiv
    have hb : L (b i) = 1 := by simp [L]
    have h1 : Integrable (fun x => fderiv ℝ L x (b i) * f x) := by
      simpa only [hdL, hb, one_mul] using hf.continuous.integrable_of_hasCompactSupport hc
    have h2 : Integrable (fun x => L x * f x) :=
      (L.continuous.mul hf.continuous).integrable_of_hasCompactSupport hc.mul_left
    have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      h1 (hdi i) h2 (fun _ _ => L.differentiableAt)
      (fun x _ => hf.differentiable (by simp) x)
    simpa only [hdL, hb, one_mul, L, innerSL_apply_apply] using he
  have hp (x) : fderiv ℝ f x x = ∑ i, ⟪b i, x⟫ * fderiv ℝ f x (b i) := by
    conv_lhs => arg 2; rw [← b.sum_repr x]
    simp only [map_sum, map_smul, smul_eq_mul, OrthonormalBasis.repr_apply_apply]
  simp_rw [hp]
  rw [integral_finsetSum Finset.univ (fun i _ => hdi i)]
  simp_rw [hi]
  simp [finrank_euclideanSpace]

/-- The mixed term for a squared compact C1 test has the exact dimension
constant required by Gaussian weight cancellation. -/
theorem integral_two_mul_self_fderiv {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    (∫ x, 2 * f x * fderiv ℝ f x x) = -(n : ℝ) * ∫ x, f x ^ 2 := by
  have he := integral_fderiv_apply_self (hf.pow 2)
    (hc.comp_left (g := fun v : ℝ => v ^ 2) (by simp))
  simpa only [fderiv_fun_pow 2 (hf.differentiable (by simp) _), smul_apply,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one] using he

end RicciFlow.Analysis.Euclidean
