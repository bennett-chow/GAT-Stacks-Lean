import Continuation.SignatureHeatEquation.Basis
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Scalar positive-time derivative bounds for the original heat weights. -/
noncomputable section
open Set Filter Topology
open scoped RealInnerProductSpace InnerProductSpace BigOperators
namespace DifferentialGeometry.Analysis.Parabolic
variable {ι X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
theorem expFactorDeriv_le {a t : ℝ} (ht : 0 < t) :
    a * Real.exp (-a * t) ≤ 1 / (Real.exp 1 * t) := by
  have hbound : Real.exp 1 * (a * t) ≤ Real.exp (a * t) := Real.exp_one_mul_le_exp
  have hexp_pos : (0 : ℝ) < Real.exp (a * t) := Real.exp_pos _
  have het_pos : (0 : ℝ) < Real.exp 1 * t := mul_pos (Real.exp_pos 1) ht
  rw [le_div_iff₀ het_pos]
  have hexp_neg : Real.exp (-a * t) = (Real.exp (a * t))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  rw [hexp_neg]
  rw [mul_comm (Real.exp 1) t]
  have hkey : a * (Real.exp (a * t))⁻¹ * (t * Real.exp 1) =
      (Real.exp 1 * (a * t)) * (Real.exp (a * t))⁻¹ := by ring
  rw [hkey]
  rw [mul_inv_le_iff₀ hexp_pos, one_mul]
  exact hbound

theorem abs_expFactorDeriv_le_of_ge {a τ s : ℝ} (ha : 0 ≤ a) (hτ : 0 < τ)
    (hs : τ ≤ s) :
    |a * Real.exp (-a * s)| ≤ 1 / (Real.exp 1 * τ) := by
  have hs_pos : 0 < s := lt_of_lt_of_le hτ hs
  have hnn : 0 ≤ a * Real.exp (-a * s) := mul_nonneg ha (Real.exp_pos _).le
  rw [abs_of_nonneg hnn]
  refine le_trans (expFactorDeriv_le hs_pos) ?_
  have heτ_pos : (0 : ℝ) < Real.exp 1 * τ := mul_pos (Real.exp_pos 1) hτ
  have hmono : Real.exp 1 * τ ≤ Real.exp 1 * s :=
    mul_le_mul_of_nonneg_left hs (Real.exp_pos 1).le
  exact one_div_le_one_div_of_le heτ_pos hmono

theorem expFactor_hasDerivAt (a t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (-a * s)) (-a * Real.exp (-a * t)) t := by
  have h1 : HasDerivAt (fun s : ℝ => -a * s) (-a) t := by
    simpa using (hasDerivAt_id t).const_mul (-a)
  have h2 := (Real.hasDerivAt_exp (-a * t)).comp t h1
  rw [mul_comm] at h2
  exact h2

theorem expFactor_differentiable (a : ℝ) :
    Differentiable ℝ (fun s : ℝ => Real.exp (-a * s)) :=
  fun t => (expFactor_hasDerivAt a t).differentiableAt

theorem abs_expFactor_sub_le {a τ u w : ℝ} (ha : 0 ≤ a) (hτ : 0 < τ)
    (hu : τ ≤ u) (hw : τ ≤ w) :
    |Real.exp (-a * w) - Real.exp (-a * u)| ≤
      (1 / (Real.exp 1 * τ)) * |w - u| := by
  have hconv : Convex ℝ (Ici τ) := convex_Ici τ
  have hdiff : ∀ x ∈ Ici τ, DifferentiableAt ℝ (fun s : ℝ => Real.exp (-a * s)) x :=
    fun x _ => (expFactor_hasDerivAt a x).differentiableAt
  have hbound : ∀ x ∈ Ici τ,
      ‖deriv (fun s : ℝ => Real.exp (-a * s)) x‖ ≤ 1 / (Real.exp 1 * τ) := by
    intro x hx
    rw [(expFactor_hasDerivAt a x).deriv]
    have hxτ : τ ≤ x := hx
    have := abs_expFactorDeriv_le_of_ge ha hτ hxτ
    rw [Real.norm_eq_abs]
    rw [show (-a * Real.exp (-a * x)) = -(a * Real.exp (-a * x)) by ring, abs_neg]
    exact this
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := fun s : ℝ => Real.exp (-a * s)) hdiff hbound hconv
    (mem_Ici.mpr hu) (mem_Ici.mpr hw)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  exact hmvt

def heatDerivCoeff (lam : ι → ℝ) (t : ℝ) (i : ι) : ℝ :=
  -(lam i) * heatCoeff lam t i

lemma heatDerivCoeff_def (lam : ι → ℝ) (t : ℝ) (i : ι) :
    heatDerivCoeff lam t i = -(lam i) * Real.exp (-(lam i) * t) := rfl

lemma abs_heatDerivCoeff_le {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    {t : ℝ} (ht : 0 < t) (i : ι) :
    |heatDerivCoeff lam t i| ≤ 1 / (Real.exp 1 * t) := by
  rw [heatDerivCoeff_def, show (-(lam i) * Real.exp (-(lam i) * t)) =
    -((lam i) * Real.exp (-(lam i) * t)) by ring, abs_neg]
  exact abs_expFactorDeriv_le_of_ge (hlam i) ht (le_refl t)


end DifferentialGeometry.Analysis.Parabolic
