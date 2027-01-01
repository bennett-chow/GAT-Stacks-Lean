import IndexTheory.Index.ScalarPrincipalCutoff
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.ExponentialPrincipal
open Filter Set ScalarPrincipalCutoff
open scoped Topology ContDiff BigOperators
variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

def energy (G : E → ι → ι → ℝ) (v : ι → E) (φ : E → ℝ) (x : E) : ℝ :=
  ∑ i, ∑ j, G x i j * fderiv ℝ φ x (v i) * fderiv ℝ φ x (v j)

def drift (G : E → ι → ι → ℝ) (v : ι → E) (φ : E → ℝ) (w : E → F) (x : E) : F :=
  ∑ i, ∑ j, G x i j • (fderiv ℝ φ x (v i) • fderiv ℝ w x (v j))

theorem first_exp {φ : E → ℝ} {x : E} (hφ : DifferentiableAt ℝ φ x)
    (τ : ℝ) (v : E) :
    fderiv ℝ (fun y => Real.exp (τ * φ y)) x v = Real.exp (τ * φ x) * (τ * fderiv ℝ φ x v) := by
  rw [fderiv_exp (hφ.const_mul τ),fderiv_const_mul hφ]
  rfl

theorem second_exp {φ : E → ℝ} {x : E} (hφ : ContDiffAt ℝ 2 φ x)
    (τ : ℝ) (v u : E) :
    fderiv ℝ (fun y => fderiv ℝ (fun z => Real.exp (τ * φ z)) y v) x u =
      Real.exp (τ * φ x) *
        (τ * fderiv ℝ (fun y => fderiv ℝ φ y v) x u +
          τ^2 * fderiv ℝ φ x u * fderiv ℝ φ x v) := by
  have hd := hφ.differentiableAt (by norm_num)
  have hdd : DifferentiableAt ℝ (fun y => fderiv ℝ φ y v) x :=
    ((hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have he : (fun y => fderiv ℝ (fun z => Real.exp (τ * φ z)) y v) =ᶠ[𝓝 x]
      fun y => Real.exp (τ * φ y) * (τ * fderiv ℝ φ y v) := by
    filter_upwards [hφ.eventually (by norm_num)] with y hy
    exact first_exp (hy.differentiableAt (by norm_num)) τ v
  rw [he.fderiv_eq,fderiv_fun_mul ((hd.const_mul τ).exp) (hdd.const_mul τ),fderiv_const_mul hdd]
  simp only [add_apply,smul_apply,smul_eq_mul]
  rw [first_exp hd]
  ring

theorem principal_exp (G : E → ι → ι → ℝ) (v : ι → E)
    {φ : E → ℝ} {x : E} (hφ : ContDiffAt ℝ 2 φ x) (τ : ℝ) :
    principal G v (fun y => Real.exp (τ * φ y)) x =
      Real.exp (τ * φ x) * (τ * principal G v φ x + τ^2 * energy G v φ x) := by
  simp only [ScalarPrincipalCutoff.principal,energy,second_exp hφ,smul_eq_mul,mul_add,Finset.mul_sum,Finset.sum_add_distrib]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;>
    apply Finset.sum_congr rfl <;> intro j hj <;> ring

/-- Exact exponential conjugation of the SAME scalar principal expression.
The sign is the positive-weight convention e^(-τφ) L_G(e^(τφ) w). -/
theorem conjugation (G : E → ι → ι → ℝ) (v : ι → E)
    {φ : E → ℝ} {w : E → F} {x : E} (τ : ℝ)
    (hG : ∀ i j, G x i j = G x j i)
    (hφ : ContDiffAt ℝ 2 φ x) (hw : ContDiffAt ℝ 2 w x) :
    Real.exp (-(τ * φ x)) • principal G v (fun y => Real.exp (τ * φ y) • w y) x =
      principal G v w x + (2 * τ) • drift G v φ w x +
        (τ * principal G v φ x + τ^2 * energy G v φ x) • w x := by
  have hex : ContDiffAt ℝ 2 (fun y => Real.exp (τ * φ y)) x :=
    (contDiffAt_const.mul hφ).exp
  rw [principal_cutoff G v hG hex hw,error,principal_exp G v hφ]
  have hcross : (∑ i, ∑ j, G x i j •
      (fderiv ℝ (fun y => Real.exp (τ * φ y)) x (v i) • fderiv ℝ w x (v j))) =
      (Real.exp (τ * φ x) * τ) • drift G v φ w x := by
    simp only [first_exp (hφ.differentiableAt (by norm_num)),drift,Finset.smul_sum,smul_smul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    ring
  rw [hcross]
  have hc : Real.exp (-(τ * φ x)) * Real.exp (τ * φ x) = 1 := by
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  simp only [smul_add,smul_smul]
  rw [hc,one_smul]
  have h2 : Real.exp (-(τ * φ x)) * (2 * (Real.exp (τ * φ x) * τ)) = 2 * τ := by
    calc _ = (Real.exp (-(τ * φ x)) * Real.exp (τ * φ x)) * (2 * τ) := by ring
         _ = _ := by rw [hc,one_mul]
  have h3 : Real.exp (-(τ * φ x)) *
      (Real.exp (τ * φ x) * (τ * principal G v φ x + τ^2 * energy G v φ x)) =
      τ * principal G v φ x + τ^2 * energy G v φ x := by rw [← mul_assoc,hc,one_mul]
  rw [h2,h3]
  exact (add_assoc _ _ _).symm

end IndexTheory.Index.ExponentialPrincipal
#lint- only unusedArguments simpNF synTaut
