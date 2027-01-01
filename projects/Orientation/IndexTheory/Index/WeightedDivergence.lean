import IndexTheory.Index.DivergencePrincipal
import IndexTheory.Index.CorrectedTransport
import IndexTheory.Index.ExponentialPrincipal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.WeightedDivergence
open Filter Set ScalarPrincipalCutoff ExponentialPrincipal DivergencePrincipal
open scoped Topology ContDiff BigOperators InnerProductSpace
variable {d : ℕ} {F ι : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Fintype ι]
local notation "E" => EuclideanSpace ℝ (Fin d)

def weightField (G : E → ι → ι → ℝ) (e : ι → E) (φ : E → ℝ) (i : ι) (x : E) : ℝ :=
  ∑ j, G x i j * fderiv ℝ φ x (e j)

def symmetricPart (G : E → ι → ι → ℝ) (e : ι → E) (φ : E → ℝ)
    (τ : ℝ) (w : E → F) (x : E) : F :=
  divergence G e w x + (τ^2 * energy G e φ x) • w x

def weighted (G : E → ι → ι → ℝ) (e : ι → E) (φ : E → ℝ)
    (τ : ℝ) (w : E → F) (x : E) : F :=
  Real.exp (-(τ * φ x)) • divergence G e (fun y => Real.exp (τ * φ y) • w y) x

/-- The derivative of the actual weight field equals the divergence-form
operator on the scalar weight; all derivatives of G are retained. -/
theorem weightField_divergence (G : E → ι → ι → ℝ) (e : ι → E)
    {φ : E → ℝ} {x : E}
    (hG : ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x)
    (hφ : ContDiffAt ℝ 2 φ x) :
    CorrectedTransport.fieldDivergence (weightField G e φ) e x = divergence G e φ x := by
  have hd (j : ι) : DifferentiableAt ℝ (fun y => fderiv ℝ φ y (e j)) x :=
    ((hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num)
  unfold CorrectedTransport.fieldDivergence weightField divergence
  apply Finset.sum_congr rfl
  intro i _
  rw [fderiv_fun_sum (u := Finset.univ) (fun j _ => (hG i j).fun_mul (hd j))]
  simp only [sum_apply,smul_eq_mul]

theorem weightField_drift (G : E → ι → ι → ℝ) (e : ι → E)
    (φ : E → ℝ) (w : E → F) (x : E) (hG : ∀ i j, G x i j = G x j i) :
    (∑ i, weightField G e φ i x • fderiv ℝ w x (e i)) = drift G e φ w x := by
  simp only [weightField,Finset.sum_smul,mul_smul,drift]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hG j i]

/-- Pointwise corrected transport, with divergence of G grad φ rather than
just the nondivergence scalar expression. -/
theorem weightField_transport (G : E → ι → ι → ℝ) (e : ι → E)
    {φ : E → ℝ} (w : E → F) {x : E}
    (hG : ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x)
    (hGs : ∀ i j, G x i j = G x j i) (hφ : ContDiffAt ℝ 2 φ x) :
    CorrectedTransport.transport (weightField G e φ) e w x =
      (2:ℝ) • drift G e φ w x + divergence G e φ x • w x := by
  rw [CorrectedTransport.transport,weightField_divergence G e hG hφ,
    weightField_drift G e φ w x hGs]

private theorem correction_conjugation (G : E → ι → ι → ℝ) (e : ι → E)
    {φ : E → ℝ} {w : E → F} {x : E} (τ : ℝ)
    (hφ : DifferentiableAt ℝ φ x) (hw : DifferentiableAt ℝ w x) :
    Real.exp (-(τ * φ x)) • correction G e (fun y => Real.exp (τ * φ y) • w y) x =
      correction G e w x + (τ * correction G e φ x) • w x := by
  have hc : Real.exp (-(τ * φ x)) * Real.exp (τ * φ x) = 1 := by
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  have he (j : ι) :
      fderiv ℝ (fun y => Real.exp (τ * φ y) • w y) x (e j) =
        Real.exp (τ * φ x) • fderiv ℝ w x (e j) +
          (Real.exp (τ * φ x) * (τ * fderiv ℝ φ x (e j))) • w x := by
    rw [fderiv_fun_smul ((hφ.const_mul τ).exp) hw]
    simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply]
    rw [first_exp hφ]
  have hs : correction G e (fun y => Real.exp (τ * φ y) • w y) x =
      Real.exp (τ * φ x) • correction G e w x +
        (Real.exp (τ * φ x) * (τ * correction G e φ x)) • w x := by
    simp only [correction,he,smul_add,Finset.sum_add_distrib,Finset.smul_sum,
      Finset.mul_sum,Finset.sum_smul,smul_smul,smul_eq_mul]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;>
      apply Finset.sum_congr rfl <;> intro j _ <;> congr 1 <;> ring
  rw [hs,smul_add,smul_smul,smul_smul,hc,one_smul,← mul_assoc,hc,one_mul]

/-- Exact positive-weight divergence conjugation. Its skew part uses the
same actual q=G grad φ and includes div q. No estimate is assumed. -/
theorem decomposition (G : E → ι → ι → ℝ) (e : ι → E)
    {φ : E → ℝ} {w : E → F} {x : E} (τ : ℝ)
    (hG : ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x)
    (hGs : ∀ i j, G x i j = G x j i)
    (hφ : ContDiffAt ℝ 2 φ x) (hw : ContDiffAt ℝ 2 w x) :
    weighted G e φ τ w x = symmetricPart G e φ τ w x +
      τ • CorrectedTransport.transport (weightField G e φ) e w x := by
  have hex : ContDiffAt ℝ 2 (fun y => Real.exp (τ * φ y) • w y) x :=
    ((contDiffAt_const.mul hφ).exp).smul hw
  unfold weighted
  rw [divergence_eq G e hG hex,smul_add,conjugation G e τ hGs hφ hw,
    correction_conjugation G e τ (hφ.differentiableAt (by norm_num)) (hw.differentiableAt (by norm_num))]
  rw [symmetricPart,weightField_transport G e w hG hGs hφ,
    divergence_eq G e hG hw,divergence_eq G e hG hφ]
  simp only [smul_add,add_smul,smul_smul]
  rw [mul_comm τ 2]
  abel

/-- Exact pointwise norm-square identity. The mixed term is retained: this
is algebra preceding a Carleman estimate, not a positivity assertion. -/
theorem norm_sq_decomposition (G : E → ι → ι → ℝ) (e : ι → E)
    {φ : E → ℝ} {w : E → F} {x : E} (τ : ℝ)
    (hG : ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x)
    (hGs : ∀ i j, G x i j = G x j i)
    (hφ : ContDiffAt ℝ 2 φ x) (hw : ContDiffAt ℝ 2 w x) :
    ‖weighted G e φ τ w x‖^2 = ‖symmetricPart G e φ τ w x‖^2 +
      τ^2 * ‖CorrectedTransport.transport (weightField G e φ) e w x‖^2 +
      2 * τ * ⟪symmetricPart G e φ τ w x,
        CorrectedTransport.transport (weightField G e φ) e w x⟫_ℝ := by
  rw [decomposition G e τ hG hGs hφ hw,norm_add_sq_real,norm_smul,real_inner_smul_right]
  simp only [Real.norm_eq_abs,mul_pow,sq_abs]
  ring
end IndexTheory.Index.WeightedDivergence
#lint- only unusedArguments simpNF synTaut
