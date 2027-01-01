import IndexTheory.Index.WeightedDivergenceEnergy
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.MultiplicationTransport
open CorrectedTransport WeightedDivergence ExponentialPrincipal
open scoped ContDiff BigOperators InnerProductSpace
variable {d : ℕ} {F ι : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Fintype ι]
local notation "E" => EuclideanSpace ℝ (Fin d)

def directional (q : ι → E → ℝ) (e : ι → E) (a : E → ℝ) (x : E) : ℝ :=
  ∑ i, q i x * fderiv ℝ a x (e i)

/-- The exact transport Leibniz rule, including its zeroth divergence term. -/
theorem transport_product (q : ι → E → ℝ) (e : ι → E) {a : E → ℝ} {w : E → F} {x : E}
    (ha : DifferentiableAt ℝ a x) (hw : DifferentiableAt ℝ w x) :
    transport q e (fun y => a y • w y) x =
      a x • transport q e w x + (2 * directional q e a x) • w x := by
  have hd (i : ι) : fderiv ℝ (fun y => a y • w y) x (e i) =
      a x • fderiv ℝ w x (e i) + fderiv ℝ a x (e i) • w x := by
    rw [fderiv_fun_smul ha hw]
    rfl
  have hs : (∑ i, q i x • fderiv ℝ (fun y => a y • w y) x (e i)) =
      a x • (∑ i, q i x • fderiv ℝ w x (e i)) + directional q e a x • w x := by
    simp only [hd,smul_add,Finset.sum_add_distrib,directional,Finset.smul_sum,Finset.sum_smul,smul_smul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm]
  rw [transport,hs]
  simp only [transport,smul_add,smul_smul]
  rw [mul_comm (fieldDivergence q e x) (a x),mul_comm (2:ℝ) (a x)]
  abel

/-- Multiplication has the negative transport commutator for the chosen
positive exponential convention. -/
theorem multiplication_commutator (q : ι → E → ℝ) (e : ι → E)
    {a : E → ℝ} {w : E → F} {x : E}
    (ha : DifferentiableAt ℝ a x) (hw : DifferentiableAt ℝ w x) :
    a x • transport q e w x - transport q e (fun y => a y • w y) x =
      (-2 * directional q e a x) • w x := by
  rw [transport_product q e ha hw]
  simp only [sub_add_eq_sub_sub,sub_self,zero_sub,neg_mul,neg_smul]

/-- In particular the tau² weight-energy contribution has the exact
negative sign and remains attached to the same variable G. -/
theorem weighted_commutator (G : E → ι → ι → ℝ) (e : ι → E)
    {φ : E → ℝ} {w : E → F} {x : E} (τ : ℝ)
    (hG : ∀ i j, ContDiffAt ℝ 1 (fun y => G y i j) x)
    (hφ : ContDiffAt ℝ 2 φ x) (hw : DifferentiableAt ℝ w x) :
    (τ^2 * energy G e φ x) • transport (weightField G e φ) e w x -
      transport (weightField G e φ) e (fun y => (τ^2 * energy G e φ y) • w y) x =
      (-2 * τ^2 * directional (weightField G e φ) e (energy G e φ) x) • w x := by
  have hd (i : ι) : ContDiffAt ℝ 1 (fun y => fderiv ℝ φ y (e i)) x :=
    (hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have he : ContDiffAt ℝ 1 (energy G e φ) x := by
    apply ContDiffAt.sum
    intro i _
    apply ContDiffAt.sum
    intro j _
    exact ((hG i j).mul (hd i)).mul (hd j)
  rw [multiplication_commutator _ e ((he.differentiableAt (by norm_num)).const_mul (τ^2)) hw]
  congr 1
  simp only [directional,fderiv_const_mul (he.differentiableAt (by norm_num)),
    smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem weighted_commutator_inner (G : E → ι → ι → ℝ) (e : ι → E)
    {φ : E → ℝ} {w : E → F} {x : E} (τ : ℝ)
    (hG : ∀ i j, ContDiffAt ℝ 1 (fun y => G y i j) x)
    (hφ : ContDiffAt ℝ 2 φ x) (hw : DifferentiableAt ℝ w x) :
    ⟪w x,(τ^2 * energy G e φ x) • transport (weightField G e φ) e w x -
      transport (weightField G e φ) e (fun y => (τ^2 * energy G e φ y) • w y) x⟫_ℝ =
      (-2 * τ^2 * directional (weightField G e φ) e (energy G e φ) x) * ‖w x‖^2 := by
  rw [weighted_commutator G e τ hG hφ hw,real_inner_smul_right,real_inner_self_eq_norm_sq]
end IndexTheory.Index.MultiplicationTransport
#lint- only unusedArguments simpNF synTaut
