import IndexTheory.Index.ExpandedWeightedEnergy
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.FiniteGradientConvexification
open scoped BigOperators InnerProductSpace
variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def gradientEnergy (u : ι → F) : ℝ := ∑ i, ‖u i‖^2

def field (G : ι → ι → ℝ) (a : ι → ℝ) (i : ι) : ℝ := ∑ j, G i j * a j

def errorEnvelope (G : ι → ι → ℝ) (q : ι → ℝ)
    (dG : ι → ι → ι → ℝ) (dq : ι → ι → ℝ) : ℝ :=
  2 * (∑ i, ∑ j, ∑ k, |q k * dG k i j|) +
    4 * (∑ i, ∑ j, ∑ k, |G i j * dq j k|)

def gradientError (G : ι → ι → ℝ) (q : ι → ℝ)
    (dG : ι → ι → ι → ℝ) (dq : ι → ι → ℝ) (u : ι → F) : ℝ :=
  -2 * (∑ i, ∑ j, ∑ k, (q k * dG k i j) * ⟪u i,u j⟫_ℝ) +
    4 * (∑ i, ∑ j, ∑ k, (G i j * dq j k) * ⟪u i,u k⟫_ℝ)

theorem abs_inner_le_gradientEnergy (u : ι → F) (i j : ι) :
    |⟪u i,u j⟫_ℝ| ≤ gradientEnergy u := by
  have hi : ‖u i‖^2 ≤ gradientEnergy u :=
    Finset.single_le_sum (fun k _ => sq_nonneg ‖u k‖) (Finset.mem_univ i)
  have hj : ‖u j‖^2 ≤ gradientEnergy u :=
    Finset.single_le_sum (fun k _ => sq_nonneg ‖u k‖) (Finset.mem_univ j)
  have hb := abs_real_inner_le_norm (u i) (u j)
  nlinarith [sq_nonneg (‖u i‖-‖u j‖)]

private theorem sum3_abs_bound (c : ι → ι → ι → ℝ) (u : ι → F)
    (p r : ι → ι → ι → ι) :
    |∑ i, ∑ j, ∑ k, c i j k * ⟪u (p i j k),u (r i j k)⟫_ℝ| ≤
      (∑ i, ∑ j, ∑ k, |c i j k|) * gradientEnergy u := by
  calc
    _ ≤ ∑ i, ∑ j, ∑ k, |c i j k * ⟪u (p i j k),u (r i j k)⟫_ℝ| := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro i _
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro j _
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, ∑ k, |c i j k| * gradientEnergy u := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_inner_le_gradientEnergy u _ _) (abs_nonneg _)
    _ = _ := by simp only [Finset.sum_mul]

theorem gradientError_bound (G : ι → ι → ℝ) (q : ι → ℝ)
    (dG : ι → ι → ι → ℝ) (dq : ι → ι → ℝ) (u : ι → F) :
    |gradientError G q dG dq u| ≤ errorEnvelope G q dG dq * gradientEnergy u := by
  have h1 := sum3_abs_bound (fun i j k => q k * dG k i j) u (fun i _ _ => i) (fun _ j _ => j)
  have h2 := sum3_abs_bound (fun i j k => G i j * dq j k) u (fun i _ _ => i) (fun _ _ k => k)
  calc
    _ ≤ |-2 * (∑ i, ∑ j, ∑ k, (q k * dG k i j) * ⟪u i,u j⟫_ℝ)| +
        |4 * (∑ i, ∑ j, ∑ k, (G i j * dq j k) * ⟪u i,u k⟫_ℝ)| := abs_add_le _ _
    _ ≤ 2 * ((∑ i, ∑ j, ∑ k, |q k * dG k i j|) * gradientEnergy u) +
        4 * ((∑ i, ∑ j, ∑ k, |G i j * dq j k|) * gradientEnergy u) := by
      norm_num only [abs_mul,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
      simpa only [abs_mul] using add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 2)) (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 4))
    _ = _ := by unfold errorEnvelope; ring

theorem rank_one (G : ι → ι → ℝ) (a : ι → ℝ) (u : ι → F) :
    (∑ i, ∑ j, ∑ k, (G i j * a j * field G a k) * ⟪u i,u k⟫_ℝ) =
      ‖∑ i, field G a i • u i‖^2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp only [field,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]
  simp only [real_inner_comm (u k) (u i)]

/-- Exact finite principal-gradient algebra for q_phi=-lambda E q_f.
The rank-one square is retained; only the lower-order coefficient error is
separated, with no desired estimate assumed. -/
theorem principal_identity (G : ι → ι → ℝ) (a : ι → ℝ)
    (dG : ι → ι → ι → ℝ) (dq : ι → ι → ℝ) (u : ι → F) (lam E : ℝ) :
    2 * (∑ i, ∑ j, ∑ k, ((-lam*E*field G a k) * dG k i j) * ⟪u i,u j⟫_ℝ) -
      4 * (∑ i, ∑ j, ∑ k, (G i j * (-lam*E*dq j k-lam^2*E*a j*field G a k)) * ⟪u i,u k⟫_ℝ) =
      4*lam^2*E*‖∑ i, field G a i • u i‖^2 + lam*E*gradientError G (field G a) dG dq u := by
  rw [← rank_one G a u]
  unfold gradientError
  simp only [mul_add,mul_sub,Finset.mul_sum]
  ring_nf
  simp only [Finset.sum_sub_distrib,Finset.sum_neg_distrib]
  ring

/-- Pointwise coefficient envelope produces a single bound before every
vector family and parameter; the positive rank-one term is not absorbed. -/
theorem principal_lower (G : ι → ι → ℝ) (a : ι → ℝ)
    (dG : ι → ι → ι → ℝ) (dq : ι → ι → ℝ)
    (C lam E : ℝ) (hC : errorEnvelope G (field G a) dG dq ≤ C)
    (hlam : 0 ≤ lam) (hE : 0 ≤ E) (u : ι → F) :
    4*lam^2*E*‖∑ i, field G a i • u i‖^2 - C*lam*E*gradientEnergy u ≤
      2 * (∑ i, ∑ j, ∑ k, ((-lam*E*field G a k) * dG k i j) * ⟪u i,u j⟫_ℝ) -
      4 * (∑ i, ∑ j, ∑ k, (G i j * (-lam*E*dq j k-lam^2*E*a j*field G a k)) * ⟪u i,u k⟫_ℝ) := by
  rw [principal_identity]
  have hn : 0 ≤ gradientEnergy u := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hb := (gradientError_bound G (field G a) dG dq u).trans (mul_le_mul_of_nonneg_right hC hn)
  have hh := mul_le_mul_of_nonneg_left (abs_le.mp hb).1 (mul_nonneg hlam hE)
  nlinarith only [hh]

/-- Exact scale-matched Young bound; the gradient coefficient is lambda E
while the value coefficient is lambda^5 E. -/
theorem scaled_young (lam E C a b : ℝ) (hlam : 0 ≤ lam) (hE : 0 ≤ E) :
    2*C*lam^3*E*a*b ≤ lam*E*a^2+C^2*lam^5*E*b^2 := by
  have hh := mul_nonneg (mul_nonneg hlam hE) (sq_nonneg (a-C*lam^2*b))
  nlinarith only [hh]

/-- A cubic parameter polynomial has a coefficient bound independent of
lambda. This is the exact pattern of D(div q_phi). -/
theorem cubic_bound (A B C lam E : ℝ) (hlam : 1 ≤ lam) (hE : 0 ≤ E) :
    |E*(lam*A+lam^2*B+lam^3*C)| ≤ (|A|+|B|+|C|)*lam^3*E := by
  have hl : 0 ≤ lam := le_trans zero_le_one hlam
  have h12 : lam ≤ lam^2 := by nlinarith [mul_nonneg hl (sub_nonneg.mpr hlam)]
  have h23 : lam^2 ≤ lam^3 := by nlinarith [mul_nonneg (sq_nonneg lam) (sub_nonneg.mpr hlam)]
  have ht : |lam*A+lam^2*B+lam^3*C| ≤ lam*|A|+lam^2*|B|+lam^3*|C| := by
    calc
      _ ≤ |lam*A+lam^2*B|+|lam^3*C| := abs_add_le _ _
      _ ≤ (|lam*A|+|lam^2*B|)+|lam^3*C| := add_le_add (abs_add_le _ _) (le_refl _)
      _ = _ := by rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hl,
          abs_of_nonneg (sq_nonneg lam),abs_of_nonneg (pow_nonneg hl 3)]
  rw [abs_mul,abs_of_nonneg hE]
  apply (mul_le_mul_of_nonneg_left ht hE).trans
  have hb := add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right (h12.trans h23) (abs_nonneg A))
    (mul_le_mul_of_nonneg_right h23 (abs_nonneg B))) (le_refl (lam^3*|C|))
  have hh := mul_le_mul_of_nonneg_left hb hE
  nlinarith only [hh]

/-- Genuine finite mixed-term estimate for cubic coefficient polynomials,
with no test-dependent bound supplied. -/
theorem mixed_cubic_bound (A B C : ι → ℝ) (lam E : ℝ) (hlam : 1 ≤ lam) (hE : 0 ≤ E)
    (u : ι → F) (z : F) :
    |(-2:ℝ) * (∑ i, (E*(lam*A i+lam^2*B i+lam^3*C i)) * ⟪u i,z⟫_ℝ)| ≤
      lam*E*gradientEnergy u + (∑ i, (|A i|+|B i|+|C i|)^2)*lam^5*E*‖z‖^2 := by
  have hterm (i : ι) :
      2 * |(E*(lam*A i+lam^2*B i+lam^3*C i))*⟪u i,z⟫_ℝ| ≤
        lam*E*‖u i‖^2 + (|A i|+|B i|+|C i|)^2*lam^5*E*‖z‖^2 := by
    rw [abs_mul]
    have hh := mul_le_mul (cubic_bound (A i) (B i) (C i) lam E hlam hE)
      (abs_real_inner_le_norm (u i) z) (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)
    have hy := scaled_young lam E (|A i|+|B i|+|C i|) ‖u i‖ ‖z‖
      (le_trans zero_le_one hlam) hE
    nlinarith only [h2,hy]
  calc
    _ = 2 * |∑ i, (E*(lam*A i+lam^2*B i+lam^3*C i))*⟪u i,z⟫_ℝ| := by rw [abs_mul]; norm_num
    _ ≤ 2 * (∑ i, |(E*(lam*A i+lam^2*B i+lam^3*C i))*⟪u i,z⟫_ℝ|) :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ ≤ ∑ i, (lam*E*‖u i‖^2+(|A i|+|B i|+|C i|)^2*lam^5*E*‖z‖^2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun i _ => hterm i)
    _ = _ := by simp only [gradientEnergy,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul]
end IndexTheory.Index.FiniteGradientConvexification
#lint- only unusedArguments simpNF synTaut
