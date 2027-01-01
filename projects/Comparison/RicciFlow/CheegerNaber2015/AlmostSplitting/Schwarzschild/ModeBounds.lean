/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.ModeEnergy

/-! # Quantitative bounds for the contracted scalar-mode energies -/

noncomputable section

namespace DifferentialGeometry.Schwarzschild.Polar

def gramPerturbationBound (m r t : ℝ) := 4*m*r + 4*m^2*(r^2+t^2)

private theorem gram_perturbation {m r c c' A A' : ℝ} (hm : 0 < m) (hr : m ≤ r)
    (hc : |c| ≤ m) (hc' : |c'| ≤ m) (hA : |A| ≤ 1) (hA' : |A'| ≤ 1)
    (t B C B' C' : ℝ) :
    |modeGram m c c' r t A B C A' B' C' - modeGram m 0 0 r t A B C A' B' C'| ≤
      gramPerturbationBound m r t := by
  let f := radialFactor m r
  let d := primitiveSlope m r
  have hrpos := hm.trans_le hr
  have hf := radialFactor_mem_unitInterval hm hr
  have hd := primitiveSlope_bounds hm hr
  have hF : |f| ≤ 1 := (abs_of_nonneg hf.1).trans_le hf.2
  have hD : |d| ≤ 2*r := (abs_of_nonneg hd.1).trans_le hd.2
  have hp (u v : ℝ) (u₁ : |u| ≤ m) (v₁ : |v| ≤ 1) : |f*u*d*v| ≤ 2*m*r := by
    simp only [abs_mul]
    calc
      _ ≤ 1*m*(2*r)*1 := by gcongr
      _ = _ := by ring
  have hq : |c*c'*(f*d^2+4*t^2)| ≤ 4*m^2*(r^2+t^2) := by
    have hn : 0 ≤ f*d^2+4*t^2 := add_nonneg (mul_nonneg hf.1 (sq_nonneg _)) (by positivity)
    rw [abs_mul,abs_mul,abs_of_nonneg hn]
    calc
      _ ≤ m*m*(1*(2*r)^2+4*t^2) := by
        gcongr <;> first | exact hf.2 | exact hd.2 | exact hd.1
      _ = _ := by ring
  have he : modeGram m c c' r t A B C A' B' C' - modeGram m 0 0 r t A B C A' B' C' =
      -(f*c*d*A') - (f*c'*d*A) + c*c'*(f*d^2 + 4*t^2) := by
    dsimp [modeGram,f,d]; ring
  rw [he]
  calc
    _ ≤ (|-(f*c*d*A')| + |f*c'*d*A|) + |c*c'*(f*d^2+4*t^2)| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)
    _ ≤ (2*m*r + 2*m*r) + 4*m^2*(r^2+t^2) := by rw [abs_neg]; gcongr <;> apply hp <;> assumption
    _ = _ := by unfold gramPerturbationBound; ring

theorem gram_error_bound {m r c c' A B C A' B' C' : ℝ} (hm : 0 < m) (hr : m ≤ r)
    (hc : |c| ≤ m) (hc' : |c'| ≤ m)
    (hU : A ^ 2 + B ^ 2 + C ^ 2 = 1) (hU' : A' ^ 2 + B' ^ 2 + C' ^ 2 = 1) (t : ℝ) :
    |modeGram m c c' r t A B C A' B' C' - (A*A'+B*B'+C*C')| ≤
      m/r + gramPerturbationBound m r t := by
  have hA : |A| ≤ 1 := by nlinarith [sq_abs A,sq_nonneg B,sq_nonneg C,abs_nonneg A]
  have hA' : |A'| ≤ 1 := by nlinarith [sq_abs A',sq_nonneg B',sq_nonneg C',abs_nonneg A']
  have h := gram_perturbation hm hr hc hc' hA hA' t B C B' C'
  have h₀ : |modeGram m 0 0 r t A B C A' B' C' - (A*A'+B*B'+C*C')| ≤ m/r := by
    simpa [modeGram,mul_assoc] using unperturbed_gram_error_le hm hr hU hU'
  exact (abs_sub_le _ (modeGram m 0 0 r t A B C A' B' C') _).trans
    ((add_le_add h h₀).trans_eq (add_comm _ _))

theorem grad_square_bound {m r c A B C : ℝ} (hm : 0 < m) (hr : m ≤ r) (hc : |c| ≤ m)
    (hU : A ^ 2 + B ^ 2 + C ^ 2 = 1) (t : ℝ) :
    modeGram m c c r t A B C A B C ≤ 1 + gramPerturbationBound m r t := by
  have hA : |A| ≤ 1 := by nlinarith [sq_abs A,sq_nonneg B,sq_nonneg C,abs_nonneg A]
  have h := gram_perturbation hm hr hc hc hA hA t B C B C
  have h₀ : modeGram m 0 0 r t A B C A B C ≤ 1 := by
    simpa [modeGram,mul_assoc,pow_two] using unperturbed_direction_gradient_sq_le hm hr hU
  linarith [(abs_le.mp h).2]

theorem hessian_energy_bound {m r c A B C : ℝ} (hm : 0 < m) (hr : m ≤ r) (hc : |c| ≤ m)
    (hU : A ^ 2 + B ^ 2 + C ^ 2 = 1) : modeEnergy m c r A B C ≤ 2*(m/r^2)^2 + 40*m^2 := by
  let p := m/(2*r^2)
  let f := radialFactor m r
  let d := primitiveSlope m r
  let P := f*(2/3*(1-m^2/r^2)) + m/r^2*d/2
  let Q := m/r^2*d/2
  let S := f*d/r
  have hs : P^2 + Q^2 + 2*S^2 ≤ 16 := (primitive_hessian_diagonal_bounds hm hr).2.2.2
  have hF : 0 ≤ f := (radialFactor_mem_unitInterval hm hr).1
  have hcs : c^2 ≤ m^2 := by
    nlinarith [sq_abs c,mul_nonneg (sub_nonneg.mpr hc) (by positivity : 0 ≤ m+|c|)]
  have hTail : 0 ≤ f*p^2*(B^2+C^2) := by positivity
  calc
    _ ≤ 2*modeHessianSq m r A B C + 2*c^2*(P^2 + Q^2 + 2*S^2 + 4) := by
      change (p*A-c*P)^2 + (p*A-c*Q)^2 + 2*(-p*A-c*S)^2 + (2*c)^2 +
        2*f*p^2*(B^2+C^2) ≤ 2*(p^2*(4*A^2 + 2*f*(B^2+C^2))) + _
      nlinarith only [sq_nonneg (p*A+c*P),sq_nonneg (p*A+c*Q),sq_nonneg (-p*A+c*S),
        hTail,sq_nonneg c]
    _ ≤ 2*(m/r^2)^2 + 2*m^2*(16+4) := by
      gcongr
      · exact modeHessianSq_le hm hr hU
    _ = _ := by ring

end DifferentialGeometry.Schwarzschild.Polar
