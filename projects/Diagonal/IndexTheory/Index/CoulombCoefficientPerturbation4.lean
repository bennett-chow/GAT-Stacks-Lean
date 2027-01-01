import IndexTheory.Index.FlatCoulombEnergy4
import Mathlib.Algebra.Order.Chebyshev
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace IndexTheory.Index.CoulombCoefficientPerturbation4
open MeasureTheory Set Filter FlatCoulombEnergy4 CoulombPrincipalSymbol4 MetricComplexTwoForm4
  FirstOrderGraphMollification
open scoped ContDiff Topology BigOperators

private theorem norm_three_sq_le {F : Type*} [NormedAddCommGroup F] (a b c : F) :
    ‖a+b+c‖^2 ≤ 3*(‖a‖^2+‖b‖^2+‖c‖^2) := by
  have hn : ‖a+b+c‖ ≤ ‖a‖+‖b‖+‖c‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hs := (sq_le_sq₀ (norm_nonneg (a+b+c)) (by positivity : 0≤‖a‖+‖b‖+‖c‖)).mpr hn
  nlinarith [sq_nonneg (‖a‖-‖b‖),sq_nonneg (‖a‖-‖c‖),sq_nonneg (‖b‖-‖c‖)]

private theorem norm_sum_apply_sq_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : Fin 4 → R4 →L[ℝ] F) (v : Fin 4 → R4) (eps : ℝ) (heps : 0≤eps)
    (hA : ∀ i, ‖A i‖≤eps) :
    ‖∑ i, A i (v i)‖^2 ≤ 4*eps^2*(∑ i, ‖v i‖^2) := by
  have hn : ‖∑ i, A i (v i)‖ ≤ eps*(∑ i, ‖v i‖) := by
    rw [Finset.mul_sum]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    exact ((A i).le_opNorm (v i)).trans (mul_le_mul_of_nonneg_right (hA i) (norm_nonneg _))
  have hs := (sq_le_sq₀ (norm_nonneg (∑ i, A i (v i))) (mul_nonneg heps (Finset.sum_nonneg (fun i _ => norm_nonneg (v i))))).mpr hn
  have hc : (∑ i, ‖v i‖)^2 ≤ 4*(∑ i, ‖v i‖^2) := by
    simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin 4 => ‖v i‖))
  have hmul := mul_le_mul_of_nonneg_left hc (sq_nonneg eps)
  nlinarith only [hs,hmul]

/-- Explicit absorption preparation for a coefficient perturbation of size
1/12 and a zeroth-order coefficient bounded by C. No operator estimate is an
input: the bound follows from finite sums, operator norms and Young's inequality. -/
theorem frozen_principal_sq_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A A₀ : Fin 4 → R4 →L[ℝ] F) (b : R4 →L[ℝ] F)
    (v : Fin 4 → R4) (s : R4) (C : ℝ) (hC : 0≤C)
    (hA : ∀ i, ‖A i-A₀ i‖≤(1/12:ℝ)) (hb : ‖b‖≤C) :
    ‖∑ i, A₀ i (v i)‖^2 ≤
      3*‖(∑ i, A i (v i))+b s‖^2+(1/12:ℝ)*(∑ i, ‖v i‖^2)+3*C^2*‖s‖^2 := by
  have herr := norm_sum_apply_sq_le (fun i => A i-A₀ i) v (1/12) (by norm_num) hA
  have hbn : ‖b s‖≤C*‖s‖ := (b.le_opNorm s).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg s))
  have hbs := (sq_le_sq₀ (norm_nonneg (b s)) (mul_nonneg hC (norm_nonneg s))).mpr hbn
  have hid : (∑ i, A₀ i (v i)) =
      ((∑ i, A i (v i))+b s)+(-(∑ i, (A i-A₀ i) (v i)))+(-(b s)) := by
    simp only [sub_apply,Finset.sum_sub_distrib]
    abel
  have hn := norm_three_sq_le ((∑ i, A i (v i))+b s)
    (-(∑ i, (A i-A₀ i) (v i))) (-(b s))
  rw [← hid] at hn
  simp only [norm_neg] at hn
  nlinarith only [hn,herr,hbs]

/-- A variable first-order operator near the exact flat Coulomb coefficients.
Its product target has the original max norm. -/
def operator
    (A : Fin 4 → R4 → R4 →L[ℝ] ℝ) (B : Fin 4 → R4 → R4 →L[ℝ] C6)
    (a₀ : R4 → R4 →L[ℝ] ℝ) (b₀ : R4 → R4 →L[ℝ] C6)
    (u : R4 → R4) (x : R4) : ℝ × C6 :=
  (firstOrder A a₀ coordinateDirection u x,firstOrder B b₀ coordinateDirection u x)

/-- Pointwise perturbation control in the SAME max product norm. The small
coefficient term remains visible and will be absorbed only after integration. -/
theorem pointwise_frozen_energy_bound
    (A : Fin 4 → R4 → R4 →L[ℝ] ℝ) (B : Fin 4 → R4 → R4 →L[ℝ] C6)
    (a₀ : R4 → R4 →L[ℝ] ℝ) (b₀ : R4 → R4 →L[ℝ] C6)
    (u : R4 → R4) (x : R4) (C : ℝ) (hC : 0≤C)
    (hA : ∀ i, ‖A i x-deltaCoefficient i‖≤(1/12:ℝ))
    (hB : ∀ i, ‖B i x-plusCoefficient i‖≤(1/12:ℝ))
    (ha₀ : ‖a₀ x‖≤C) (hb₀ : ‖b₀ x‖≤C) :
    |flatDelta u x|^2+2*‖flatDPlus u x‖^2 ≤
      9*‖operator A B a₀ b₀ u x‖^2 +
        (1/4:ℝ)*(∑ i, ‖fderiv ℝ u x (coordinateDirection i)‖^2)+9*C^2*‖u x‖^2 := by
  have hδ := frozen_principal_sq_bound (fun i => A i x) deltaCoefficient (a₀ x)
    (fun i => fderiv ℝ u x (coordinateDirection i)) (u x) C hC hA ha₀
  have hplus := frozen_principal_sq_bound (fun i => B i x) plusCoefficient (b₀ x)
    (fun i => fderiv ℝ u x (coordinateDirection i)) (u x) C hC hB hb₀
  have hfst := (sq_le_sq₀ (norm_nonneg (operator A B a₀ b₀ u x).1)
    (norm_nonneg (operator A B a₀ b₀ u x))).mpr (norm_fst_le _)
  have hsnd := (sq_le_sq₀ (norm_nonneg (operator A B a₀ b₀ u x).2)
    (norm_nonneg (operator A B a₀ b₀ u x))).mpr (norm_snd_le _)
  change ‖firstOrder A a₀ coordinateDirection u x‖^2≤_ at hfst
  change ‖firstOrder B b₀ coordinateDirection u x‖^2≤_ at hsnd
  change ‖flatDelta u x‖^2≤3*‖firstOrder A a₀ coordinateDirection u x‖^2+_+_ at hδ
  change ‖flatDPlus u x‖^2≤3*‖firstOrder B b₀ coordinateDirection u x‖^2+_+_ at hplus
  rw [Real.norm_eq_abs] at hδ
  nlinarith only [hδ,hplus,hfst,hsnd]

end IndexTheory.Index.CoulombCoefficientPerturbation4
#lint- only unusedArguments simpNF synTaut
