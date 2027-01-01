import IndexTheory.Index.CoulombFrozenFrameAlgebra4
import IndexTheory.Index.CoulombCoefficientPerturbation4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace IndexTheory.Index.FrozenGradientComparison4
open Set MeasureTheory CoulombPrincipalSymbol4 FlatCoulombEnergy4 FiniteFirstOrderEnergy
open scoped BigOperators ContDiff InnerProductSpace
variable {d : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

def comparisonConstant (E : R4 ≃L[ℝ] X) : ℝ :=
  4 * ∑ j : Fin d, ‖E.symm (EuclideanSpace.single j 1)‖^2

theorem comparisonConstant_nonneg (E : R4 ≃L[ℝ] X) : 0 ≤ comparisonConstant E := by
  unfold comparisonConstant
  positivity

/-- All original standard coordinate derivatives are controlled by the actual
frozen basis derivatives, using the explicit inverse linear equivalence. -/
theorem standard_gradient_sq_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (E : R4 ≃L[ℝ] X) (T : X →L[ℝ] F) :
    (∑ j : Fin d, ‖T (EuclideanSpace.single j 1)‖^2) ≤
      comparisonConstant E * (∑ k : Fin 4, ‖T (E (coordinateDirection k))‖^2) := by
  have hc : (∑ k : Fin 4, ‖T (E (coordinateDirection k))‖)^2 ≤
      4*(∑ k : Fin 4, ‖T (E (coordinateDirection k))‖^2) := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun k : Fin 4 => ‖T (E (coordinateDirection k))‖)
  have hj (j : Fin d) : ‖T (EuclideanSpace.single j 1)‖^2 ≤
      4*‖E.symm (EuclideanSpace.single j 1)‖^2*
        (∑ k : Fin 4, ‖T (E (coordinateDirection k))‖^2) := by
    have h := Spin4.DiracChartEstimate4.norm_apply_le_norm_mul_sum_coordinate
      (T.comp E.toContinuousLinearMap) (E.symm (EuclideanSpace.single j 1))
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] at h
    have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _)
      (Finset.sum_nonneg (fun _ _ => norm_nonneg _)))).mpr h
    have hm := mul_le_mul_of_nonneg_left hc (sq_nonneg ‖E.symm (EuclideanSpace.single j 1)‖)
    dsimp only [coordinateDirection] at hm ⊢
    nlinarith only [hs,hm]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hj j)
  exact hsum.trans_eq (by
    rw [← Finset.sum_mul,← Finset.mul_sum]
    rfl)

/-- The pointwise frozen-basis comparison gives an integrated bound on the
original Euclidean coordinate derivative energy. -/
theorem integral_standard_gradient_le (E : R4 ≃L[ℝ] X) (u : X → R4)
    (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u) :
    (∫ x, ∑ j : Fin d, ‖fderiv ℝ u x (EuclideanSpace.single j 1)‖^2) ≤
      comparisonConstant E *
        (∫ x, ∑ k : Fin 4, ‖fderiv ℝ u x (E (coordinateDirection k))‖^2) := by
  have hs : Integrable (fun x => ∑ j : Fin d,
      ‖fderiv ℝ u x (EuclideanSpace.single j 1)‖^2) volume := by
    apply integrable_finsetSum
    intro j _
    simpa only [real_inner_self_eq_norm_sq] using
      integrable_inner_derivatives u u hu hu huc (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)
  have hf : Integrable (fun x => ∑ k : Fin 4,
      ‖fderiv ℝ u x (E (coordinateDirection k))‖^2) volume := by
    apply integrable_finsetSum
    intro k _
    simpa only [real_inner_self_eq_norm_sq] using
      integrable_inner_derivatives u u hu hu huc (E (coordinateDirection k)) (E (coordinateDirection k))
  rw [← integral_const_mul]
  exact integral_mono hs (hf.const_mul _) (fun x => standard_gradient_sq_le E (fderiv ℝ u x))

end IndexTheory.Index.FrozenGradientComparison4
#print axioms IndexTheory.Index.FrozenGradientComparison4.integral_standard_gradient_le
#lint- only unusedArguments simpNF synTaut
