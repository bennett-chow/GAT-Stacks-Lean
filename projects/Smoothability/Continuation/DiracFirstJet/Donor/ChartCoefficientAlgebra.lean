import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-! Selected original chart coefficient definitions and identities. -/
noncomputable section

namespace IndexTheory.Index.ChartCoefficientAlgebra

open scoped BigOperators

variable {n : ℕ} {κ : Type*} [Fintype κ]
  {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The actual principal coefficient in coordinate direction `j`. -/
def principalCoefficient (W : κ → EuclideanSpace ℝ (Fin n))
    (L : κ → F →L[ℝ] G) (j : Fin n) : F →L[ℝ] G :=
  ∑ r, (W r j) • L r

/-- The actual zeroth-order coefficient from the supplied connection matrices. -/
def zeroOrderCoefficient (L : κ → F →L[ℝ] G) (B : κ → F →L[ℝ] F) :
    F →L[ℝ] G :=
  ∑ r, (L r).comp (B r)

theorem sum_directional_eq_coefficients
    (W : κ → EuclideanSpace ℝ (Fin n)) (L : κ → F →L[ℝ] G)
    (B : κ → F →L[ℝ] F) (T : EuclideanSpace ℝ (Fin n) →L[ℝ] F) (v : F) :
    (∑ r, L r (T (W r) + B r v)) =
      (∑ j, principalCoefficient W L j (T (EuclideanSpace.single j 1))) +
        zeroOrderCoefficient L B v := by
  have hT (r : κ) :
      T (W r) = ∑ j, (W r j) • T (EuclideanSpace.single j 1) := by
    have hw : W r = ∑ j, (W r j) • EuclideanSpace.single j 1 := by
      simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (W r)).symm
    calc
      T (W r) = T (∑ j, (W r j) • EuclideanSpace.single j 1) := congrArg T hw
      _ = _ := by simp only [map_sum, map_smul]
  simp only [map_add, Finset.sum_add_distrib, principalCoefficient,
    zeroOrderCoefficient, sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply]
  congr 1
  simp_rw [hT, map_sum, map_smul]
  exact Finset.sum_comm

section Coordinates

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem fderiv_comp_equiv_symm_apply (e : E ≃L[ℝ] V) (ψ : V → F) (y : V) (w : E) :
    fderiv ℝ (ψ ∘ e) (e.symm y) w = fderiv ℝ ψ y (e w) := by
  rw [e.comp_right_fderiv]
  simp only [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe]

end Coordinates

end IndexTheory.Index.ChartCoefficientAlgebra
