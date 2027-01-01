import IndexTheory.Index.CoulombBilinearCoordinates4
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.ScalarFrameVector4
open CoulombPrincipalSymbol4 FlatCoulombEnergy4
open scoped BigOperators
variable {X : Type*}

/-- A four-vector with the given actual scalar component functions. -/
def scalarVector (φ : Fin 4 → X → ℝ) (x : X) : R4 :=
  ∑ j, φ j x • coordinateDirection j

theorem scalarVector_apply (φ : Fin 4 → X → ℝ) (x : X) (j : Fin 4) :
    scalarVector φ x j = φ j x := by
  simp [scalarVector,coordinateDirection,Pi.single_apply]

variable [NormedAddCommGroup X] [NormedSpace ℝ X]
/-- Differentiation of the four-vector uses the true derivatives of its scalar
components, with no derivative matrix supplied as data. -/
theorem scalarVector_fderiv (φ : Fin 4 → X → ℝ) (x : X)
    (hφ : ∀ j, DifferentiableAt ℝ (φ j) x) (v : X) :
    fderiv ℝ (scalarVector φ) x v =
      ∑ j, fderiv ℝ (φ j) x v • coordinateDirection j := by
  unfold scalarVector
  rw [fderiv_fun_sum (fun j _ => (hφ j).smul_const (coordinateDirection j))]
  simp only [sum_apply,fderiv_smul_const (hφ _) _,ContinuousLinearMap.smulRight_apply]

/-- Finite scalar-to-vector assembly preserves smoothness. -/
theorem scalarVector_contDiff {n : WithTop ℕ∞} (φ : Fin 4 → X → ℝ)
    (hφ : ∀ j, ContDiff ℝ n (φ j)) : ContDiff ℝ n (scalarVector φ) := by
  apply ContDiff.sum
  intro j _
  exact (hφ j).smul contDiff_const

end IndexTheory.Index.ScalarFrameVector4
#print axioms IndexTheory.Index.ScalarFrameVector4.scalarVector_fderiv
#lint- only unusedArguments simpNF synTaut
