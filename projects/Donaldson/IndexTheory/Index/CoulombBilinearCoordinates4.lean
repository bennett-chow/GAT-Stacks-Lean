import IndexTheory.Index.FlatCoulombEnergy4
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.CoulombBilinearCoordinates4
open CoulombPrincipalSymbol4 FlatCoulombEnergy4 MetricComplexTwoForm4
open scoped BigOperators InnerProductSpace

theorem plusSymbol_swap (ξ a : R4) : plusSymbol ξ a = -plusSymbol a ξ := by
  unfold plusSymbol
  rw [← map_neg]
  congr 1
  ext p
  simp [imaginaryWedge,TwoFormRepresentation4.wedgeCoordinates]
  ring

/-- The physical symbol is real linear also in the differential covector. -/
def symbolFirst (a : R4) : R4 →L[ℝ] (ℝ × C6) :=
  (-innerSL ℝ a).prod (-plusSymbolLinear a)

theorem symbolFirst_apply (a ξ : R4) : symbolFirst a ξ = coulombSymbol ξ a := by
  apply Prod.ext
  · exact congrArg Neg.neg (real_inner_comm ξ a)
  · exact (plusSymbol_swap ξ a).symm

/-- Exact expansion of the actual symbol in the standard coordinate covectors. -/
theorem symbol_coordinate_expansion (ξ a : R4) :
    coulombSymbol ξ a = ∑ k : Fin 4, ξ k • coulombSymbol (coordinateDirection k) a := by
  have h := congrArg (symbolFirst a) ((EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr ξ)
  simp only [map_sum,map_smul,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply,
    symbolFirst_apply] at h
  exact h.symm

/-- Reorganizing the finite frame formula yields the true directional
principal part, retaining the original max product output. -/
theorem symbol_matrix_sum (A : Fin 4 → R4) :
    (∑ j : Fin 4, coulombSymbol (A j) (coordinateDirection j)) =
      ∑ k : Fin 4, coulombSymbol (coordinateDirection k)
        (∑ j : Fin 4, (A j) k • coordinateDirection j) := by
  simp_rw [symbol_coordinate_expansion (A _) (coordinateDirection _)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact (map_smul (coulombSymbol (coordinateDirection k)) ((A j) k) (coordinateDirection j)).symm

end IndexTheory.Index.CoulombBilinearCoordinates4
#print axioms IndexTheory.Index.CoulombBilinearCoordinates4.symbol_matrix_sum
#lint- only unusedArguments simpNF synTaut
