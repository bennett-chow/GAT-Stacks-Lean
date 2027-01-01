import Continuation.SignatureRealCupDescent.All
import Smoothability.Realization.ProjectivePlane

/-! The cup-square in the actual projective plane detects its positive orientation. -/
noncomputable section
open CategoryTheory AlgebraicTopology TensorProduct DifferentialGeometry.Topology
open IndexTheory.Donaldson IndexTheory.DeRham IndexTheory.SpinCIndex
open IntegralRealSingularComparison IntegralRealCupPairing Smoothability Smoothability.Realization
open scoped Simplicial TensorProduct

example : ∃ u : integralSingularHomology 4 ProjectivePlane, IsFundamentalClass4 u ∧
    ∃ a : IntegralH2 ProjectivePlane, let z := integralRealSingularMap (1 ⊗ₜ[ℤ] a)
    ssetKroneckerPairing _ 4 (ssetCohomologyCup _ 2 2 4 rfl z z)
      (IntegralRealHomology.coefficientHomology 4 u) = 1 ∧
    ssetKroneckerPairing _ 4 (ssetCohomologyCup _ 2 2 4 rfl z z)
      (IntegralRealHomology.coefficientHomology 4 (-u)) = -1 := by
  obtain ⟨u, hu, e, he⟩ := projectivePlane_realizes_positive_unit
  let a := e.symm (fun _ => 1)
  have hv : intersectionForm u a a = 1 := by
    rw [he, show e a = fun _ => 1 from e.apply_symm_apply _, standardForm_apply]
    norm_num
  have hn : intersectionForm (-u) a a = -1 := by
    rw [intersectionForm_neg]
    change -(intersectionForm u a a) = -1
    rw [hv]
  refine ⟨u, hu, a, ?_⟩
  dsimp only
  rw [integralRealSingularMap_cup_pairing a a u, integralRealSingularMap_cup_pairing a a (-u),
    hv, hn]
  norm_num
