import Continuation.SignatureRealCup.Pairing
import Continuation.SignatureRealCupDescent.CupDescent
import Continuation.SignatureRealCupDescent.Kronecker
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct

/-! The real singular cup product on the given integral homology class. -/
noncomputable section
open CategoryTheory AlgebraicTopology TensorProduct
open scoped Simplicial TensorProduct
open DifferentialGeometry.Topology IndexTheory.Donaldson IndexTheory.DeRham
namespace IndexTheory.SpinCIndex.IntegralRealCupPairing
universe u
variable {X : Type u} [TopologicalSpace X]

private theorem moduleHomologyClass_eq_ssetCycleClass (n : ℕ)
    (c : LinearMap.ker ((ssetChains (TopCat.toSSet.obj (TopCat.of X))).sc n).g.hom) :
    moduleHomologyClass ((ssetChains (TopCat.toSSet.obj (TopCat.of X))).sc n) c =
      ssetCycleClass n c := by
  let C := ssetChains (TopCat.toSSet.obj (TopCat.of X))
  apply (ModuleCat.mono_iff_injective (C.homologyι n)).mp inferInstance
  erw [ssetCycleClass_homologyι]

/-- The cup pairing of actual coefficient images is the original integral
intersection form, on every pair of classes and every supplied degree-four class. -/
theorem integralRealSingularMap_cup_pairing
    (a b : IntegralH2 X) (u : integralSingularHomology 4 X) :
    ssetKroneckerPairing _ 4
      (ssetCohomologyCup _ 2 2 4 rfl
        (IntegralRealSingularComparison.integralRealSingularMap (1 ⊗ₜ[ℤ] a))
        (IntegralRealSingularComparison.integralRealSingularMap (1 ⊗ₜ[ℤ] b)))
      (IntegralRealHomology.coefficientHomology 4 u) =
        (intersectionForm u a b : ℝ) := by
  obtain ⟨φ, rfl⟩ := moduleHomologyClass_surjective ((integralSingularCochains X).sc 2) a
  obtain ⟨ψ, rfl⟩ := moduleHomologyClass_surjective ((integralSingularCochains X).sc 2) b
  obtain ⟨c, rfl⟩ := moduleHomologyClass_surjective ((integralSingularChains X).sc 4) u
  rw [IntegralRealSingularComparison.integralRealSingularMap_class,
    IntegralRealSingularComparison.integralRealSingularMap_class,
    ssetCohomologyCup_ssetCocycleClass]
  erw [IntegralRealHomology.coefficientHomology_class 4 c]
  rw [moduleHomologyClass_eq_ssetCycleClass 4 (IntegralRealHomology.coefficientCycle 4 c)]
  erw [ssetKroneckerPairing_apply 4 _ (IntegralRealHomology.coefficientCycle 4 c)]
  exact realCoefficientCocycleTwo_cup_intersection φ ψ c

/-- The full real scalar extension of the given integral form agrees on every pair
of inputs with the actual real singular cup evaluated on the coefficient-changed class. -/
theorem integralRealSingularMap_cup_pairing_baseChange
    (u : integralSingularHomology 4 X) (a b : ℝ ⊗[ℤ] IntegralH2 X) :
    ssetKroneckerPairing _ 4
      (ssetCohomologyCup _ 2 2 4 rfl
        (IntegralRealSingularComparison.integralRealSingularMap a)
        (IntegralRealSingularComparison.integralRealSingularMap b))
      (IntegralRealHomology.coefficientHomology 4 u) = (intersectionForm u).baseChange ℝ a b := by
  induction a using TensorProduct.inductionOn with
  | add a a' ha ha' => simp only [map_add, LinearMap.add_apply, ha, ha']
  | tmul r a =>
    induction b using TensorProduct.inductionOn with
    | add b b' hb hb' => simp only [map_add, LinearMap.add_apply, hb, hb']
    | tmul s b =>
      rw [LinearMap.BilinForm.baseChange_tmul, TensorProduct.tmul_eq_smul_one_tmul r a,
        TensorProduct.tmul_eq_smul_one_tmul s b]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul,
        zsmul_eq_mul, integralRealSingularMap_cup_pairing]
      ring

end IndexTheory.SpinCIndex.IntegralRealCupPairing
