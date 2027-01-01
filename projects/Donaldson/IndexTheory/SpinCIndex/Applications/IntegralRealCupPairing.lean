import IndexTheory.SpinCIndex.Applications.IntegralRealHomology
import IndexTheory.SpinCIndex.Applications.IntegralRealSingularComparison
import IndexTheory.DeRham.SSetCupProduct

/-!
# The original integral cap pairing and actual real cup evaluation

The Alexander–Whitney front/back simplex formulas identify the actual real
cup evaluation with the original integral cap evaluation. This fixes the
order and normalization on the original chain carriers before descending to
homology. No finiteness, manifold, orientation or fundamental-class assumption
is used.
-/

noncomputable section
open CategoryTheory AlgebraicTopology TensorProduct
open scoped Simplicial
open DifferentialGeometry.Topology IndexTheory.Donaldson IndexTheory.DeRham
namespace IndexTheory.SpinCIndex.IntegralRealCupPairing
universe u
variable {X : Type u} [TopologicalSpace X]

/-- Original integer cochain evaluation, with coefficients cast to the reals. -/
def coefficientCochain (n : ℕ) (φ : integralSingularCochain n X) :
    SSetCochain (TopCat.toSSet.obj (TopCat.of X)) n :=
  fun σ => ((φ (integralSimplexChain n σ)).down : ℝ)

private def coefficientValue (n : ℕ) (φ : integralSingularCochain n X) :
    (integralSingularChains X).X n →ₗ[ℤ] ℝ :=
  (Int.castAddHom ℝ).toIntLinearMap.comp
    ((ULift.moduleEquiv : integralSingularCoefficients ≃ₗ[ℤ] ℤ).toLinearMap.comp φ)

/-- The coefficient-changed cochain evaluates the coefficient-changed chain literally. -/
theorem coefficientCochain_kronecker (n : ℕ) (φ : integralSingularCochain n X)
    (c : (integralSingularChains X).X n) :
    ssetKronecker _ n (coefficientCochain n φ)
      (IntegralRealHomology.coefficientChain n c) = ((φ c).down : ℝ) := by
  let L := ((ssetKronecker _ n (coefficientCochain n φ)).restrictScalars ℤ).comp
    (IntegralRealHomology.coefficientChain n)
  have h : L = coefficientValue n φ := by
    apply (integralSingularChainBasis n X).ext
    intro σ
    change ssetKronecker _ n (coefficientCochain n φ)
      (IntegralRealHomology.coefficientChain n ((integralSingularChainBasis n X) σ)) = _
    rw [integralSingularChainBasis_apply, IntegralRealHomology.coefficientChain_simplex,
      ssetKronecker_ι, one_mul]
    rfl
  exact LinearMap.congr_fun h c

/-- Front/back cup evaluation is the same ordered integral cap evaluation. -/
theorem coefficientCochain_cup_kronecker (p q : ℕ)
    (φ : integralSingularCochain p X) (ψ : integralSingularCochain q X)
    (c : (integralSingularChains X).X (p + q)) :
    ssetKronecker _ (p + q)
      (ssetCupTo (p + q) rfl (coefficientCochain p φ) (coefficientCochain q ψ))
      (IntegralRealHomology.coefficientChain (p + q) c) =
        ((ψ (integralSingularCapProduct p q φ c)).down : ℝ) := by
  let L := ((ssetKronecker _ (p + q)
    (ssetCupTo (p + q) rfl (coefficientCochain p φ) (coefficientCochain q ψ))).restrictScalars ℤ).comp
      (IntegralRealHomology.coefficientChain (p + q))
  let R := (coefficientValue q ψ).comp (integralSingularCapProduct p q φ)
  have h : L = R := by
    apply (integralSingularChainBasis (p + q) X).ext
    intro σ
    change ssetKronecker _ (p + q)
      (ssetCupTo (p + q) rfl (coefficientCochain p φ) (coefficientCochain q ψ))
      (IntegralRealHomology.coefficientChain (p + q)
        ((integralSingularChainBasis (p + q) X) σ)) = _
    rw [integralSingularChainBasis_apply, IntegralRealHomology.coefficientChain_simplex,
      ssetKronecker_ι, one_mul, ssetCupTo_apply]
    change _ = ((ψ (integralSingularCapProduct p q φ (integralSimplexChain (p + q) σ))).down : ℝ)
    rw [integralSingularCapProduct_simplex, map_zsmul]
    simp only [zsmul_eq_mul, ULift.mul_down, ULift.down_intCast, Int.cast_mul]
    rfl
  exact LinearMap.congr_fun h c

private theorem moduleHomologyClass_eq_ssetCycleClass (n : ℕ)
    (c : LinearMap.ker ((ssetChains (TopCat.toSSet.obj (TopCat.of X))).sc n).g.hom) :
    moduleHomologyClass ((ssetChains (TopCat.toSSet.obj (TopCat.of X))).sc n) c =
      ssetCycleClass n c := by
  let C := ssetChains (TopCat.toSSet.obj (TopCat.of X))
  apply (ModuleCat.mono_iff_injective (C.homologyι n)).mp inferInstance
  erw [ssetCycleClass_homologyι]

private theorem coefficientCocycleTwo_val
    (φ : LinearMap.ker ((integralSingularCochains X).sc 2).g.hom) :
    (IntegralRealSingularComparison.realDualToSingularCocycle
      (IntegralRealCochainMap.realCoefficientCocycleTwo φ)).val =
        coefficientCochain 2 φ.val := by
  funext σ
  rw [IntegralRealSingularComparison.realDualToSingularCocycle_apply,
    IntegralRealCochainMap.realCoefficientCocycleTwo_apply]
  rfl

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
  change ssetKronecker _ 4
    (ssetCupTo 4 rfl _ _)
    (IntegralRealHomology.coefficientChain 4 c.val) = _
  rw [coefficientCocycleTwo_val, coefficientCocycleTwo_val]
  erw [coefficientCochain_cup_kronecker 2 2 φ.val ψ.val c.val]
  change _ = (capEvaluation 2 (moduleHomologyClass _ ψ)
    (integralSingularCohomologyCapProduct 2 2 (moduleHomologyClass _ φ)
      (moduleHomologyClass _ c)) : ℝ)
  erw [integralSingularCohomologyCapProduct_class 2 2 φ c,
    capEvaluation_class 2 ψ]
  rfl

end IndexTheory.SpinCIndex.IntegralRealCupPairing
