import Continuation.SignatureRealCup.Homology
import Continuation.SignatureRealCup.CupCochain
import Continuation.DeterminantComparison.Donor.IntegralRealSingularComparison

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
    (ssetCupTo (p + q) rfl (coefficientCochain p φ) (coefficientCochain q ψ))).restrictScalars
    ℤ).comp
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

private theorem coefficientCocycleTwo_val
    (φ : LinearMap.ker ((integralSingularCochains X).sc 2).g.hom) :
    (IntegralRealSingularComparison.realDualToSingularCocycle
      (IntegralRealCochainMap.realCoefficientCocycleTwo φ)).val =
        coefficientCochain 2 φ.val := by
  funext σ
  rw [IntegralRealSingularComparison.realDualToSingularCocycle_apply,
    IntegralRealCochainMap.realCoefficientCocycleTwo_apply]
  rfl

/-- Bilinear real scaling of two independent integral input cochains preserves the
same ordered front/back cup evaluation on every original integral chain. -/
theorem coefficientCochain_cup_kronecker_smul (p q : ℕ) (r s : ℝ)
    (φ : integralSingularCochain p X) (ψ : integralSingularCochain q X)
    (c : (integralSingularChains X).X (p + q)) :
    ssetKronecker _ (p + q)
      (ssetCupTo (p + q) rfl (r • coefficientCochain p φ) (s • coefficientCochain q ψ))
      (IntegralRealHomology.coefficientChain (p + q) c) =
        (r * s) * ((ψ (integralSingularCapProduct p q φ c)).down : ℝ) := by
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, coefficientCochain_cup_kronecker]
  ring

/-- On representatives of any two integral H² classes and any integral degree-four
class, real front/back cup evaluation gives the actual double-cap intersection form. -/
theorem realCoefficientCocycleTwo_cup_intersection
    (φ ψ : LinearMap.ker ((integralSingularCochains X).sc 2).g.hom)
    (c : LinearMap.ker ((integralSingularChains X).sc 4).g.hom) :
    ssetKronecker _ 4
      (ssetCupTo 4 rfl
        (IntegralRealSingularComparison.realDualToSingularCocycle
          (IntegralRealCochainMap.realCoefficientCocycleTwo φ)).val
        (IntegralRealSingularComparison.realDualToSingularCocycle
          (IntegralRealCochainMap.realCoefficientCocycleTwo ψ)).val)
      (IntegralRealHomology.coefficientChain 4 c.val) =
        (intersectionForm (moduleHomologyClass _ c)
          (moduleHomologyClass _ φ) (moduleHomologyClass _ ψ) : ℝ) := by
  rw [coefficientCocycleTwo_val, coefficientCocycleTwo_val]
  erw [coefficientCochain_cup_kronecker 2 2 φ.val ψ.val c.val]
  change _ = (capEvaluation 2 (moduleHomologyClass _ ψ)
    (integralSingularCohomologyCapProduct 2 2 (moduleHomologyClass _ φ)
      (moduleHomologyClass _ c)) : ℝ)
  erw [integralSingularCohomologyCapProduct_class 2 2 φ c, capEvaluation_class 2 ψ]
  rfl

end IndexTheory.SpinCIndex.IntegralRealCupPairing
