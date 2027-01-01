import IndexTheory.SpinCIndex.Applications.IntegralRealEvaluation
import IndexTheory.SpinCIndex.Applications.RealDualCohomology

/-!
# Actual coefficient change on integral degree-two cocycles

The target is real-valued cohomology of the original integer singular chain
short complex. Pointwise integer-to-real coefficient change is an actual
cocycle. The canonical evaluation inverse defines a map on original integral
classes, and the representative theorem proves it is precisely that cocycle
map. It commutes with the original continuous maps. Its real scalar extension
is bijective when actual integral H1 and H2 are finitely generated.

This identifies the coefficient map into the real dual of integer chains.
Identifying this target with the project's original real singular cohomology
and then with smooth singular cohomology is still a separate requirement.
No fundamental class, orientation, Chern class or index is constructed here.
-/

noncomputable section
open CategoryTheory TensorProduct
open DifferentialGeometry.Topology IndexTheory.Donaldson
namespace IndexTheory.SpinCIndex.IntegralRealCochainMap
universe u
variable {X : Type u} [TopologicalSpace X]

private def coefficientReal : integralSingularCoefficients.{u} →ₗ[ℤ] ℝ :=
  (Int.castAddHom ℝ).toIntLinearMap.comp
    (ULift.moduleEquiv : integralSingularCoefficients.{u} ≃ₗ[ℤ] ℤ).toLinearMap

/-- Apply the integer-to-real coefficient map to the original cocycle. -/
def realCoefficientCocycleTwo
    (φ : LinearMap.ker ((integralSingularCochains X).sc 2).g.hom) :
    LinearMap.ker (RealDualCohomology.realDual ((integralSingularChains X).sc 2)).g.hom := by
  refine ⟨coefficientReal.comp (show integralSingularCochain 2 X from φ.val), ?_⟩
  apply LinearMap.ext
  intro c
  let e := (integralSingularChains X).xPrevIso (i := 3) (j := 2) rfl
  have hp := φ.property
  change integralSingularCoboundary X 2 ((ComplexShape.up ℕ).next 2) φ.val = 0 at hp
  rw [CochainComplex.next] at hp
  have h := LinearMap.congr_fun hp (e.hom c)
  change coefficientReal ((show integralSingularCochain 2 X from φ.val)
    ((integralSingularChains X).dTo 2 c)) = 0
  erw [(integralSingularChains X).dTo_eq (i := 3) rfl]
  change coefficientReal ((show integralSingularCochain 2 X from φ.val)
    ((integralSingularChains X).d 3 2 (e.hom c))) = 0
  change (show integralSingularCochain 2 X from φ.val)
    ((integralSingularChains X).d 3 2 (e.hom c)) = 0 at h
  rw [h, map_zero]

private def castEvaluation : IntegralH2 X →ₗ[ℤ] (integralSingularHomology 2 X →ₗ[ℤ] ℝ) where
  toFun a := (Int.castAddHom ℝ).toIntLinearMap.comp (capEvaluationLinearMap 2 a)
  map_add' a b := by ext z; simp
  map_smul' n a := by ext z; simp

/-- Pointwise evaluation is the actual integer-to-real cast. -/
theorem realCoefficientCocycleTwo_apply
    (φ : LinearMap.ker ((integralSingularCochains X).sc 2).g.hom)
    (c : (integralSingularChains X).X 2) :
    (show (integralSingularChains X).X 2 →ₗ[ℤ] ℝ from (realCoefficientCocycleTwo φ).val) c =
      (((show integralSingularCochain 2 X from φ.val) c).down : ℝ) := rfl

/-- Canonical evaluation inverse; the representative law below identifies coefficient change. -/
def realCoefficientMapTwo : IntegralH2 X →ₗ[ℤ]
    (RealDualCohomology.realDual ((integralSingularChains X).sc 2)).homology :=
  ((RealDualCohomology.evaluationEquiv ((integralSingularChains X).sc 2)).symm.toLinearMap.restrictScalars ℤ).comp
    castEvaluation

/-- Evaluation retains the original cap/augmentation normalization. -/
theorem realCoefficientMapTwo_evaluation (a : IntegralH2 X)
    (z : integralSingularHomology 2 X) :
    RealDualCohomology.evaluation ((integralSingularChains X).sc 2)
      (realCoefficientMapTwo a) z = (capEvaluation 2 a z : ℝ) := by
  change RealDualCohomology.evaluationEquiv ((integralSingularChains X).sc 2)
    ((RealDualCohomology.evaluationEquiv ((integralSingularChains X).sc 2)).symm _) z = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- The descended map sends each original cocycle to its pointwise real cocycle. -/
theorem realCoefficientMapTwo_class
    (φ : LinearMap.ker ((integralSingularCochains X).sc 2).g.hom) :
    realCoefficientMapTwo (moduleHomologyClass ((integralSingularCochains X).sc 2) φ) =
      moduleHomologyClass (RealDualCohomology.realDual ((integralSingularChains X).sc 2))
        (realCoefficientCocycleTwo φ) := by
  apply RealDualCohomology.evaluation_injective
  ext a
  obtain ⟨z, rfl⟩ := moduleHomologyClass_surjective ((integralSingularChains X).sc 2) a
  erw [realCoefficientMapTwo_evaluation, capEvaluation_class,
    RealDualCohomology.evaluation_class]
  rfl

/-- Coefficient change commutes with the original continuous-map pullback. -/
theorem realCoefficientMapTwo_natural
    {Y : Type u} [TopologicalSpace Y] (f : C(X, Y)) (a : IntegralH2 Y) :
    ShortComplex.homologyMap (RealDualCohomology.realDualMap
      ((HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) 2).map
        (integralSingularChainMap f))) (realCoefficientMapTwo a) =
      realCoefficientMapTwo (integralSingularCohomologyMap 2 f a) := by
  apply RealDualCohomology.evaluation_injective
  ext z
  rw [RealDualCohomology.evaluation_natural]
  erw [realCoefficientMapTwo_evaluation, realCoefficientMapTwo_evaluation]
  change (capEvaluation 2 a (integralSingularHomologyMap 2 f z) : ℝ) =
    (capEvaluation 2 (integralSingularCohomologyMap 2 f a) z : ℝ)
  exact congrArg (fun n : ℤ => (n : ℝ)) (capEvaluation_natural 2 f a z).symm

/-- Real-linear scalar extension of the same coefficient map. -/
def realifiedCoefficientTwo : ℝ ⊗[ℤ] IntegralH2 X →ₗ[ℝ]
    (RealDualCohomology.realDual ((integralSingularChains X).sc 2)).homology :=
  realCoefficientMapTwo.liftBaseChange ℝ

/-- The extended map has its defining pure-tensor action. -/
theorem realifiedCoefficientTwo_tmul (r : ℝ) (a : IntegralH2 X) :
    realifiedCoefficientTwo (r ⊗ₜ[ℤ] a) = r • realCoefficientMapTwo a := rfl

/-- Finite integral H1 and H2 make this actual coefficient map bijective. -/
theorem realifiedCoefficientTwo_bijective
    [Module.Finite ℤ (integralSingularHomology 1 X)]
    [Module.Finite ℤ (integralSingularHomology 2 X)] :
    Function.Bijective (realifiedCoefficientTwo (X := X)) := by
  have he : (RealDualCohomology.evaluationEquiv ((integralSingularChains X).sc 2)).toLinearMap.comp
      realifiedCoefficientTwo = IntegralRealEvaluation.realifiedEvaluationTwoEquiv.toLinearMap := by
    apply LinearMap.ext
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul r a =>
      ext z
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      change RealDualCohomology.evaluation ((integralSingularChains X).sc 2)
        (r • realCoefficientMapTwo a) z = _
      rw [map_smul]
      change r * RealDualCohomology.evaluation ((integralSingularChains X).sc 2)
        (realCoefficientMapTwo a) z = _
      erw [realCoefficientMapTwo_evaluation, IntegralRealEvaluation.realifiedEvaluationTwoEquiv_tmul]
    | add a b ha hb =>
      change _ = IntegralRealEvaluation.realifiedEvaluationTwoEquiv (a + b)
      simp_all
      rfl
  have hb := IntegralRealEvaluation.realifiedEvaluationTwoEquiv (X := X) |>.bijective
  change Function.Bijective IntegralRealEvaluation.realifiedEvaluationTwoEquiv.toLinearMap at hb
  rw [← he] at hb
  exact Function.Bijective.of_comp_left
    (f := RealDualCohomology.evaluationEquiv ((integralSingularChains X).sc 2))
    (g := realifiedCoefficientTwo) hb
    (RealDualCohomology.evaluationEquiv ((integralSingularChains X).sc 2)).injective

end IndexTheory.SpinCIndex.IntegralRealCochainMap
