import IndexTheory.SpinCIndex.Applications.SingularRealRelativeHomology
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Topology.Homotopy.Equiv

/-!
# Actual real relative homology under homotopy equivalences of pairs

This extends the existing real singular quotient-chain model. Maps retain
literal continuous maps and actual chain homotopies. The short exact sequence
of a pair proves relative bijectivity from ambient and subspace bijectivity.
No coefficient surjectivity, integral-to-real uniqueness, or dimension is assumed.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open DifferentialGeometry.Topology
namespace IndexTheory.SpinCIndex.RealRelativeHomotopyComparison
open SingularRealRelativeHomology
universe u
variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def realHomologyMap (n : ℕ) (f : C(X, Y)) :
    (realChains X).homology n →ₗ[ℝ] (realChains Y).homology n :=
  (HomologicalComplex.homologyMap (realChainMap f) n).hom

theorem realHomologyMap_id (n : ℕ) :
    realHomologyMap n (ContinuousMap.id X) = LinearMap.id :=
  congrArg ModuleCat.Hom.hom
    (((singularHomologyFunctor (ModuleCat.{u} ℝ) n).obj (ModuleCat.of ℝ (ULift.{u} ℝ))).map_id
      (TopCat.of X))

theorem realHomologyMap_comp (n : ℕ) (f : C(X, Y)) (g : C(Y, Z)) :
    realHomologyMap n (g.comp f) = (realHomologyMap n g).comp (realHomologyMap n f) :=
  congrArg ModuleCat.Hom.hom
    (((singularHomologyFunctor (ModuleCat.{u} ℝ) n).obj (ModuleCat.of ℝ (ULift.{u} ℝ))).map_comp
      (TopCat.ofHom f) (TopCat.ofHom g))

theorem realHomologyMap_homotopic (n : ℕ) {f g : C(X, Y)} (h : f.Homotopic g) :
    realHomologyMap n f = realHomologyMap n g := by
  obtain ⟨H⟩ := h
  exact congrArg ModuleCat.Hom.hom
    (@TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor (ModuleCat.{u} ℝ)
      _ _ _ (TopCat.of X) (TopCat.of Y) (TopCat.ofHom f) (TopCat.ofHom g) _ H
        (ModuleCat.of ℝ (ULift.{u} ℝ)) n)

def realHomologyHomotopyEquiv (n : ℕ) (e : ContinuousMap.HomotopyEquiv X Y) :
    (realChains X).homology n ≃ₗ[ℝ] (realChains Y).homology n where
  toLinearMap := realHomologyMap n e.toFun
  invFun := realHomologyMap n e.invFun
  left_inv a := by
    have h := (realHomologyMap_comp n e.toFun e.invFun).symm.trans
      ((realHomologyMap_homotopic n e.left_inv).trans (realHomologyMap_id n))
    exact LinearMap.congr_fun h a
  right_inv a := by
    have h := (realHomologyMap_comp n e.invFun e.toFun).symm.trans
      ((realHomologyMap_homotopic n e.right_inv).trans (realHomologyMap_id n))
    exact LinearMap.congr_fun h a

private theorem realChainMap_comp (f : C(X, Y)) (g : C(Y, Z)) :
    realChainMap (g.comp f) = realChainMap f ≫ realChainMap g :=
  ((singularChainComplexFunctor (ModuleCat.{u} ℝ)).obj
    (ModuleCat.of ℝ (ULift.{u} ℝ))).map_comp (TopCat.ofHom f) (TopCat.ofHom g)

/-- The actual short-exact-sequence map of original real singular chains. -/
def realRelativeSequenceMap (f : C(X, Y)) {A : Set X} {B : Set Y}
    (hf : Set.MapsTo f A B) : relativeRealSequence A ⟶ relativeRealSequence B where
  τ₁ := realChainMap (singularPairRestriction f hf)
  τ₂ := realChainMap f
  τ₃ := relativeRealChainMap f hf
  comm₁₂ := by
    change realChainMap (singularPairRestriction f hf) ≫
      realChainMap (singularSubspaceInclusion B) =
      realChainMap (singularSubspaceInclusion A) ≫ realChainMap f
    rw [← realChainMap_comp, ← realChainMap_comp]
    rfl
  comm₂₃ := (relativeRealChainMap_projection f hf).symm

theorem relativeRealHomologyMap_bijective_of_absolute_and_subspace
    (f : C(X, Y)) {A : Set X} {B : Set Y} (hf : Set.MapsTo f A B)
    (habs : ∀ n, Function.Bijective (realHomologyMap n f))
    (hsub : ∀ n, Function.Bijective (realHomologyMap n (singularPairRestriction f hf)))
    (n : ℕ) : Function.Bijective (relativeRealHomologyMap n f hf) := by
  have h₂ : QuasiIso (realChainMap f) := by
    rw [quasiIso_iff]
    intro k
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact (ConcreteCategory.isIso_iff_bijective _).mpr (habs k)
  have h₁ : QuasiIso (realChainMap (singularPairRestriction f hf)) := by
    rw [quasiIso_iff]
    intro k
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact (ConcreteCategory.isIso_iff_bijective _).mpr (hsub k)
  have : QuasiIso (relativeRealChainMap f hf) :=
    HomologicalComplex.HomologySequence.quasiIso_τ₃ (realRelativeSequenceMap f hf)
      (relativeRealSequence_shortExact A) (relativeRealSequence_shortExact B) h₁ h₂
  exact (ConcreteCategory.isIso_iff_bijective _).mp
    (inferInstanceAs (IsIso (HomologicalComplex.homologyMap (relativeRealChainMap f hf) n)))

end IndexTheory.SpinCIndex.RealRelativeHomotopyComparison
