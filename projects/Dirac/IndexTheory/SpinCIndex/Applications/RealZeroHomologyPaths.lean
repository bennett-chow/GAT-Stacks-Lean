import IndexTheory.SpinCIndex.Applications.RealRelativeHomotopyComparison
import IndexTheory.SpinCIndex.Applications.IntegralRealHomology
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ZeroHomologyMaps

/-!
# Actual real H₀ maps and pointwise paths

Every real zero-chain represents a class. Actual coefficient-one vertices
span, so pointwise joined images suffice for equality on H₀. No continuous
choice of paths or connectedness assumption on the whole space is used.
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open DifferentialGeometry.Topology IndexTheory.DeRham
namespace IndexTheory.SpinCIndex.RealZeroHomologyPaths
open SingularRealRelativeHomology RealRelativeHomotopyComparison IntegralRealHomology
universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every actual real zero-chain is a cycle. -/
def realZeroCycleInclusion : (realChains X).X 0 →ₗ[ℝ]
    LinearMap.ker ((realChains X).sc 0).g.hom :=
  (LinearMap.id : (realChains X).X 0 →ₗ[ℝ] (realChains X).X 0).codRestrict
    (LinearMap.ker ((realChains X).sc 0).g.hom) (fun c => by
    change (realChains X).d 0 ((ComplexShape.down ℕ).next 0) c = 0
    rw [ChainComplex.next_nat_zero, (realChains X).shape 0 0 (by simp)]
    rfl)

/-- The actual homology class of a real zero-chain. -/
def realZeroChainClass : (realChains X).X 0 →ₗ[ℝ] (realChains X).homology 0 :=
  (moduleHomologyClass ((realChains X).sc 0)).comp realZeroCycleInclusion

theorem realZeroChainClass_surjective : Function.Surjective (realZeroChainClass (X := X)) := by
  intro a
  obtain ⟨c, hc⟩ := moduleHomologyClass_surjective ((realChains X).sc 0) a
  exact ⟨c.val, hc⟩

theorem realZeroChainClass_map (f : C(X, Y)) (c : (realChains X).X 0) :
    realHomologyMap 0 f (realZeroChainClass c) =
      realZeroChainClass ((realChainMap f).f 0 c) :=
  moduleHomologyClass_map
    ((HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℝ) (ComplexShape.down ℕ) 0).map
      (realChainMap f)) (realZeroCycleInclusion c)

/-- The same integral vertex or zero-chain has its actual real class. -/
theorem coefficientHomology_zeroChain (c : (integralSingularChains X).X 0) :
    coefficientHomology 0 (integralZeroChainClass c) =
      realZeroChainClass (coefficientChain 0 c) :=
  coefficientHomology_class 0 (integralZeroCycleInclusion c)

/-- Pointwise paths suffice for equality of the actual real H₀ maps. -/
theorem realHomologyMap_zero_eq_of_joined (f g : C(X, Y))
    (h : ∀ x, Joined (f x) (g x)) : realHomologyMap 0 f = realHomologyMap 0 g := by
  have hv (σ : integralSingularSimplex 0 X) :
      realHomologyMap 0 f (realZeroChainClass (coefficientChain 0 (integralSimplexChain 0 σ))) =
      realHomologyMap 0 g (realZeroChainClass (coefficientChain 0 (integralSimplexChain 0 σ))) := by
    rw [← coefficientHomology_zeroChain]
    have hf := coefficientHomology_natural 0 f (integralZeroChainClass (integralSimplexChain 0 σ))
    have hg := coefficientHomology_natural 0 g (integralZeroChainClass (integralSimplexChain 0 σ))
    change coefficientHomology 0 _ = realHomologyMap 0 f _ at hf
    change coefficientHomology 0 _ = realHomologyMap 0 g _ at hg
    rw [← hf, ← hg, integralSingularHomologyMap_zero_eq_of_joined f g h]
  have he : (realHomologyMap 0 f).comp realZeroChainClass =
      (realHomologyMap 0 g).comp realZeroChainClass := by
    let b := (Finsupp.basisSingleOne : Module.Basis (integralSingularSimplex 0 X) ℝ
      (integralSingularSimplex 0 X →₀ ℝ)).map
        (ssetChainRepr (TopCat.toSSet.obj (TopCat.of X)) 0).symm
    apply b.ext
    intro σ
    change realHomologyMap 0 f (realZeroChainClass
      ((ssetChainRepr (TopCat.toSSet.obj (TopCat.of X)) 0).symm (Finsupp.single σ 1))) =
      realHomologyMap 0 g (realZeroChainClass
      ((ssetChainRepr (TopCat.toSSet.obj (TopCat.of X)) 0).symm (Finsupp.single σ 1)))
    rw [ssetChainRepr_symm_single, ← coefficientChain_simplex]
    exact hv σ
  apply LinearMap.ext
  intro a
  obtain ⟨c, rfl⟩ := realZeroChainClass_surjective a
  exact LinearMap.congr_fun he c

end IndexTheory.SpinCIndex.RealZeroHomologyPaths
