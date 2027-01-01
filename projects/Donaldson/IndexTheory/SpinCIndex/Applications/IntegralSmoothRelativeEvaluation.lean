import IndexTheory.SpinCIndex.Applications.IntegralSmoothCohomologyMap
import IndexTheory.SpinCIndex.Applications.IntegralSmoothRelativeSimplex
import IndexTheory.DeRham.LocalRelativeHomologyComparison
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeCapToAbsoluteHomology
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ZeroAugmentation

/-!
# Relative coefficient change preserves the original cap evaluation

The existing smooth relative Kronecker pairing is computed from the literal
original integer cochain on the same smooth simplex. Independently, the
original integral cap product followed by its H0 augmentation is that same
integer value. The comparison descends to every original relative cohomology
class, with the actual coefficient-one relative simplex retained.
No orientation, compactness, connectedness or index theorem is an input.
-/

noncomputable section
open Set CategoryTheory DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.IntegralSmoothRelativeEvaluation
open IndexTheory.DeRham IntegralSmoothCohomologyMap IntegralSmoothCochainMap
open IntegralSmoothRelativeSimplex
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem relativeMap_pairing_simplex (A : Set M) (k : ℕ)
    (φ : LinearMap.ker ((integralRelativeCochains A).sc k).g.hom)
    (σ : SmoothSimplex I M k) (hσ : Finsupp.single σ 1 ∈ locRelCycles I A k) :
    relKroneckerPairing I M A k
      (relativeMap I A k (moduleHomologyClass ((integralRelativeCochains A).sc k) φ))
      (locRelHomologyEquiv I A k (locRelClass I A k ⟨Finsupp.single σ 1,hσ⟩)) =
      coefficientReal (DFunLike.coe (F := integralSingularCochain k M)
        ((integralRelativeCochainInclusion A).f k φ.val)
        (integralSimplexChain k σ.toSingularSimplex)) := by
  rw [relativeMap_class, locRelHomologyEquiv_locRelClass, relKroneckerPairing_apply]
  have h := relKroneckerChain_mk A k (relativeCocycleMap I A k φ).val (Finsupp.single σ 1)
  rw [kroneckerChain_single, one_mul] at h
  exact h


/-- Homological augmentation is the sum of the actual coefficients of the same zero-chain. -/
theorem augmentation_zeroChain {X : Type*} [TopologicalSpace X]
    (c : (integralSingularChains X).X 0) :
    integralZeroAugmentation (integralZeroChainClass c) = integralSingularAugmentation c := by
  have h : integralZeroAugmentation.comp (integralZeroChainClass (X := X)) =
      integralSingularAugmentation := by
    apply (integralSingularChainBasis 0 X).ext
    intro σ
    change integralZeroAugmentation (integralZeroChainClass
      ((integralSingularChainBasis 0 X) σ)) = _
    rw [integralSingularChainBasis_apply, integralSingularAugmentation_simplex,
      integralSimplexChain_zero_vertex, integralZeroAugmentation_vertex]
  exact LinearMap.congr_fun h c

/-- Top-degree cap and augmentation evaluate the original integral cochain literally. -/
theorem augmentation_cap_simplex {X : Type*} [TopologicalSpace X] (k : ℕ)
    (φ : integralSingularCochain k X) (σ : integralSingularSimplex k X) :
    integralZeroAugmentation (integralZeroChainClass
      (integralSingularCapProduct k 0 φ (integralSimplexChain k σ))) =
        (φ (integralSimplexChain k σ)).down := by
  have h := congrArg integralSingularAugmentation (integralSingularCapProduct_simplex k 0 φ σ)
  rw [map_zsmul, integralSingularAugmentation_simplex, zsmul_eq_mul, mul_one] at h
  have hid : SimplexCategory.subinterval 0 k (show 0 + k ≤ k by omega) =
      𝟙 (SimplexCategory.mk k) := by
    ext i
    rfl
  have hσ : (TopCat.toSSet.obj (TopCat.of X)).map
      (SimplexCategory.subinterval 0 k (show 0 + k ≤ k by omega)).op σ = σ := by
    rw [hid, op_id]
    exact congrArg (fun f : integralSingularSimplex k X ⟶ integralSingularSimplex k X => f σ)
      ((TopCat.toSSet.obj (TopCat.of X)).map_id (Opposite.op (SimplexCategory.mk k)))
  rw [hσ] at h
  exact (augmentation_zeroChain _).trans h

/-- The same relative simplex gives the original cap/augmentation pairing. -/
theorem relativeCap_augmentation_simplex (A : Set M) (n : ℕ)
    (φ : LinearMap.ker ((integralRelativeCochains A).sc (n + 1)).g.hom)
    (σ : SmoothSimplex I M (n + 1))
    (hσ : ∀ (i : Fin (n + 2)) x, (σ.face i).val x ∈ A) :
    integralZeroAugmentation
      (integralRelativeCohomologyCapToAbsolute A (n + 1) 0
        (moduleHomologyClass ((integralRelativeCochains A).sc (n + 1)) φ)
        (integralSmoothRelativeClass n A σ hσ)) =
      (DFunLike.coe (F := integralSingularCochain (n + 1) M)
        ((integralRelativeCochainInclusion A).f (n + 1) φ.val)
        (integralSimplexChain (n + 1) σ.toSingularSimplex)).down := by
  rw [integralSmoothRelativeClass, integralRelativeCohomologyCapToAbsolute_class]
  change integralZeroAugmentation (integralZeroChainClass
    (integralRelativeCapToAbsoluteCycleMap A (n + 1) 0 φ
      (integralSmoothRelativeCycle n A σ hσ)).val) = _
  rw [integralRelativeCapToAbsoluteCycleMap_apply]
  change integralZeroAugmentation (integralZeroChainClass
    (integralRelativeCapProductToAbsolute A (n + 1) 0 φ.val
      (((integralRelativeChainSequence A).g.f (n + 1))
        (integralSimplexChain (n + 1) σ.toSingularSimplex)))) = _
  exact (congrArg (integralZeroAugmentation.comp integralZeroChainClass)
    (integralRelativeCapProductToAbsolute_π A (n + 1) 0 φ.val
      (integralSimplexChain (n + 1) σ.toSingularSimplex))).trans
        (augmentation_cap_simplex (n + 1) _ σ.toSingularSimplex)

/-- Canonical coefficient change preserves the original integral cap/augmentation on a simplex. -/
theorem relativeMap_pairing_eq_cap (A : Set M) (n : ℕ)
    (a : integralRelativeCohomology (n + 1) A)
    (σ : SmoothSimplex I M (n + 1))
    (hσ : ∀ (i : Fin (n + 2)) x, (σ.face i).val x ∈ A) :
    relKroneckerPairing I M A (n + 1) (relativeMap I A (n + 1) a)
      (locRelHomologyEquiv I A (n + 1)
        (locRelClass I A (n + 1) (smoothRelativeSimplexCycle n A σ hσ))) =
      (integralZeroAugmentation
        (integralRelativeCohomologyCapToAbsolute A (n + 1) 0 a
          (integralSmoothRelativeClass n A σ hσ)) : ℝ) := by
  obtain ⟨φ,rfl⟩ := moduleHomologyClass_surjective ((integralRelativeCochains A).sc (n + 1)) a
  rw [relativeCap_augmentation_simplex]
  exact relativeMap_pairing_simplex A (n + 1) φ σ
    (smoothRelativeSimplexCycle n A σ hσ).property

end IndexTheory.SpinCIndex.IntegralSmoothRelativeEvaluation
