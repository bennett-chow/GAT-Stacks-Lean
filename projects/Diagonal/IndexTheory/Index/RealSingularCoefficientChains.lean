import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SimplexBoundary
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SimplexMaps
import Mathlib.Tactic.Linter

/-! Integer-to-real coefficient change on the original singular chain groups.
The target is Mathlib's actual real singular chain complex, the same carrier
used by Ayush's `ssetChains`. This map needs no finiteness or manifold data. -/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
namespace IndexTheory.Index.RealSingularCoefficientChains

open CategoryTheory AlgebraicTopology DifferentialGeometry.Topology
open scoped Simplicial

universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

abbrev realChains (X : Type u) [TopologicalSpace X] : ChainComplex (ModuleCat.{u} ℝ) ℕ :=
  (TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℝ (ULift.{u} ℝ))

def realSimplexChain (n : ℕ) (σ : integralSingularSimplex n X) : (realChains X).X n :=
  (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
    (R := ModuleCat.of ℝ (ULift.{u} ℝ)) σ (ULift.up 1)

/-- Extend the coefficient-one simplex map by the proved original integral basis. -/
def coefficientMap (n : ℕ) : (integralSingularChains X).X n →ₗ[ℤ] (realChains X).X n :=
  (integralSingularChainBasis n X).constr ℤ (realSimplexChain n)

theorem coefficientMap_simplex (n : ℕ) (σ : integralSingularSimplex n X) :
    coefficientMap n (integralSimplexChain n σ) = realSimplexChain n σ := by
  rw [← integralSingularChainBasis_apply]
  exact (integralSingularChainBasis n X).constr_basis ℤ (realSimplexChain n) σ

/-- The target's original differential is the same alternating-face sum. -/
theorem realSimplexChain_boundary (n : ℕ) (σ : integralSingularSimplex (n + 1) X) :
    (realChains X).d (n + 1) n (realSimplexChain (n + 1) σ) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        realSimplexChain n ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) := by
  let R := ModuleCat.of ℝ (ULift.{u} ℝ)
  let ev : (R ⟶ (realChains X).X n) →+ (realChains X).X n :=
    { toFun := fun f => f (ULift.up 1)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have h := congrArg ev ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex_d (R := R) σ)
  refine h.trans ?_
  rw [map_sum]
  exact Finset.sum_congr rfl (fun _ _ => map_zsmul ev _ _)

theorem coefficientMap_boundary (n : ℕ) (c : (integralSingularChains X).X (n + 1)) :
    (realChains X).d (n + 1) n (coefficientMap (n + 1) c) =
      coefficientMap n ((integralSingularChains X).d (n + 1) n c) := by
  have h :
      (((realChains X).d (n + 1) n).hom.restrictScalars ℤ).comp (coefficientMap (n + 1)) =
        (coefficientMap n).comp ((integralSingularChains X).d (n + 1) n).hom := by
    apply (integralSingularChainBasis (n + 1) X).ext
    intro σ
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      integralSingularChainBasis_apply, coefficientMap_simplex,
      integralSimplexChain_boundary, realSimplexChain_boundary, map_sum, map_zsmul]
  exact LinearMap.congr_fun h c

/-- Compatibility includes the degree-zero shape-zero differential. -/
theorem coefficientMap_d (i j : ℕ) (c : (integralSingularChains X).X i) :
    (realChains X).d i j (coefficientMap i c) =
      coefficientMap j ((integralSingularChains X).d i j c) := by
  by_cases h : i = j + 1
  · subst i
    exact coefficientMap_boundary j c
  · rw [(realChains X).shape i j (by simpa using Ne.symm h),
      (integralSingularChains X).shape i j (by simpa using Ne.symm h)]
    change 0 = coefficientMap j 0
    exact (map_zero _).symm

def realChainMap (f : C(X, Y)) : realChains X ⟶ realChains Y :=
  SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f))
    (ModuleCat.of ℝ (ULift.{u} ℝ))

theorem realSimplexChain_map (f : C(X, Y)) (n : ℕ)
    (σ : integralSingularSimplex n X) :
    (realChainMap f).f n (realSimplexChain n σ) =
      realSimplexChain n ((TopCat.toSSet.map (TopCat.ofHom f)).app _ σ) :=
  congrArg (fun k => k (ULift.up 1))
    (SSet.ι_chainComplexMap_f (TopCat.toSSet.obj (TopCat.of X))
      (TopCat.toSSet.obj (TopCat.of Y)) (TopCat.toSSet.map (TopCat.ofHom f))
      (ModuleCat.of ℝ (ULift.{u} ℝ)) σ)

/-- Naturality uses the actual original continuous simplex map. -/
theorem coefficientMap_natural (f : C(X, Y)) (n : ℕ)
    (c : (integralSingularChains X).X n) :
    (realChainMap f).f n (coefficientMap n c) =
      coefficientMap n ((integralSingularChainMap f).f n c) := by
  have h :
      (((realChainMap f).f n).hom.restrictScalars ℤ).comp (coefficientMap n) =
        (coefficientMap n).comp ((integralSingularChainMap f).f n).hom := by
    apply (integralSingularChainBasis n X).ext
    intro σ
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      integralSingularChainBasis_apply, coefficientMap_simplex, integralSimplexChain_map,
      realSimplexChain_map, integralSingularSimplexMap]
  exact LinearMap.congr_fun h c

end IndexTheory.Index.RealSingularCoefficientChains

#lint- only unusedArguments simpNF checkType synTaut
