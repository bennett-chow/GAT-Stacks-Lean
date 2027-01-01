import IndexTheory.Index.RealSingularCoefficientChains
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ModuleHomologyMaps
import Mathlib.Tactic.Linter

/-! Descend the actual integer-to-real singular chain map to original
categorical homology. No tensor-homology isomorphism or finite generation is
needed to construct this natural coefficient map. -/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.RealSingularCoefficientHomology

open CategoryTheory AlgebraicTopology DifferentialGeometry.Topology
open RealSingularCoefficientChains

universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

local instance integralCycleModule (n : ℕ) :
    Module ℤ (LinearMap.ker ((integralSingularChains X).sc n).g.hom) :=
  Submodule.module _

def coefficientCycle (n : ℕ) :
    LinearMap.ker ((integralSingularChains X).sc n).g.hom →ₗ[ℤ]
      LinearMap.ker ((realChains X).sc n).g.hom where
  toFun c := ⟨coefficientMap n c.val, by
    have h := coefficientMap_d n ((ComplexShape.down ℕ).next n) c.val
    change ((realChains X).sc n).g (coefficientMap n c.val) =
      coefficientMap _ (((integralSingularChains X).sc n).g c.val) at h
    rw [show ((integralSingularChains X).sc n).g c.val = 0 from c.property,
      map_zero] at h
    exact h⟩
  map_add' c d := Subtype.ext (map_add (coefficientMap n) c.val d.val)
  map_smul' a c := by
    apply Subtype.ext
    simpa only [RingHom.id_apply, Submodule.coe_smul, Submodule.coe_smul_of_tower]
      using (coefficientMap (X := X) n).map_smul a
        (show (integralSingularChains X).X n from c.val)

def coefficientCycleClass (n : ℕ) :
    LinearMap.ker ((integralSingularChains X).sc n).g.hom →ₗ[ℤ] (realChains X).homology n :=
  ((moduleHomologyClass ((realChains X).sc n)).restrictScalars ℤ).comp (coefficientCycle n)

theorem coefficientCycleClass_boundary (n : ℕ)
    (b : ((integralSingularChains X).sc n).X₁) :
    coefficientCycleClass n (((integralSingularChains X).sc n).moduleCatToCycles b) = 0 := by
  apply (moduleHomologyClass_eq_zero_iff ((realChains X).sc n) _).mpr
  refine ⟨coefficientMap ((ComplexShape.down ℕ).prev n) b, ?_⟩
  exact coefficientMap_d ((ComplexShape.down ℕ).prev n) n b

/-- The actual map on the original categorical homology objects, obtained by
descending the same chain map through cycles modulo boundaries. -/
def coefficientHomology (n : ℕ) :
    integralSingularHomology n X →ₗ[ℤ] (realChains X).homology n :=
  ((LinearMap.range ((integralSingularChains X).sc n).moduleCatToCycles).liftQ
    (coefficientCycleClass n) (by
      rintro c ⟨b, rfl⟩
      exact coefficientCycleClass_boundary n b)).comp
    ((integralSingularChains X).sc n).moduleCatHomologyIso.hom.hom

/-- Exact represented-cycle law on the original integral and real homology. -/
theorem coefficientHomology_class (n : ℕ)
    (c : LinearMap.ker ((integralSingularChains X).sc n).g.hom) :
    coefficientHomology n (moduleHomologyClass ((integralSingularChains X).sc n) c) =
      moduleHomologyClass ((realChains X).sc n) (coefficientCycle n c) := by
  unfold coefficientHomology
  rw [LinearMap.comp_apply]
  erw [moduleHomologyClass_quotient]
  rfl

theorem coefficientCycle_natural (f : C(X, Y)) (n : ℕ)
    (c : LinearMap.ker ((integralSingularChains X).sc n).g.hom) :
    moduleCycleMap ((HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℝ) (ComplexShape.down ℕ) n).map (realChainMap f)) (coefficientCycle n c) =
      coefficientCycle n
        (moduleCycleMap ((HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) n).map (integralSingularChainMap f)) c) := by
  apply Subtype.ext
  exact coefficientMap_natural f n c.val

/-- Naturality for every original continuous map and supplied homology class. -/
theorem coefficientHomology_natural (f : C(X, Y)) (n : ℕ)
    (u : integralSingularHomology n X) :
    HomologicalComplex.homologyMap (realChainMap f) n (coefficientHomology n u) =
      coefficientHomology n (integralSingularHomologyMap n f u) := by
  obtain ⟨c, rfl⟩ := moduleHomologyClass_surjective ((integralSingularChains X).sc n) u
  rw [coefficientHomology_class]
  have h₁ := moduleHomologyClass_map
    ((HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℝ) (ComplexShape.down ℕ) n).map (realChainMap f)) (coefficientCycle n c)
  have h₂ := moduleHomologyClass_map
    ((HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) n).map (integralSingularChainMap f)) c
  change HomologicalComplex.homologyMap (realChainMap f) n
    (moduleHomologyClass ((realChains X).sc n) (coefficientCycle n c)) =
    coefficientHomology n
      (ShortComplex.homologyMap
        ((HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) n).map (integralSingularChainMap f))
        (moduleHomologyClass ((integralSingularChains X).sc n) c))
  change ShortComplex.homologyMap
    ((HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℝ) (ComplexShape.down ℕ) n).map
      (realChainMap f))
    (moduleHomologyClass ((realChains X).sc n) (coefficientCycle n c)) = _
  rw [h₁, h₂, coefficientHomology_class, coefficientCycle_natural]

end IndexTheory.Index.RealSingularCoefficientHomology

#lint- only unusedArguments simpNF checkType synTaut
