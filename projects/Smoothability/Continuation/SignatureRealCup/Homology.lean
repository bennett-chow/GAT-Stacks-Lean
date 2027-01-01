import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SimplexMaps
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ModuleHomologyMaps
import Continuation.DeterminantComparison.Topology.SSetCohomology

/-!
# Actual integer-to-real singular homology coefficients

Change the coefficients of the original singular chains, using their actual
simplex basis and the same real singular chains as the de Rham comparison.
The map preserves the alternating-face differential. No finite generation,
compactness, fundamental class, orientation, metric or index input is needed.
-/

noncomputable section
open CategoryTheory AlgebraicTopology
open scoped Simplicial
open DifferentialGeometry.Topology IndexTheory.DeRham
namespace IndexTheory.SpinCIndex.IntegralRealHomology
universe u
variable {X : Type u} [TopologicalSpace X]

private local instance submoduleIntModule {A : Type*} [AddCommGroup A]
    [Module ℤ A] (P : Submodule ℤ A) : Module ℤ P := P.module

/-- Change coefficients on the original singular chains, retaining each simplex. -/
def coefficientChain (n : ℕ) :
    (integralSingularChains X).X n →ₗ[ℤ]
      (ssetChains (TopCat.toSSet.obj (TopCat.of X))).X n :=
  (integralSingularChainBasis n X).constr ℤ (fun σ =>
    (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
      (R := ModuleCat.of ℝ (ULift.{u} ℝ)) σ (ULift.up 1))

/-- The same coefficient-one simplex is mapped to its real counterpart. -/
theorem coefficientChain_simplex (n : ℕ) (σ : integralSingularSimplex n X) :
    coefficientChain n (integralSimplexChain n σ) =
      (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
        (R := ModuleCat.of ℝ (ULift.{u} ℝ)) σ (ULift.up 1) := by
  rw [← integralSingularChainBasis_apply]
  exact (integralSingularChainBasis n X).constr_basis ℤ _ σ

/-- Coefficient change preserves every nonzero-degree boundary map. -/
theorem coefficientChain_boundary (n : ℕ) (c : (integralSingularChains X).X (n + 1)) :
    coefficientChain n ((integralSingularChains X).d (n + 1) n c) =
      (ssetChains (TopCat.toSSet.obj (TopCat.of X))).d (n + 1) n
        (coefficientChain (n + 1) c) := by
  let L := (coefficientChain (X := X) n).comp ((integralSingularChains X).d (n + 1) n).hom
  let R := (((ssetChains (TopCat.toSSet.obj (TopCat.of X))).d (n + 1) n).hom.restrictScalars
    ℤ).comp
    (coefficientChain (n + 1))
  have h : L = R := by
    apply (integralSingularChainBasis (n + 1) X).ext
    intro σ
    change coefficientChain n ((integralSingularChains X).d (n + 1) n
      ((integralSingularChainBasis (n + 1) X) σ)) = _
    rw [integralSingularChainBasis_apply, integralSimplexChain_boundary, map_sum]
    change _ = (ssetChains (TopCat.toSSet.obj (TopCat.of X))).d (n + 1) n
      (coefficientChain (n + 1) (integralSimplexChain (n + 1) σ))
    rw [coefficientChain_simplex, ssetChains_d_ι]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul, coefficientChain_simplex]
  exact LinearMap.congr_fun h c

/-- Coefficient change commutes with the full original chain differential. -/
theorem coefficientChain_d (n m : ℕ) (c : (integralSingularChains X).X n) :
    coefficientChain m ((integralSingularChains X).d n m c) =
      (ssetChains (TopCat.toSSet.obj (TopCat.of X))).d n m (coefficientChain n c) := by
  by_cases h : m + 1 = n
  · subst n
    exact coefficientChain_boundary m c
  · rw [(integralSingularChains X).shape n m h,
      (ssetChains (TopCat.toSSet.obj (TopCat.of X))).shape n m h]
    exact map_zero _

/-- Coefficient change commutes with the original continuous simplex maps. -/
theorem coefficientChain_natural (n : ℕ) {Y : Type u} [TopologicalSpace Y]
    (f : C(X, Y)) (c : (integralSingularChains X).X n) :
    coefficientChain n ((integralSingularChainMap f).f n c) =
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f))
        (ModuleCat.of ℝ (ULift.{u} ℝ))).f n (coefficientChain n c) := by
  let L := (coefficientChain (X := Y) n).comp ((integralSingularChainMap f).f n).hom
  let R := (((SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f))
    (ModuleCat.of ℝ (ULift.{u} ℝ))).f n).hom.restrictScalars ℤ).comp
      (coefficientChain (X := X) n)
  have h : L = R := by
    apply (integralSingularChainBasis n X).ext
    intro σ
    change coefficientChain n ((integralSingularChainMap f).f n
      ((integralSingularChainBasis n X) σ)) = _
    rw [integralSingularChainBasis_apply, integralSimplexChain_map, coefficientChain_simplex]
    change _ = (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f))
      (ModuleCat.of ℝ (ULift.{u} ℝ))).f n
        (coefficientChain n (integralSimplexChain n σ))
    rw [coefficientChain_simplex]
    exact (congrArg (fun k : ModuleCat.of ℝ (ULift.{u} ℝ) ⟶
      (ssetChains (TopCat.toSSet.obj (TopCat.of Y))).X n => k (ULift.up 1))
      (SSet.ι_chainComplexMap_f (TopCat.toSSet.obj (TopCat.of X))
        (TopCat.toSSet.obj (TopCat.of Y)) (TopCat.toSSet.map (TopCat.ofHom f))
        (ModuleCat.of ℝ (ULift.{u} ℝ)) σ)).symm
  exact LinearMap.congr_fun h c

/-- Coefficient change takes every original integral cycle to its actual real cycle. -/
def coefficientCycle (n : ℕ) :
    LinearMap.ker ((integralSingularChains X).sc n).g.hom →ₗ[ℤ]
      LinearMap.ker ((ssetChains (TopCat.toSSet.obj (TopCat.of X))).sc n).g.hom where
  toFun c := ⟨coefficientChain n c.val, by
    have h := coefficientChain_d n ((ComplexShape.down ℕ).next n) c.val
    rw [show (integralSingularChains X).d n ((ComplexShape.down ℕ).next n) c.val = 0
      from c.property, map_zero] at h
    exact h.symm⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' r c := by
    apply Subtype.ext
    simp only [RingHom.id_apply, Submodule.coe_smul, Submodule.coe_smul_of_tower]
    exact (coefficientChain n).map_smul r c.val

private def homologyOnCycles (n : ℕ) :
    LinearMap.ker ((integralSingularChains X).sc n).g.hom →ₗ[ℤ]
      (ssetChains (TopCat.toSSet.obj (TopCat.of X))).homology n :=
  ((moduleHomologyClass ((ssetChains (TopCat.toSSet.obj (TopCat.of X))).sc n)).restrictScalars
    ℤ).comp
    (coefficientCycle n)

private theorem homologyOnCycles_boundary (n : ℕ)
    (b : ((integralSingularChains X).sc n).X₁) :
    homologyOnCycles n (((integralSingularChains X).sc n).moduleCatToCycles b) = 0 := by
  apply (moduleHomologyClass_eq_zero_iff _ _).mpr
  refine ⟨coefficientChain ((ComplexShape.down ℕ).prev n) b, ?_⟩
  exact (coefficientChain_d ((ComplexShape.down ℕ).prev n) n b).symm

/-- The actual integral-to-real homology map induced by coefficient change. -/
def coefficientHomology (n : ℕ) :
    integralSingularHomology n X →ₗ[ℤ]
      (ssetChains (TopCat.toSSet.obj (TopCat.of X))).homology n :=
  ((LinearMap.range ((integralSingularChains X).sc n).moduleCatToCycles).liftQ
    (homologyOnCycles n) (by
      rintro _ ⟨b, rfl⟩
      exact homologyOnCycles_boundary n b)).comp
    ((integralSingularChains X).sc n).moduleCatHomologyIso.hom.hom

/-- The supplied original cycle maps to the class of its same real coefficient change. -/
theorem coefficientHomology_class (n : ℕ)
    (c : LinearMap.ker ((integralSingularChains X).sc n).g.hom) :
    coefficientHomology n (moduleHomologyClass ((integralSingularChains X).sc n) c) =
      moduleHomologyClass ((ssetChains (TopCat.toSSet.obj (TopCat.of X))).sc n)
        (coefficientCycle n c) := by
  change ((LinearMap.range ((integralSingularChains X).sc n).moduleCatToCycles).liftQ
    (homologyOnCycles n) (by
      rintro _ ⟨b, rfl⟩
      exact homologyOnCycles_boundary n b))
    (((integralSingularChains X).sc n).moduleCatHomologyIso.hom
      (moduleHomologyClass ((integralSingularChains X).sc n) c)) = _
  rw [moduleHomologyClass_quotient]
  rfl

/-- The original coefficient map is natural on the actual singular homology objects. -/
theorem coefficientHomology_natural (n : ℕ) {Y : Type u} [TopologicalSpace Y]
    (f : C(X, Y)) (a : integralSingularHomology n X) :
    coefficientHomology n (integralSingularHomologyMap n f a) =
      (((singularHomologyFunctor (ModuleCat.{u} ℝ) n).obj
        (ModuleCat.of ℝ (ULift.{u} ℝ))).map (TopCat.ofHom f))
          (coefficientHomology n a) := by
  obtain ⟨c, rfl⟩ := moduleHomologyClass_surjective ((integralSingularChains X).sc n) a
  let P := (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) n).map
    (integralSingularChainMap f)
  let Q := (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℝ) (ComplexShape.down ℕ) n).map
    (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f))
      (ModuleCat.of ℝ (ULift.{u} ℝ)))
  have hP : integralSingularHomologyMap n f
      (moduleHomologyClass ((integralSingularChains X).sc n) c) =
      moduleHomologyClass ((integralSingularChains Y).sc n) (moduleCycleMap P c) :=
    moduleHomologyClass_map P c
  rw [hP, coefficientHomology_class, coefficientHomology_class]
  have hQ := moduleHomologyClass_map Q (coefficientCycle n c)
  change (((singularHomologyFunctor (ModuleCat.{u} ℝ) n).obj
    (ModuleCat.of ℝ (ULift.{u} ℝ))).map (TopCat.ofHom f))
      (moduleHomologyClass ((ssetChains (TopCat.toSSet.obj (TopCat.of X))).sc n)
        (coefficientCycle n c)) = _ at hQ
  rw [hQ]
  congr 1
  apply Subtype.ext
  exact coefficientChain_natural n f c.val

end IndexTheory.SpinCIndex.IntegralRealHomology
