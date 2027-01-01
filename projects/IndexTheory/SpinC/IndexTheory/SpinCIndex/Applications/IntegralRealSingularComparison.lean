import IndexTheory.SpinCIndex.Applications.IntegralRealCochainMap
import IndexTheory.DeRham.SSetCohomology

/-!
# Original integral cohomology to actual real singular cohomology

Use the original singular-simplex basis to identify real-valued functionals
on integer singular chains with Ayush's actual real simplicial cochains.
The original alternating-face formula proves compatibility with coboundary.
An isomorphism of the actual short complexes then induces the homology
identification, with its exact original cocycle-class formula.

Compose with actual integer-to-real coefficient change. Finite integral H1
and H2 prove bijectivity. On a compact Hausdorff Euclidean-four manifold the
SAME supplied integral fundamental class discharges those finiteness inputs.
The canonical forward map is independent of the fundamental class. No metric,
smoothness, Chern class, integration or index theorem enters this result.
-/

noncomputable section
open CategoryTheory AlgebraicTopology TensorProduct
open scoped Simplicial
open DifferentialGeometry.Topology IndexTheory.Donaldson IndexTheory.DeRham
namespace IndexTheory.SpinCIndex.IntegralRealSingularComparison
universe u
variable {X : Type u} [TopologicalSpace X]

/-- Original simplex-basis evaluation into actual real simplicial cochains. -/
def cochainEquiv (n : ℕ) :
    ((integralSingularChains X).X n →ₗ[ℤ] ℝ) ≃ₗ[ℝ]
      SSetCochain (TopCat.toSSet.obj (TopCat.of X)) n :=
  ((integralSingularChainBasis n X).constr ℝ).symm

/-- Evaluation is on the original coefficient-one singular simplex. -/
theorem cochainEquiv_apply (n : ℕ) (φ : (integralSingularChains X).X n →ₗ[ℤ] ℝ)
    (σ : integralSingularSimplex n X) :
    cochainEquiv n φ σ = φ (integralSimplexChain n σ) := by
  simp [cochainEquiv, integralSingularChainBasis_apply]

/-- The same alternating-face differential is preserved. -/
theorem cochainEquiv_coboundary (n : ℕ)
    (φ : (integralSingularChains X).X n →ₗ[ℤ] ℝ) :
    cochainEquiv (n + 1) (φ.comp ((integralSingularChains X).d (n + 1) n).hom) =
      ssetCoboundary (TopCat.toSSet.obj (TopCat.of X)) n (cochainEquiv n φ) := by
  funext σ
  rw [cochainEquiv_apply, LinearMap.comp_apply, integralSimplexChain_boundary, map_sum,
    ssetCoboundary_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul, cochainEquiv_apply, zsmul_eq_mul]
  push_cast
  rfl

/-- Evaluation commutes with the actual continuous simplex map. -/
theorem cochainEquiv_natural (n : ℕ) {Y : Type u} [TopologicalSpace Y]
    (f : C(X, Y)) (φ : (integralSingularChains Y).X n →ₗ[ℤ] ℝ)
    (σ : integralSingularSimplex n X) :
    cochainEquiv n (φ.comp ((integralSingularChainMap f).f n).hom) σ =
      cochainEquiv n φ ((TopCat.toSSet.map (TopCat.ofHom f)).app _ σ) := by
  rw [cochainEquiv_apply, LinearMap.comp_apply, integralSimplexChain_map, cochainEquiv_apply]
  rfl

private def realDualFunctor : (ShortComplex (ModuleCat.{u} ℤ))ᵒᵖ ⥤
    ShortComplex (ModuleCat.{u} ℝ) where
  obj S := RealDualCohomology.realDual S.unop
  map f := RealDualCohomology.realDualMap f.unop
  map_id S := by ext φ <;> rfl
  map_comp f g := by ext φ <;> rfl

private def explicitDualIso :
    RealDualCohomology.realDual ((integralSingularChains X).sc' 3 2 1) ≅
      (ssetCochainComplex (TopCat.toSSet.obj (TopCat.of X))).sc' 1 2 3 :=
  ShortComplex.isoMk (cochainEquiv 1).toModuleIso (cochainEquiv 2).toModuleIso
    (cochainEquiv 3).toModuleIso
    (by
      ext φ
      change (ssetCochainComplex _).d 1 2 (cochainEquiv 1 φ) =
        cochainEquiv 2 (φ.comp ((integralSingularChains X).d 2 1).hom)
      rw [ssetCochainComplex_d]
      exact (cochainEquiv_coboundary 1 φ).symm)
    (by
      ext φ
      change (ssetCochainComplex _).d 2 3 (cochainEquiv 2 φ) =
        cochainEquiv 3 (φ.comp ((integralSingularChains X).d 3 2).hom)
      rw [ssetCochainComplex_d]
      exact (cochainEquiv_coboundary 2 φ).symm)

private def dualCochainIso :
    RealDualCohomology.realDual ((integralSingularChains X).sc 2) ≅
      (ssetCochainComplex (TopCat.toSSet.obj (TopCat.of X))).sc 2 :=
  (realDualFunctor.mapIso ((integralSingularChains X).isoSc' 3 2 1
    (by simp) (by simp)).op).symm ≪≫ explicitDualIso ≪≫
    ((ssetCochainComplex (TopCat.toSSet.obj (TopCat.of X))).isoSc' 1 2 3
      (by simp) (by simp)).symm

/-- Actual homology isomorphism induced by the cochain carrier comparison. -/
def realDualSingularEquiv :
    (RealDualCohomology.realDual ((integralSingularChains X).sc 2)).homology ≃ₗ[ℝ]
      ssetCohomology (TopCat.toSSet.obj (TopCat.of X)) 2 :=
  (ShortComplex.homologyMapIso dualCochainIso).toLinearEquiv

/-- The corresponding cocycle in the original real simplicial cochain complex. -/
def realDualToSingularCocycle
    (φ : LinearMap.ker (RealDualCohomology.realDual ((integralSingularChains X).sc 2)).g.hom) :
    (ssetCoboundary (TopCat.toSSet.obj (TopCat.of X)) 2).ker := by
  let z := moduleCycleMap dualCochainIso.hom φ
  refine ⟨z.val, ?_⟩
  have h := z.property
  change (ssetCochainComplex _).d 2 ((ComplexShape.up ℕ).next 2) z.val = 0 at h
  rw [CochainComplex.next, ssetCochainComplex_d] at h
  exact h

/-- The cocycle retains literal simplex evaluation. -/
theorem realDualToSingularCocycle_apply
    (φ : LinearMap.ker (RealDualCohomology.realDual ((integralSingularChains X).sc 2)).g.hom)
    (σ : integralSingularSimplex 2 X) :
    (realDualToSingularCocycle φ).val σ =
      (show (integralSingularChains X).X 2 →ₗ[ℤ] ℝ from φ.val) (integralSimplexChain 2 σ) := by
  change cochainEquiv 2 φ.val σ = _
  exact cochainEquiv_apply 2 φ.val σ

/-- The carrier equivalence preserves the original represented class. -/
theorem realDualSingularEquiv_class
    (φ : LinearMap.ker (RealDualCohomology.realDual ((integralSingularChains X).sc 2)).g.hom) :
    realDualSingularEquiv
      (moduleHomologyClass (RealDualCohomology.realDual ((integralSingularChains X).sc 2)) φ) =
      ssetCocycleClass 2 (realDualToSingularCocycle φ) := by
  let C := ssetCochainComplex (TopCat.toSSet.obj (TopCat.of X))
  apply (ModuleCat.mono_iff_injective (C.homologyι 2)).mp inferInstance
  change C.homologyι 2 (ShortComplex.homologyMap dualCochainIso.hom
    (moduleHomologyClass _ φ)) = _
  rw [moduleHomologyClass_map, ssetCocycleClass_homologyι]
  change ((C.sc 2).moduleCatCyclesIso.inv ≫ (C.sc 2).homologyπ ≫
    (C.sc 2).homologyι) (moduleCycleMap dualCochainIso.hom φ) = _
  rw [ShortComplex.homology_π_ι, ← Category.assoc, (C.sc 2).moduleCatCyclesIso_inv_iCycles]
  rfl

/-- The actual real-linear singular coefficient-change map. -/
def integralRealSingularMap : ℝ ⊗[ℤ] IntegralH2 X →ₗ[ℝ]
    ssetCohomology (TopCat.toSSet.obj (TopCat.of X)) 2 :=
  realDualSingularEquiv.toLinearMap.comp IntegralRealCochainMap.realifiedCoefficientTwo

/-- Coefficient change on every original integral cocycle representative. -/
theorem integralRealSingularMap_class
    (φ : LinearMap.ker ((integralSingularCochains X).sc 2).g.hom) :
    integralRealSingularMap (1 ⊗ₜ[ℤ]
      moduleHomologyClass ((integralSingularCochains X).sc 2) φ) =
      ssetCocycleClass 2 (realDualToSingularCocycle
        (IntegralRealCochainMap.realCoefficientCocycleTwo φ)) := by
  change realDualSingularEquiv (IntegralRealCochainMap.realifiedCoefficientTwo
    (1 ⊗ₜ[ℤ] moduleHomologyClass ((integralSingularCochains X).sc 2) φ)) = _
  erw [IntegralRealCochainMap.realifiedCoefficientTwo_tmul, one_smul,
    IntegralRealCochainMap.realCoefficientMapTwo_class, realDualSingularEquiv_class]

/-- Finite actual integral H1 and H2 suffice for bijective coefficient change. -/
theorem integralRealSingularMap_bijective
    [Module.Finite ℤ (integralSingularHomology 1 X)]
    [Module.Finite ℤ (integralSingularHomology 2 X)] :
    Function.Bijective (integralRealSingularMap (X := X)) :=
  realDualSingularEquiv.bijective.comp IntegralRealCochainMap.realifiedCoefficientTwo_bijective

/-- Canonical singular coefficient equivalence with explicit finite-generation inputs. -/
def integralRealSingularEquiv
    [Module.Finite ℤ (integralSingularHomology 1 X)]
    [Module.Finite ℤ (integralSingularHomology 2 X)] :
    ℝ ⊗[ℤ] IntegralH2 X ≃ₗ[ℝ] ssetCohomology (TopCat.toSSet.obj (TopCat.of X)) 2 :=
  LinearEquiv.ofBijective integralRealSingularMap integralRealSingularMap_bijective

/-- The supplied fundamental class discharges finiteness in dimension four. -/
theorem integralRealSingularMap_bijective4
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u) :
    Function.Bijective (integralRealSingularMap (X := M)) := by
  let : Module.Finite ℤ (integralSingularHomology 1 M) :=
    IntegralCapFiniteness.integralHomologyOne_finite4 u hu
  let : Module.Finite ℤ (integralSingularHomology 2 M) :=
    IntegralCapFiniteness.integralHomology_finite_of_local_generators
      (E := EuclideanSpace ℝ (Fin 4)) 2 2 (by simp) u hu
  exact integralRealSingularMap_bijective

/-- The canonical comparison for the supplied original four-dimensional class. -/
def integralRealSingularEquiv4
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u) :
    ℝ ⊗[ℤ] IntegralH2 M ≃ₗ[ℝ] ssetCohomology (TopCat.toSSet.obj (TopCat.of M)) 2 :=
  LinearEquiv.ofBijective integralRealSingularMap (integralRealSingularMap_bijective4 u hu)

/-- The forward comparison is the same map for every supplied fundamental class. -/
theorem integralRealSingularEquiv4_apply
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u)
    (a : ℝ ⊗[ℤ] IntegralH2 M) :
    integralRealSingularEquiv4 u hu a = integralRealSingularMap a := rfl

end IndexTheory.SpinCIndex.IntegralRealSingularComparison
