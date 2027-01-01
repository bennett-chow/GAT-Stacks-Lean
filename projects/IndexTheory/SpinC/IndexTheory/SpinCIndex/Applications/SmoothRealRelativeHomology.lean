import IndexTheory.SpinCIndex.Applications.SingularRealRelativeHomology
import IndexTheory.DeRham.SmoothContinuousComparison
import IndexTheory.DeRham.LocalRelativeHomologyComparison

/-!
# Actual smooth-to-continuous relative homology for open pairs

The actual smooth quotient complex maps to the same continuous real quotient.
The map is a homology isomorphism when the absolute comparisons for the
ambient space and its open subset are isomorphisms. The existing comparison
result supplies these inputs on every sigma-compact Hausdorff boundaryless
finite-dimensional manifold, including compact manifolds and their generally
noncompact open subsets. The comparison retains the actual cycle and quotient
projection used in local smooth orientation classes.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace
open DifferentialGeometry.Topology IndexTheory.DeRham
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.SmoothRealRelativeHomology
open SingularRealRelativeHomology
universe u
section General
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

private def carriedToSingular (U : Opens M) :
    chainsInComplex I M (U : Set M) ⟶ realChains U :=
  (openChainsIso I U).inv ≫ smoothToSingularChainMap

private theorem carriedToSingular_square (U : Opens M) :
    carriedToSingular I U ≫ realChainMap (singularSubspaceInclusion (U : Set M)) =
      chainsInInclusion I M U ≫ smoothToSingularChainMap := by
  apply (cancel_epi (openChainsIso I U).hom).mp
  erw [← Category.assoc, carriedToSingular, Iso.hom_inv_id_assoc]
  ext n c
  exact (smoothToSingularChain_natural (Subtype.val : U → M) contMDiff_subtype_val n c).symm

private theorem comparison_quotient_zero (U : Opens M) :
    chainsInInclusion I M U ≫
      (smoothToSingularChainMap ≫ (relativeRealSequence (U : Set M)).g) = 0 := by
  erw [← Category.assoc, ← carriedToSingular_square, Category.assoc]
  erw [cokernel.condition, comp_zero]

/-- The smooth-to-continuous map induced on the actual quotient chain complexes. -/
def smoothToRealRelativeChainMap (U : Opens M) :
    relChainComplex I M (U : Set M) ⟶ relativeRealChains (U : Set M) :=
  (relShortComplex_shortExact (I := I) (M := M) (U : Set M)).gIsCokernel.desc
    (CokernelCofork.ofπ
      (smoothToSingularChainMap ≫ (relativeRealSequence (U : Set M)).g)
      (comparison_quotient_zero I U))

/-- The relative comparison commutes with the actual chain quotient projection. -/
theorem smoothToRealRelativeChainMap_projection (U : Opens M) :
    relProjection I M (U : Set M) ≫ smoothToRealRelativeChainMap I U =
      smoothToSingularChainMap ≫ (relativeRealSequence (U : Set M)).g :=
  Cofork.IsColimit.π_desc
    (relShortComplex_shortExact (I := I) (M := M) (U : Set M)).gIsCokernel

/-- A represented smooth relative chain maps to its same continuous quotient chain. -/
theorem smoothToRealRelativeChainMap_mk (U : Opens M) (n : ℕ) (c : SmoothChain I M n) :
    (smoothToRealRelativeChainMap I U).f n (Submodule.Quotient.mk c) =
      ((relativeRealSequence (U : Set M)).g.f n) (smoothToSingularChain n c) :=
  congrArg (fun f => f.f n c) (smoothToRealRelativeChainMap_projection I U)

/-- The comparison on the local smooth relative homology presentation. -/
def localSmoothToRealHomology (U : Opens M) (n : ℕ) :
    locRelHomology I (U : Set M) n →ₗ[ℝ] relativeRealHomology n (U : Set M) :=
  (HomologicalComplex.homologyMap (smoothToRealRelativeChainMap I U) n).hom.comp
    (locRelHomologyEquiv I (U : Set M) n).toLinearMap

/-- The actual continuous relative cycle underlying an ordinary smooth relative cycle. -/
def localSmoothToRealCycle (U : Opens M) (n : ℕ) (z : locRelCycles I (U : Set M) n) :
    complexCycles (relativeRealChains (U : Set M)) n :=
  ⟨(smoothToRealRelativeChainMap I U).f n (Submodule.Quotient.mk z.val),
    complexCycles_map (smoothToRealRelativeChainMap I U) n
      (locRelCyclesToRelCycles (U : Set M) n z).property⟩

/-- The comparison retains every represented local relative cycle class. -/
theorem localSmoothToRealHomology_class (U : Opens M) (n : ℕ)
    (z : locRelCycles I (U : Set M) n) :
    localSmoothToRealHomology I U n (locRelClass I (U : Set M) n z) =
      complexCycleClass (relativeRealChains (U : Set M)) n (localSmoothToRealCycle I U n z) := by
  change HomologicalComplex.homologyMap (smoothToRealRelativeChainMap I U) n
    (locRelHomologyEquiv I (U : Set M) n (locRelClass I (U : Set M) n z)) = _
  rw [locRelHomologyEquiv_locRelClass]
  exact homologyMap_complexCycleClass (smoothToRealRelativeChainMap I U) n
    (locRelCyclesToRelCycles (U : Set M) n z)

/-- The underlying real cycle is the actual quotient of the same continuous chain. -/
theorem localSmoothToRealCycle_val (U : Opens M) (n : ℕ)
    (z : locRelCycles I (U : Set M) n) :
    (localSmoothToRealCycle I U n z).val =
      ((relativeRealSequence (U : Set M)).g.f n) (smoothToSingularChain n z.val) :=
  smoothToRealRelativeChainMap_mk I U n z.val

/-- The local comparison preserves the absolute-to-relative image of a smooth cycle. -/
theorem localSmoothToRealHomology_absolute (U : Opens M) (n : ℕ)
    (z : smoothCycles I M n) :
    localSmoothToRealHomology I U n
      (locRelClass I (U : Set M) n ⟨z.val, smoothCycles_le_locRelCycles _ _ z.property⟩) =
      realAbsoluteToRelative n (U : Set M)
        (smoothToSingularHomologyMap n (smoothCycleClass n z)) := by
  apply (ModuleCat.mono_iff_injective
    ((relativeRealChains (U : Set M)).homologyι n)).mp inferInstance
  rw [localSmoothToRealHomology_class, complexCycleClass_homologyι, localSmoothToRealCycle_val]
  have h1 := congrArg (fun f => f (smoothToSingularHomologyMap n (smoothCycleClass n z)))
    (HomologicalComplex.homologyι_naturality (relativeRealSequence (U : Set M)).g n)
  have h2 := congrArg (fun f => f (smoothToSingularChain n z.val))
    (HomologicalComplex.p_opcyclesMap (relativeRealSequence (U : Set M)).g n)
  change ((relativeRealChains (U : Set M)).homologyι n)
      (realAbsoluteToRelative n (U : Set M)
        (smoothToSingularHomologyMap n (smoothCycleClass n z))) =
    HomologicalComplex.opcyclesMap (relativeRealSequence (U : Set M)).g n
      ((realChains M).homologyι n
        (smoothToSingularHomologyMap n (smoothCycleClass n z))) at h1
  change HomologicalComplex.opcyclesMap (relativeRealSequence (U : Set M)).g n
      ((realChains M).pOpcycles n (smoothToSingularChain n z.val)) =
    (relativeRealChains (U : Set M)).pOpcycles n
      ((relativeRealSequence (U : Set M)).g.f n (smoothToSingularChain n z.val)) at h2
  rw [h1, smoothToSingularHomologyMap_homologyι]
  exact h2.symm

private def smoothToRealRelativeSequenceMap (U : Opens M) :
    relShortComplex I M (U : Set M) ⟶ relativeRealSequence (U : Set M) where
  τ₁ := carriedToSingular I U
  τ₂ := smoothToSingularChainMap
  τ₃ := smoothToRealRelativeChainMap I U
  comm₁₂ := carriedToSingular_square I U
  comm₂₃ := (smoothToRealRelativeChainMap_projection I U).symm

/-- The two actual absolute comparisons imply the relative comparison is an isomorphism. -/
theorem smoothToRealRelativeHomology_bijective_of_absolute (U : Opens M)
    (hM : ∀ n, Function.Bijective (smoothToSingularHomologyMap (I := I) (M := M) n))
    (hU : ∀ n, Function.Bijective (smoothToSingularHomologyMap (I := I) (M := U) n))
    (n : ℕ) :
    Function.Bijective (HomologicalComplex.homologyMap (smoothToRealRelativeChainMap I U) n) := by
  have h₁ : QuasiIso (smoothToRealRelativeSequenceMap I U).τ₁ := by
    rw [quasiIso_iff]
    intro k
    rw [quasiIsoAt_iff_isIso_homologyMap]
    have : IsIso (HomologicalComplex.homologyMap
        (smoothToSingularChainMap (I := I) (M := U)) k) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr (hU k)
    change IsIso (HomologicalComplex.homologyMap
      ((openChainsIso I U).inv ≫ smoothToSingularChainMap) k)
    rw [HomologicalComplex.homologyMap_comp]
    infer_instance
  have h₂ : QuasiIso (smoothToRealRelativeSequenceMap I U).τ₂ := by
    rw [quasiIso_iff]
    intro k
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact (ConcreteCategory.isIso_iff_bijective _).mpr (hM k)
  have : QuasiIso (smoothToRealRelativeChainMap I U) :=
    HomologicalComplex.HomologySequence.quasiIso_τ₃ (smoothToRealRelativeSequenceMap I U)
      (relShortComplex_shortExact (U : Set M)) (relativeRealSequence_shortExact (U : Set M))
      h₁ h₂
  exact (ConcreteCategory.isIso_iff_bijective _).mp inferInstance

end General

section FiniteDimensional
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- The actual relative comparison is bijective for every open pair of a sigma-compact manifold. -/
theorem smoothToRealRelativeHomology_bijective (U : Opens M) (n : ℕ) :
    Function.Bijective (HomologicalComplex.homologyMap (smoothToRealRelativeChainMap I U) n) := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  apply smoothToRealRelativeHomology_bijective_of_absolute I U
  · exact smoothToSingularHomologyMap_bijective I
  · exact smoothToSingularHomologyMap_bijective I

/-- The local smooth relative presentation maps bijectively to the actual continuous relative homology. -/
theorem localSmoothToRealHomology_bijective (U : Opens M) (n : ℕ) :
    Function.Bijective (localSmoothToRealHomology I U n) :=
  (smoothToRealRelativeHomology_bijective I U n).comp
    (locRelHomologyEquiv I (U : Set M) n).bijective

end FiniteDimensional

end IndexTheory.SpinCIndex.SmoothRealRelativeHomology
