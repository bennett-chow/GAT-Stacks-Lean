import IndexTheory.DeRham.SmoothContinuousComparison
import DifferentialGeometry.Topology.Homology.Relative

/-! # Smooth and continuous relative homology of open pairs

For an open subset `A` of a manifold `M`, forgetting smoothness induces a map from smooth
relative chains to the ordinary relative singular chain complex. This map commutes with the
projection and the connecting homomorphism of the pair. Absolute comparison on `M` and `A`
therefore implies relative comparison, and gives an unconditional comparison for open pairs in
finite-dimensional, boundaryless, σ-compact Hausdorff smooth manifolds.
-/

noncomputable section

open Manifold CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicTopology
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]

private abbrev continuousRelativeSequence (A : Opens M) :=
  DifferentialGeometry.Homology.relativeShortComplex (TopCat.of M) (A : Set M)
    (ModuleCat.of ℝ (ULift.{0} ℝ))

private def ambientChainsComparison (A : Opens M) :
    smoothChainComplex I M ⟶ (continuousRelativeSequence A).X₂ :=
  smoothToSingularChainMap

private def subspaceChainsComparison (A : Opens M) :
    smoothChainComplex I A ⟶ (continuousRelativeSequence A).X₁ :=
  smoothToSingularChainMap

private def openChainsComparison (A : Opens M) :
    chainsInComplex I M (A : Set M) ⟶ (continuousRelativeSequence A).X₁ :=
  (openChainsIso I A).inv ≫ subspaceChainsComparison (I := I) A

private theorem openChainsComparison_inclusion (A : Opens M) :
    chainsInInclusion I M A ≫ ambientChainsComparison (I := I) A =
      openChainsComparison A ≫ (continuousRelativeSequence A).f := by
  apply (cancel_epi (openChainsIso I A).hom).mp
  simp only [openChainsComparison, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  apply HomologicalComplex.hom_ext
  intro k
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  exact smoothToSingularChain_natural (Subtype.val : A → M) contMDiff_subtype_val k c

/-- Forgetting smoothness on relative chains of the open pair `(M, A)`. -/
def smoothToSingularRelativeChainMap (A : Opens M) :
    relChainComplex I M (A : Set M) ⟶
      DifferentialGeometry.Homology.relativeChainComplex (TopCat.of M) (A : Set M)
        (ModuleCat.of ℝ (ULift.{0} ℝ)) :=
  (CokernelCofork.IsColimit.desc' (relShortComplex_shortExact (I := I) (M := M) A).gIsCokernel
    (ambientChainsComparison (I := I) A ≫ (continuousRelativeSequence A).g) (by
      change chainsInInclusion I M A ≫ ambientChainsComparison A ≫
        (continuousRelativeSequence A).g = 0
      rw [← Category.assoc, openChainsComparison_inclusion, Category.assoc,
        (continuousRelativeSequence A).zero, comp_zero])).1

/-- The relative comparison is the descent of the actual absolute chain comparison. -/
theorem relProjection_smoothToSingularRelativeChainMap (A : Opens M) :
    relProjection I M A ≫ smoothToSingularRelativeChainMap (I := I) A =
      smoothToSingularChainMap (I := I) (M := M) ≫
        DifferentialGeometry.Homology.relativeProjection (TopCat.of M) (A : Set M)
          (ModuleCat.of ℝ (ULift.{0} ℝ)) :=
  (CokernelCofork.IsColimit.desc' (relShortComplex_shortExact (I := I) (M := M) A).gIsCokernel
    (ambientChainsComparison (I := I) A ≫ (continuousRelativeSequence A).g) _).2

private def relativeComparisonSequenceMap (A : Opens M) :
    relShortComplex I M (A : Set M) ⟶ continuousRelativeSequence A where
  τ₁ := openChainsComparison A
  τ₂ := ambientChainsComparison A
  τ₃ := smoothToSingularRelativeChainMap A
  comm₁₂ := (openChainsComparison_inclusion A).symm
  comm₂₃ := (relProjection_smoothToSingularRelativeChainMap A).symm

/-- The map from smooth relative homology to ordinary relative singular homology. -/
def smoothToSingularRelativeHomologyMap (A : Opens M) (k : ℕ) :
    relHomology I M (A : Set M) k →ₗ[ℝ]
      DifferentialGeometry.Homology.relativeHomology (TopCat.of M) (A : Set M)
        (ModuleCat.of ℝ (ULift.{0} ℝ)) k :=
  (HomologicalComplex.homologyMap (smoothToSingularRelativeChainMap (I := I) A) k).hom

/-- Compatibility of relative comparison with projection from absolute homology. -/
theorem relProjection_smoothToSingularRelativeHomologyMap (A : Opens M) (k : ℕ) :
    HomologicalComplex.homologyMap (relProjection I M A) k ≫
        ModuleCat.ofHom (smoothToSingularRelativeHomologyMap (I := I) A k) =
      ModuleCat.ofHom (smoothToSingularHomologyMap (I := I) (M := M) k) ≫
        HomologicalComplex.homologyMap
          (DifferentialGeometry.Homology.relativeProjection (TopCat.of M) (A : Set M)
            (ModuleCat.of ℝ (ULift.{0} ℝ))) k := by
  exact (HomologicalComplex.homologyMap_comp (relProjection I M A)
    (smoothToSingularRelativeChainMap (I := I) A) k).symm.trans
      ((congrArg (fun f => HomologicalComplex.homologyMap f k)
        (relProjection_smoothToSingularRelativeChainMap (I := I) A)).trans
        (HomologicalComplex.homologyMap_comp _ _ k))

/-- Comparison commutes with the connecting map into the homology of the open subset. -/
theorem smoothToSingularRelativeHomologyMap_connecting (A : Opens M) (k : ℕ) :
    ModuleCat.ofHom (smoothToSingularRelativeHomologyMap (I := I) A (k + 1)) ≫
        DifferentialGeometry.Homology.relativeConnecting (TopCat.of M) (A : Set M)
          (ModuleCat.of ℝ (ULift.{0} ℝ)) k =
      relConnectingOpen I A k ≫
        ModuleCat.ofHom (smoothToSingularHomologyMap (I := I) (M := A) k) := by
  have h := HomologicalComplex.HomologySequence.δ_naturality
    (relativeComparisonSequenceMap (I := I) A)
    (relShortComplex_shortExact (I := I) (M := M) A)
    (DifferentialGeometry.Homology.relativeShortExact (TopCat.of M) (A : Set M)
      (ModuleCat.of ℝ (ULift.{0} ℝ)))
    (k + 1) k (by simp)
  have hc : HomologicalComplex.homologyMap (openChainsComparison (I := I) A) k =
      (openHomologyIso I A k).inv ≫
        ModuleCat.ofHom (smoothToSingularHomologyMap (I := I) (M := A) k) :=
    HomologicalComplex.homologyMap_comp (openChainsIso I A).inv
      (subspaceChainsComparison (I := I) A) k
  exact h.symm.trans ((congrArg (fun f => relConnecting I M A k ≫ f) hc).trans
    (Category.assoc (relConnecting I M A k) (openHomologyIso I A k).inv
      (ModuleCat.ofHom (smoothToSingularHomologyMap (I := I) (M := A) k))).symm)

/-- Relative comparison follows from the absolute comparisons on the ambient manifold and
its open subset. -/
theorem smoothToSingularRelativeHomologyMap_bijective_of_absolute_and_subspace (A : Opens M)
    (hM : ∀ k, Function.Bijective (smoothToSingularHomologyMap (I := I) (M := M) k))
    (hA : ∀ k, Function.Bijective (smoothToSingularHomologyMap (I := I) (M := A) k)) (k : ℕ) :
    Function.Bijective (smoothToSingularRelativeHomologyMap (I := I) A k) := by
  have h₂ : QuasiIso (smoothToSingularChainMap (I := I) (M := M)) := by
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact (ConcreteCategory.isIso_iff_bijective _).mpr (hM n)
  have h₁ : QuasiIso (openChainsComparison (I := I) A) := by
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    change IsIso (HomologicalComplex.homologyMap
      ((openChainsIso I A).inv ≫ subspaceChainsComparison (I := I) A) n)
    rw [HomologicalComplex.homologyMap_comp]
    have : IsIso (HomologicalComplex.homologyMap (subspaceChainsComparison (I := I) A) n) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr (hA n)
    infer_instance
  have hrel : QuasiIso (smoothToSingularRelativeChainMap (I := I) A) :=
    HomologicalComplex.HomologySequence.quasiIso_τ₃ (relativeComparisonSequenceMap (I := I) A)
      (relShortComplex_shortExact (I := I) (M := M) A)
      (DifferentialGeometry.Homology.relativeShortExact (TopCat.of M) (A : Set M)
        (ModuleCat.of ℝ (ULift.{0} ℝ))) h₁ h₂
  exact (ConcreteCategory.isIso_iff_bijective _).mp
    (inferInstanceAs (IsIso (HomologicalComplex.homologyMap
      (smoothToSingularRelativeChainMap (I := I) A) k)))

section Manifold

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]

/-- Smooth and continuous relative homology agree for every open pair in a σ-compact Hausdorff
manifold without boundary. -/
theorem smoothToSingularRelativeHomologyMap_bijective [T2Space M] [SigmaCompactSpace M]
    (A : Opens M) (k : ℕ) :
    Function.Bijective (smoothToSingularRelativeHomologyMap (I := I) A k) := by
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace A := ChartedSpace.locallyCompactSpace H A
  have : SigmaCompactSpace A := inferInstance
  exact smoothToSingularRelativeHomologyMap_bijective_of_absolute_and_subspace A
    (smoothToSingularHomologyMap_bijective I) (smoothToSingularHomologyMap_bijective I) k

end Manifold

end IndexTheory.DeRham
