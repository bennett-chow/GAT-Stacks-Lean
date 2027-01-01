import IndexTheory.SpinCIndex.Applications.IntegralRealRelativeHomology
import IndexTheory.SpinCIndex.Applications.SmoothRealRelativeHomology
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ChainsIn

/-!
# The same integral and smooth relative simplex class

A smooth simplex whose faces lie in a subset defines an ORIGINAL integral
relative cycle with coefficient one. No local generator is chosen by a
vector-space isomorphism. For an open subset, actual coefficient change
and the smooth/continuous relative comparison carry this integer class to
the class of that SAME smooth simplex, retaining its orientation and sign.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace
open DifferentialGeometry.Topology IndexTheory.DeRham
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.IntegralSmoothRelativeSimplex
open SingularRealRelativeHomology IntegralRealRelativeHomology SmoothRealRelativeHomology
universe u
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

private theorem integralProjection_zero_of_carried (n : ℕ) (A : Set M)
    (σ : integralSingularSimplex n M)
    (hσ : Set.range (integralSingularSimplexEquiv n M σ) ⊆ A) :
    ((integralRelativeChainSequence A).g.f n) (integralSimplexChain n σ) = 0 := by
  have h := congrArg (fun f => f.f n
    (integralSimplexChain n (integralSingularSimplexRestriction n A σ hσ)))
    (cokernel.condition (integralSingularChainMap (singularSubspaceInclusion A)))
  change ((integralRelativeChainSequence A).g.f n)
    ((integralSingularChainMap (singularSubspaceInclusion A)).f n
      (integralSimplexChain n (integralSingularSimplexRestriction n A σ hσ))) = 0 at h
  rw [integralSimplexChain_map, integralSingularSimplexRestriction_inclusion] at h
  exact h

private theorem integralProjection_zero_of_smooth_carried (n : ℕ) (A : Set M)
    (σ : SmoothSimplex I M n) (hσ : ∀ x, σ.1 x ∈ A) :
    ((integralRelativeChainSequence A).g.f n) (integralSimplexChain n σ.toSingularSimplex) = 0 := by
  apply integralProjection_zero_of_carried
  rintro _ ⟨x, rfl⟩
  change σ.1 ((stdSimplexAffHomeomorph n).symm x) ∈ A
  exact hσ _

/-- The original integral relative cycle of a smooth simplex with carried faces. -/
def integralSmoothRelativeCycle (n : ℕ) (A : Set M) (σ : SmoothSimplex I M (n + 1))
    (hσ : ∀ (i : Fin (n + 2)) x, (σ.face i).1 x ∈ A) :
    LinearMap.ker ((integralRelativeChains A).sc (n + 1)).g.hom :=
  ⟨((integralRelativeChainSequence A).g.f (n + 1))
    (integralSimplexChain (n + 1) σ.toSingularSimplex), by
    have h := congrArg (fun f => f (integralSimplexChain (n + 1) σ.toSingularSimplex))
      ((integralRelativeChainSequence A).g.comm (n + 1) n)
    change (integralRelativeChains A).d (n + 1) n
        (((integralRelativeChainSequence A).g.f (n + 1))
          (integralSimplexChain (n + 1) σ.toSingularSimplex)) =
      ((integralRelativeChainSequence A).g.f n)
        ((integralSingularChains M).d (n + 1) n
          (integralSimplexChain (n + 1) σ.toSingularSimplex)) at h
    change (integralRelativeChains A).d (n + 1) ((ComplexShape.down ℕ).next (n + 1)) _ = 0
    rw [ChainComplex.next_nat_succ, h, integralSimplexChain_boundary]
    erw [map_sum]
    apply Finset.sum_eq_zero
    intro i _
    erw [map_zsmul, ← SmoothSimplex.toSingularSimplex_face,
      integralProjection_zero_of_smooth_carried n A (σ.face i) (hσ i)]
    change ((-1 : ℤ) ^ i.val) • (0 : (integralRelativeChains A).X n) = 0
    exact zsmul_zero (α := (integralRelativeChains A).X n) ((-1 : ℤ) ^ i.val)⟩

/-- The coefficient-one class of that same simplex in the original integral relative homology. -/
def integralSmoothRelativeClass (n : ℕ) (A : Set M) (σ : SmoothSimplex I M (n + 1))
    (hσ : ∀ (i : Fin (n + 2)) x, (σ.face i).1 x ∈ A) :
    integralRelativeHomology (n + 1) A :=
  moduleHomologyClass ((integralRelativeChains A).sc (n + 1))
    (integralSmoothRelativeCycle n A σ hσ)

/-- The coefficient-one smooth relative cycle of the same simplex. -/
def smoothRelativeSimplexCycle (n : ℕ) (A : Set M) (σ : SmoothSimplex I M (n + 1))
    (hσ : ∀ (i : Fin (n + 2)) x, (σ.face i).1 x ∈ A) :
    locRelCycles I A (n + 1) :=
  ⟨Finsupp.single σ 1, by
    rw [mem_locRelCycles_succ, smoothBoundary_single, one_smul, simplexBoundary]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    exact single_mem_locChainsIn (hσ i) 1⟩

private theorem moduleHomologyClass_eq_complexCycleClass
    (C : ChainComplex (ModuleCat.{u} ℝ) ℕ) (n : ℕ)
    (z : LinearMap.ker (C.sc n).g.hom) :
    moduleHomologyClass (C.sc n) z = complexCycleClass C n z := by
  apply (ModuleCat.mono_iff_injective (C.homologyι n)).mp inferInstance
  erw [complexCycleClass_homologyι]

theorem coefficientRelativeHomology_integralSmoothRelativeClass
    (n : ℕ) (U : Opens M) (σ : SmoothSimplex I M (n + 1))
    (hσ : ∀ (i : Fin (n + 2)) x, (σ.face i).1 x ∈ U) :
    coefficientRelativeHomology (n + 1) (U : Set M)
      (integralSmoothRelativeClass (I := I) (M := M) n (U : Set M) σ hσ) =
      localSmoothToRealHomology I U (n + 1)
        (locRelClass I (U : Set M) (n + 1)
          (smoothRelativeSimplexCycle (I := I) (M := M) n (U : Set M) σ hσ)) := by
  change coefficientRelativeHomology (n + 1) (U : Set M)
    (moduleHomologyClass ((integralRelativeChains (U : Set M)).sc (n + 1)) _) = _
  erw [coefficientRelativeHomology_class (n + 1) (U : Set M)
    (integralSmoothRelativeCycle (I := I) (M := M) n (U : Set M) σ hσ),
    moduleHomologyClass_eq_complexCycleClass (relativeRealChains (U : Set M)) (n + 1)
      (relativeCoefficientCycle (n + 1) (U : Set M) (integralSmoothRelativeCycle (I := I) (M := M) n (U : Set M) σ hσ))]
  rw [localSmoothToRealHomology_class I U (n + 1) (smoothRelativeSimplexCycle (I := I) (M := M) n (U : Set M) σ hσ)]
  apply congrArg (complexCycleClass (relativeRealChains (U : Set M)) (n + 1))
  apply Subtype.ext
  rw [localSmoothToRealCycle_val]
  change (relativeCoefficientChainMap (U : Set M)).f (n + 1)
    (((integralRelativeChainSequence (U : Set M)).g.f (n + 1))
      (integralSimplexChain (n + 1) σ.toSingularSimplex)) = _
  have h := congrArg (fun f => f.f (n + 1)
    (integralSimplexChain (n + 1) σ.toSingularSimplex))
    (relativeCoefficientChainMap_quotient (U : Set M))
  change (relativeCoefficientChainMap (U : Set M)).f (n + 1)
      (((integralRelativeChainSequence (U : Set M)).g.f (n + 1))
        (integralSimplexChain (n + 1) σ.toSingularSimplex)) =
    ((relativeRealSequence (U : Set M)).g.f (n + 1))
      (IntegralRealHomology.coefficientChain (n + 1)
        (integralSimplexChain (n + 1) σ.toSingularSimplex)) at h
  rw [h, IntegralRealHomology.coefficientChain_simplex]
  change _ = ((relativeRealSequence (U : Set M)).g.f (n + 1))
    (smoothToSingularChain (n + 1) (Finsupp.single σ 1))
  rw [smoothToSingularChain_single, one_smul]
  rfl

end IndexTheory.SpinCIndex.IntegralSmoothRelativeSimplex
