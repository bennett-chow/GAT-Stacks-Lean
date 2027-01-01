import Continuation.DeterminantThom.Calibration.IntegralSmoothRelativeSimplex
import Continuation.SignatureRelativeSmooth.Comparison
import Continuation.SignatureRelativeCoefficients.Coefficients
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
      (relativeCoefficientCycle (n + 1) (U : Set M)
        (integralSmoothRelativeCycle (I := I) (M := M) n (U : Set M) σ hσ))]
  rw [localSmoothToRealHomology_class I U (n + 1)
    (smoothRelativeSimplexCycle (I := I) (M := M) n (U : Set M) σ hσ)]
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
