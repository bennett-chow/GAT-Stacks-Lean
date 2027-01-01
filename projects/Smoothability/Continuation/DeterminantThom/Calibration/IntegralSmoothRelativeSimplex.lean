import Continuation.DeterminantThom.Calibration.SmoothContinuousSimplex
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ChainsIn
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.Relative
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ModuleHomologyClasses

/-! Original model-simplex and calibrated determinant-class producer. -/


noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace
open DifferentialGeometry.Topology IndexTheory.DeRham
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.IntegralSmoothRelativeSimplex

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

end IndexTheory.SpinCIndex.IntegralSmoothRelativeSimplex
