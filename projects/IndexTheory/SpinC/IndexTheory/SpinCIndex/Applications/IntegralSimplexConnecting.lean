import IndexTheory.SpinCIndex.Applications.IntegralSmoothRelativeSimplex
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ModuleHomologyConnecting
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ZeroHomologyMaps

/-!
# The original connecting image of a coefficient-one relative simplex

The SAME original relative connecting homomorphism sends a smooth relative
simplex class to the alternating sum of its actual faces in the specified
subspace. This is a chain-level identity, with no generator or degree
assumption. It is an input for the remaining integral model-degree computation.
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace
open DifferentialGeometry.Topology IndexTheory.DeRham
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.IntegralSimplexConnecting
open IntegralSmoothRelativeSimplex
universe u
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

private def faceInSubspace (n : ℕ) (A : Set M) (σ : SmoothSimplex I M (n + 1))
    (hσ : ∀ (i : Fin (n + 2)) x, (σ.face i).1 x ∈ A) (i : Fin (n + 2)) :
    integralSingularSimplex n A :=
  integralSingularSimplexRestriction n A (σ.face i).toSingularSimplex (by
    rintro _ ⟨x, rfl⟩
    change (σ.face i).1 ((stdSimplexAffHomeomorph n).symm x) ∈ A
    exact hσ i _)

def integralSmoothBoundaryChain (n : ℕ) (A : Set M) (σ : SmoothSimplex I M (n + 1))
    (hσ : ∀ (i : Fin (n + 2)) x, (σ.face i).1 x ∈ A) :
    (integralSingularChains A).X n :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • integralSimplexChain n (faceInSubspace n A σ hσ i)

theorem integralSmoothBoundaryChain_inclusion
    (n : ℕ) (A : Set M) (σ : SmoothSimplex I M (n + 1))
    (hσ : ∀ (i : Fin (n + 2)) x, (σ.face i).1 x ∈ A) :
    (integralSingularChainMap (singularSubspaceInclusion A)).f n
      (integralSmoothBoundaryChain n A σ hσ) =
      (integralSingularChains M).d (n + 1) n (integralSimplexChain (n + 1) σ.toSingularSimplex) := by
  rw [integralSimplexChain_boundary]
  change (integralSingularChainMap (singularSubspaceInclusion A)).f n
    (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • integralSimplexChain n (faceInSubspace n A σ hσ i)) = _
  erw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  erw [map_zsmul, integralSimplexChain_map]
  change (-1 : ℤ) ^ i.val • integralSimplexChain n
    (integralSingularSimplexMap n (singularSubspaceInclusion A)
      (integralSingularSimplexRestriction n A (σ.face i).toSingularSimplex _)) = _
  erw [integralSingularSimplexRestriction_inclusion, SmoothSimplex.toSingularSimplex_face]

theorem integralSmoothBoundaryChain_zero (A : Set M) (σ : SmoothSimplex I M 1)
    (hσ : ∀ (i : Fin 2) x, (σ.face i).1 x ∈ A) (x : stdSimplexAff 0) :
    integralSmoothBoundaryChain 0 A σ hσ =
      integralVertexChain (⟨(σ.face 0).1 x, hσ 0 x⟩ : A) -
        integralVertexChain (⟨(σ.face 1).1 x, hσ 1 x⟩ : A) := by
  have hvertex (i : Fin 2) : TopCat.toSSetObj₀Equiv (faceInSubspace 0 A σ hσ i) =
      (⟨(σ.face i).1 x, hσ i x⟩ : A) := by
    apply Subtype.ext
    change (σ.face i).1 _ = (σ.face i).1 x
    exact congrArg (fun z : stdSimplexAff 0 => (σ.face i).1 z) (Subsingleton.elim _ x)
  simp [integralSmoothBoundaryChain, Fin.sum_univ_two,
    integralSimplexChain_zero_vertex, hvertex, sub_eq_add_neg]

def integralSmoothBoundaryCycle (n : ℕ) (A : Set M) (σ : SmoothSimplex I M (n + 1))
    (hσ : ∀ (i : Fin (n + 2)) x, (σ.face i).1 x ∈ A) :
    LinearMap.ker ((integralSingularChains A).sc n).g.hom :=
  ⟨integralSmoothBoundaryChain n A σ hσ, by
    exact (integralRelativeChainSequence_shortExact A).d_eq_zero_of_f_eq_d_apply
      (n + 1) n (integralSimplexChain (n + 1) σ.toSingularSimplex)
      (integralSmoothBoundaryChain n A σ hσ)
      (integralSmoothBoundaryChain_inclusion n A σ hσ) ((ComplexShape.down ℕ).next n)⟩

theorem integralRelativeConnecting_integralSmoothRelativeClass
    (n : ℕ) (A : Set M) (σ : SmoothSimplex I M (n + 1))
    (hσ : ∀ (i : Fin (n + 2)) x, (σ.face i).1 x ∈ A) :
    integralRelativeConnecting n A (integralSmoothRelativeClass n A σ hσ) =
      moduleHomologyClass ((integralSingularChains A).sc n) (integralSmoothBoundaryCycle n A σ hσ) := by
  exact moduleHomologyClass_connecting (integralRelativeChainSequence_shortExact A)
    (n + 1) n (by simp) (integralSmoothRelativeCycle n A σ hσ)
    (integralSimplexChain (n + 1) σ.toSingularSimplex) rfl
    (integralSmoothBoundaryCycle n A σ hσ) (integralSmoothBoundaryChain_inclusion n A σ hσ)

end IndexTheory.SpinCIndex.IntegralSimplexConnecting
