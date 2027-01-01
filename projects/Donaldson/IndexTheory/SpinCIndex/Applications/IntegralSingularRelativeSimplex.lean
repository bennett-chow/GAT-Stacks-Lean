import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ChainsIn
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SimplexBoundary
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ModuleHomologyConnecting
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeMaps
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ModuleHomologyMaps

/-!
# Original integral relative classes of continuous singular simplices

This construction works on the topological simplex and its boundary subspaces,
where no artificial smooth-manifold structure should be introduced. All chains,
faces, relative quotients and connecting maps are the original singular ones.
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Set
open DifferentialGeometry.Topology
namespace IndexTheory.SpinCIndex.IntegralSingularRelativeSimplex
universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

theorem relativeProjection_simplex_eq_zero (n : ℕ) (A : Set X)
    (σ : integralSingularSimplex n X)
    (hσ : range (integralSingularSimplexEquiv n X σ) ⊆ A) :
    ((integralRelativeChainSequence A).g.f n) (integralSimplexChain n σ) = 0 := by
  have h := congrArg (fun f => f.f n
    (integralSimplexChain n (integralSingularSimplexRestriction n A σ hσ)))
    (cokernel.condition (integralSingularChainMap (singularSubspaceInclusion A)))
  change ((integralRelativeChainSequence A).g.f n)
    ((integralSingularChainMap (singularSubspaceInclusion A)).f n
      (integralSimplexChain n (integralSingularSimplexRestriction n A σ hσ))) = 0 at h
  rw [integralSimplexChain_map, integralSingularSimplexRestriction_inclusion] at h
  exact h

def relativeSimplexCycle (n : ℕ) (A : Set X) (σ : integralSingularSimplex (n + 1) X)
    (hσ : ∀ i : Fin (n + 2), range (integralSingularSimplexEquiv n X
      ((TopCat.toSSet.obj (TopCat.of X)).δ i σ)) ⊆ A) :
    LinearMap.ker ((integralRelativeChains A).sc (n + 1)).g.hom :=
  ⟨((integralRelativeChainSequence A).g.f (n + 1)) (integralSimplexChain (n + 1) σ), by
    have h := congrArg (fun f => f (integralSimplexChain (n + 1) σ))
      ((integralRelativeChainSequence A).g.comm (n + 1) n)
    change (integralRelativeChains A).d (n + 1) n
        (((integralRelativeChainSequence A).g.f (n + 1)) (integralSimplexChain (n + 1) σ)) =
      ((integralRelativeChainSequence A).g.f n)
        ((integralSingularChains X).d (n + 1) n (integralSimplexChain (n + 1) σ)) at h
    change (integralRelativeChains A).d (n + 1) ((ComplexShape.down ℕ).next (n + 1)) _ = 0
    rw [ChainComplex.next_nat_succ, h, integralSimplexChain_boundary]
    erw [map_sum]
    apply Finset.sum_eq_zero
    intro i _
    erw [map_zsmul, relativeProjection_simplex_eq_zero n A _ (hσ i)]
    exact zsmul_zero (α := (integralRelativeChains A).X n) ((-1 : ℤ) ^ i.val)⟩

def relativeSimplexClass (n : ℕ) (A : Set X) (σ : integralSingularSimplex (n + 1) X)
    (hσ : ∀ i : Fin (n + 2), range (integralSingularSimplexEquiv n X
      ((TopCat.toSSet.obj (TopCat.of X)).δ i σ)) ⊆ A) :
    integralRelativeHomology (n + 1) A :=
  moduleHomologyClass ((integralRelativeChains A).sc (n + 1)) (relativeSimplexCycle n A σ hσ)

def boundaryChain (n : ℕ) (A : Set X) (σ : integralSingularSimplex (n + 1) X)
    (hσ : ∀ i : Fin (n + 2), range (integralSingularSimplexEquiv n X
      ((TopCat.toSSet.obj (TopCat.of X)).δ i σ)) ⊆ A) :
    (integralSingularChains A).X n :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • integralSimplexChain n
    (integralSingularSimplexRestriction n A ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) (hσ i))

theorem boundaryChain_inclusion (n : ℕ) (A : Set X) (σ : integralSingularSimplex (n + 1) X)
    (hσ : ∀ i : Fin (n + 2), range (integralSingularSimplexEquiv n X
      ((TopCat.toSSet.obj (TopCat.of X)).δ i σ)) ⊆ A) :
    (integralSingularChainMap (singularSubspaceInclusion A)).f n (boundaryChain n A σ hσ) =
      (integralSingularChains X).d (n + 1) n (integralSimplexChain (n + 1) σ) := by
  rw [integralSimplexChain_boundary]
  change (integralSingularChainMap (singularSubspaceInclusion A)).f n
    (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • integralSimplexChain n
      (integralSingularSimplexRestriction n A _ (hσ i))) = _
  erw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  erw [map_zsmul, integralSimplexChain_map, integralSingularSimplexRestriction_inclusion]

def boundaryCycle (n : ℕ) (A : Set X) (σ : integralSingularSimplex (n + 1) X)
    (hσ : ∀ i : Fin (n + 2), range (integralSingularSimplexEquiv n X
      ((TopCat.toSSet.obj (TopCat.of X)).δ i σ)) ⊆ A) :
    LinearMap.ker ((integralSingularChains A).sc n).g.hom :=
  ⟨boundaryChain n A σ hσ,
    (integralRelativeChainSequence_shortExact A).d_eq_zero_of_f_eq_d_apply
      (n + 1) n (integralSimplexChain (n + 1) σ) (boundaryChain n A σ hσ)
      (boundaryChain_inclusion n A σ hσ) ((ComplexShape.down ℕ).next n)⟩

theorem connecting_relativeSimplexClass (n : ℕ) (A : Set X) (σ : integralSingularSimplex (n + 1) X)
    (hσ : ∀ i : Fin (n + 2), range (integralSingularSimplexEquiv n X
      ((TopCat.toSSet.obj (TopCat.of X)).δ i σ)) ⊆ A) :
    integralRelativeConnecting n A (relativeSimplexClass n A σ hσ) =
      moduleHomologyClass ((integralSingularChains A).sc n) (boundaryCycle n A σ hσ) := by
  exact moduleHomologyClass_connecting (integralRelativeChainSequence_shortExact A)
    (n + 1) n (by simp) (relativeSimplexCycle n A σ hσ)
    (integralSimplexChain (n + 1) σ) rfl
    (boundaryCycle n A σ hσ) (boundaryChain_inclusion n A σ hσ)

theorem simplexMap_face (n : ℕ) (f : C(X, Y))
    (σ : integralSingularSimplex (n + 1) X) (i : Fin (n + 2)) :
    (TopCat.toSSet.obj (TopCat.of Y)).δ i (integralSingularSimplexMap (n + 1) f σ) =
      integralSingularSimplexMap n f ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) := by
  rfl

theorem relativeSimplexClass_map (n : ℕ) {A : Set X} {B : Set Y}
    (f : C(X, Y)) (hf : MapsTo f A B)
    (σ : integralSingularSimplex (n + 1) X) (τ : integralSingularSimplex (n + 1) Y)
    (hσ : ∀ i : Fin (n + 2), range (integralSingularSimplexEquiv n X
      ((TopCat.toSSet.obj (TopCat.of X)).δ i σ)) ⊆ A)
    (hτ : ∀ i : Fin (n + 2), range (integralSingularSimplexEquiv n Y
      ((TopCat.toSSet.obj (TopCat.of Y)).δ i τ)) ⊆ B)
    (hmap : integralSingularSimplexMap (n + 1) f σ = τ) :
    integralRelativeHomologyMap (n + 1) f hf (relativeSimplexClass n A σ hσ) =
      relativeSimplexClass n B τ hτ := by
  change HomologicalComplex.homologyMap (integralRelativeChainMap f hf) (n + 1)
    (moduleHomologyClass ((integralRelativeChains A).sc (n + 1)) _) = _
  erw [moduleHomologyClass_map ((HomologicalComplex.shortComplexFunctor _ _ (n + 1)).map
    (integralRelativeChainMap f hf))]
  apply congrArg (moduleHomologyClass ((integralRelativeChains B).sc (n + 1)))
  apply Subtype.ext
  have h := congrArg (fun k => k.f (n + 1) (integralSimplexChain (n + 1) σ))
    (integralRelativeSequenceMap f hf).comm₂₃
  change ((integralRelativeChainSequence B).g.f (n + 1))
    ((integralSingularChainMap f).f (n + 1) (integralSimplexChain (n + 1) σ)) = _ at h
  rw [integralSimplexChain_map, hmap] at h
  exact h.symm

end IndexTheory.SpinCIndex.IntegralSingularRelativeSimplex
