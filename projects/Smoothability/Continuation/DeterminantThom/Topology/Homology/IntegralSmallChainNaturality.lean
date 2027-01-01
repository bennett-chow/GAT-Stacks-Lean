/- Selected original producer at IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252.
Import and receiving API adaptations are recorded separately. -/

import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SmallComplex
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.CarrierMaps

/-! # IntegralSmallChainNaturality
Original integral Thom producer dependency on the actual carriers. -/

noncomputable section
namespace IndexTheory.Index.IntegralSmallChainNaturality
open CategoryTheory DifferentialGeometry.Topology Set
universe u v w
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {ι : Type v} {κ : Type w}

/-- An actual continuous map sends small chains to small chains when each
source carrier is mapped into some target carrier. No open-cover hypothesis
is needed for this strict chain-level map. -/
theorem maps_small (n : ℕ) (f : C(X, Y)) (U : ι → Set X) (V : κ → Set Y)
    (hf : ∀ i, ∃ j, MapsTo f (U i) (V j))
    {c : (integralSingularChains X).X n} (hc : c ∈ integralSingularSmallChains n U) :
    (integralSingularChainMap f).f n c ∈ integralSingularSmallChains n V := by
  have h : integralSingularSmallChains n U ≤
      Submodule.comap ((integralSingularChainMap f).f n).hom (integralSingularSmallChains n V) := by
    apply iSup_le
    intro i c hc
    obtain ⟨j, hj⟩ := hf i
    exact Submodule.mem_iSup_of_mem j (integralSingularChainsIn_map n f hj hc)
  exact h hc

/-- Restriction of the genuine induced singular chain map. -/
def map (f : C(X, Y)) (U : ι → Set X) (V : κ → Set Y)
    (hf : ∀ i, ∃ j, MapsTo f (U i) (V j)) :
    integralSingularSmallComplex U ⟶ integralSingularSmallComplex V where
  f n := ModuleCat.ofHom (((integralSingularChainMap f).f n).hom.restrict
    (fun _ hc => maps_small n f U V hf hc))
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    exact congrArg (fun q : (integralSingularChains X).X i ⟶ (integralSingularChains Y).X j =>
      q c.val)
      ((integralSingularChainMap f).comm i j)

/-- The naturality square commutes on the original chains, not only after
passing to homology. -/
theorem inclusion_naturality (f : C(X, Y)) (U : ι → Set X) (V : κ → Set Y)
    (hf : ∀ i, ∃ j, MapsTo f (U i) (V j)) :
    map f U V hf ≫ integralSingularSmallInclusion V =
      integralSingularSmallInclusion U ≫ integralSingularChainMap f := rfl

/-- The induced cover on the original subspace A. -/
def subspaceCover (A : Set X) (U : ι → Set X) : ι → Set A :=
  fun i => Subtype.val ⁻¹' U i

/-- The actual subspace inclusion restricted to the induced small complex. -/
def subspaceInclusion (A : Set X) (U : ι → Set X) :
    integralSingularSmallComplex (subspaceCover A U) ⟶ integralSingularSmallComplex U :=
  map (singularSubspaceInclusion A) (subspaceCover A U) U (fun i => ⟨i, fun _ h => h⟩)

/-- The pair square retains the genuine original subspace map. -/
theorem subspace_square (A : Set X) (U : ι → Set X) :
    subspaceInclusion A U ≫ integralSingularSmallInclusion U =
      integralSingularSmallInclusion (subspaceCover A U) ≫
        integralSingularChainMap (singularSubspaceInclusion A) := rfl

/-- The actual restricted inclusion remains degreewise injective. -/
theorem subspaceInclusion_injective (A : Set X) (U : ι → Set X) (n : ℕ) :
    Function.Injective ((subspaceInclusion A U).f n) := by
  intro c d h
  apply Subtype.ext
  apply integralSingularChainInclusion_injective n A
  exact congrArg Subtype.val h

/-- The pulled-back carrier cover is open when the given cover is open. -/
theorem subspaceCover_open (A : Set X) (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) :
    ∀ i, IsOpen (subspaceCover A U i) := fun i => (hU i).preimage continuous_subtype_val

omit [TopologicalSpace X] in
/-- The original cover covers every point of the actual subspace. -/
theorem subspaceCover_covers (A : Set X) (U : ι → Set X) (hU : ∀ x, ∃ i, x ∈ U i) :
    ∀ x : A, ∃ i, x ∈ subspaceCover A U i := fun x => hU x.val

end IndexTheory.Index.IntegralSmallChainNaturality
