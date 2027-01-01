import Continuation.KirbySiebenmannE8PlumbingHomology.Tree
import Smoothability.Topology.MayerVietorisSplitting
import Smoothability.Kummer.ResolutionHomology

/-! Higher integral singular homology of the actual compact E₈ plumbing. -/
noncomputable section
open Set Topology TopologicalSpace DifferentialGeometry.Topology
namespace Smoothability.EightPlumbing
open Kummer

private theorem high_union {X : Type} [TopologicalSpace X] (U V : Opens X) (d : ℕ)
    [Subsingleton (integralSingularHomology (d + 3) U)]
    [Subsingleton (integralSingularHomology (d + 3) V)] [ContractibleSpace ↥(U ⊓ V)] :
    Subsingleton (integralSingularHomology (d + 3) ↥(U ⊔ V)) := by
  let T : Set X := (U ⊔ V : Opens X)
  let A := (Subtype.val : T → X) ⁻¹' (U : Set X)
  let B := (Subtype.val : T → X) ⁻¹' (V : Set X)
  have hU : (U : Set X) ⊆ range (Subtype.val : T → X) := fun p hp => ⟨⟨p, Or.inl hp⟩, rfl⟩
  have hV : (V : Set X) ⊆ range (Subtype.val : T → X) := fun p hp => ⟨⟨p, Or.inr hp⟩, rfl⟩
  let e₁ : A ≃ₜ U := IsEmbedding.subtypeVal.homeomorphOfSubsetRange hU
  let e₂ : B ≃ₜ V := IsEmbedding.subtypeVal.homeomorphOfSubsetRange hV
  let e : ↥(A ∩ B) ≃ₜ ↥(U ⊓ V) :=
    IsEmbedding.subtypeVal.homeomorphOfSubsetRange (inter_subset_left.trans hU)
  let : ContractibleSpace ↥(A ∩ B) := e.contractibleSpace
  let := integralSingularHomology_subsingleton_of_contractible (d + 2) (by omega) ↥(A ∩ B)
  let := integralSingularHomology_subsingleton_of_contractible (d + 3) (by omega) ↥(A ∩ B)
  let : Subsingleton (integralSingularHomology (d + 3) A) :=
    (integralSingularHomologyHomotopyEquiv _ e₁.toHomotopyEquiv).injective.subsingleton
  let : Subsingleton (integralSingularHomology (d + 3) B) :=
    (integralSingularHomologyHomotopyEquiv _ e₂.toHomotopyEquiv).injective.subsingleton
  have hs := homologyCoverInclusion_bijective (U.isOpen.preimage continuous_subtype_val)
    (V.isOpen.preimage continuous_subtype_val) (eq_univ_of_forall (fun z : T => z.property)) (d + 2)
  exact hs.surjective.subsingleton

private theorem high_enlarged (i : Fin 8) (d : ℕ) :
    Subsingleton (integralSingularHomology (d + 3) (enlargedBlock i)) := by
  let := resolution_homology_subsingleton_of_two_lt (n := d + 3) (by omega)
  let : Subsingleton (integralSingularHomology (d + 3) ProjectiveLine) :=
    (integralSingularHomologyHomotopyEquiv _
      resolutionProjectiveLineHomotopyEquiv.symm).injective.subsingleton
  let : Subsingleton (integralSingularHomology (d + 3) DiskBundle) :=
    (homologyMap_zeroSection_bijective _).surjective.subsingleton
  exact (homologyMap_central_bijective i _).surjective.subsingleton

private theorem high_stage (n d : ℕ) (hn : n + 1 ≤ 8) :
    Subsingleton (integralSingularHomology (d + 3) (initialBlocks (n + 1))) := by
  induction n with
  | zero => rw [prefix_one]; exact high_enlarged 0 d
  | succ n ih =>
    let k : Fin 8 := ⟨n + 1, by omega⟩
    let := ih (by omega)
    let := high_enlarged k d
    let := contractible_prefix_overlap k (by change 0 < n + 1; omega)
    change Subsingleton (integralSingularHomology (d + 3) (initialBlocks (k.val + 1)))
    rw [← prefix_step k]
    exact high_union _ _ d

/-- Vanishing includes the original absolute H₃ and H₄ of the compact four-manifold,
which enter the long exact sequence for its actual boundary. -/
theorem integralHomology_subsingleton_of_two_lt {k : ℕ} (hk : 2 < k) :
    Subsingleton (integralSingularHomology k Plumbing) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 3 := ⟨k - 3, by omega⟩
  let e : ↥(initialBlocks 8) ≃ₜ Plumbing :=
    (Homeomorph.setCongr
      (congrArg (fun U : Opens Plumbing => (U : Set Plumbing)) prefix_final)).trans
      (Homeomorph.Set.univ Plumbing)
  let := high_stage 7 d (by decide)
  exact (integralSingularHomologyHomotopyEquiv _ e.toHomotopyEquiv).surjective.subsingleton

end Smoothability.EightPlumbing
