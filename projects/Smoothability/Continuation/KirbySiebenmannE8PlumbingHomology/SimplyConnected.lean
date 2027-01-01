import Continuation.KirbySiebenmannE8PlumbingHomology.Tree
import TauCeti.AlgebraicTopology.FundamentalGroup.VanKampen.Basic

/-! Simple connectivity of the entire compact plumbed space, including the closed seams. -/
noncomputable section
open Set Topology TopologicalSpace
namespace Smoothability.EightPlumbing
open Kummer TauCeti

private theorem simply_connected_union {X : Type} [TopologicalSpace X] (U V : Opens X)
    [SimplyConnectedSpace U] [SimplyConnectedSpace V] [ContractibleSpace ↥(U ⊓ V)] :
    SimplyConnectedSpace ↥(U ⊔ V) := by
  let T : Set X := (U ⊔ V : Opens X)
  let A := (Subtype.val : T → X) ⁻¹' (U : Set X)
  let B := (Subtype.val : T → X) ⁻¹' (V : Set X)
  have hU : (U : Set X) ⊆ range (Subtype.val : T → X) :=
    fun x h => ⟨⟨x, Or.inl h⟩, rfl⟩
  have hV : (V : Set X) ⊆ range (Subtype.val : T → X) :=
    fun x h => ⟨⟨x, Or.inr h⟩, rfl⟩
  let e₁ : A ≃ₜ U := IsEmbedding.subtypeVal.homeomorphOfSubsetRange hU
  let e₂ : B ≃ₜ V := IsEmbedding.subtypeVal.homeomorphOfSubsetRange hV
  let e : ↥(A ∩ B) ≃ₜ ↥(U ⊓ V) :=
    IsEmbedding.subtypeVal.homeomorphOfSubsetRange (inter_subset_left.trans hU)
  let : SimplyConnectedSpace A := e₁.toHomotopyEquiv.simplyConnectedSpace
  let : SimplyConnectedSpace B := e₂.toHomotopyEquiv.simplyConnectedSpace
  let : ContractibleSpace ↥(A ∩ B) := e.contractibleSpace
  have hcov : interior A ∪ interior B = univ := by
    rw [(U.isOpen.preimage continuous_subtype_val).interior_eq,
      (V.isOpen.preimage continuous_subtype_val).interior_eq]
    exact eq_univ_of_forall fun z => z.property
  exact simplyConnectedSpace_of_interior_union hcov (isPathConnected_iff_pathConnectedSpace.mpr
    (inferInstance : PathConnectedSpace ↥(A ∩ B)))

private theorem simplyConnected_stage (n : ℕ) (h : n + 1 ≤ 8) :
    SimplyConnectedSpace (initialBlocks (n + 1)) := by
  let : SimplyConnectedSpace ProjectiveLine :=
    resolutionProjectiveLineHomotopyEquiv.symm.simplyConnectedSpace
  let : SimplyConnectedSpace DiskBundle := coreBlockHomotopyEquiv.symm.simplyConnectedSpace
  let localInstance (i : Fin 8) : SimplyConnectedSpace (enlargedBlock i) :=
    (centralHomotopyEquiv i).symm.simplyConnectedSpace
  induction n with
  | zero =>
    rw [prefix_one]
    exact localInstance 0
  | succ n ih =>
    let k : Fin 8 := ⟨n + 1, by omega⟩
    let := ih (by omega)
    let := localInstance k
    let := contractible_prefix_overlap k (by change 0 < n + 1; omega)
    change SimplyConnectedSpace (initialBlocks (k.val + 1))
    rw [← prefix_step k]
    exact simply_connected_union _ _

theorem simplyConnectedSpace_plumbing : SimplyConnectedSpace Plumbing := by
  let e : ↥(initialBlocks 8) ≃ₜ Plumbing :=
    (Homeomorph.setCongr
      (congrArg (fun U : Opens Plumbing => (U : Set Plumbing)) prefix_final)).trans
      (Homeomorph.Set.univ Plumbing)
  let := simplyConnected_stage 7 (by decide)
  exact e.symm.toHomotopyEquiv.simplyConnectedSpace

end Smoothability.EightPlumbing
