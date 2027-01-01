import Continuation.KirbySiebenmannE8PlumbingHomology.Retraction
import Mathlib.Analysis.Normed.Module.Connected

/-! Each true adjacent overlap retracts onto one full bidisk collar and is contractible. -/
noncomputable section
open Set Topology Metric unitInterval
open scoped ContinuousMap
namespace Smoothability.EightPlumbing
open Kummer TauCeti

abbrev Overlap (i j : Fin 8) := ↥(enlargedBlock i ⊓ enlargedBlock j)

private def toLeft (i j : Fin 8) : C(Overlap i j, enlargedBlock i) :=
  ⟨fun x => ⟨x.val, x.property.1⟩, continuous_subtype_val.subtype_mk _⟩

private theorem flow_mem_other {i j : Fin 8} (hij : i ≠ j) (t : I)
    (x : enlargedBlock i) (hx : x.val ∈ enlargedBlock j) :
    (centralFlow i (t, x)).val ∈ enlargedBlock j := by
  rcases enlarged_pieces_cover i x with ⟨v, rfl⟩ | ⟨k, h, z, rfl⟩
  · rwa [centralFlow_central]
  · rw [centralFlow_peripheral]
    rcases (block_mem_enlarged j k _).mp hx with rfl | ⟨_, hbase⟩
    · exact (block_mem_enlarged _ _ _).mpr (Or.inl rfl)
    · exact (hij (collarBase_index (collarWindow_base_mem i z) hbase)).elim

private def overlapFlow {i j : Fin 8} (hij : i ≠ j) :
    C(I × Overlap i j, Overlap i j) where
  toFun p := ⟨(centralFlow i (p.1, toLeft i j p.2)).val,
    (centralFlow i (p.1, toLeft i j p.2)).property,
    flow_mem_other hij p.1 (toLeft i j p.2) p.2.property.2⟩
  continuous_toFun := (continuous_subtype_val.comp ((centralFlow i).continuous.comp
    (continuous_fst.prodMk ((toLeft i j).continuous.comp continuous_snd)))).subtype_mk _

private def overlapBidisk {i j : Fin 8} (ha : e8Plumbing.toSimpleGraph.Adj i j) :
    C(CollarDisk × UnitDisk, Overlap i j) where
  toFun z := ⟨block i (collarWindow j z), (central i (collarWindow j z)).property,
    (block_mem_enlarged j i _).mpr (Or.inr ⟨ha.symm, collarWindow_base_mem j z⟩)⟩
  continuous_toFun := ((block i).continuous.comp (collarWindow j).continuous).subtype_mk _

private theorem retraction_mem_collar {i j : Fin 8} (ha : e8Plumbing.toSimpleGraph.Adj i j)
    (x : Overlap i j) : centralRetraction i (toLeft i j x) ∈ range (collarWindow j) := by
  have hm := flow_mem_other ha.ne (1 : I) (toLeft i j x) x.property.2
  rw [centralFlow_end] at hm
  have h := ((block_mem_enlarged j i _).mp hm).resolve_left ha.ne
  rw [collarWindow_range]
  exact h.2

private def overlapRetraction {i j : Fin 8} (ha : e8Plumbing.toSimpleGraph.Adj i j) :
    C(Overlap i j, CollarDisk × UnitDisk) :=
  (ContinuousMap.ofClass (isOpenEmbedding_collarWindow j).isEmbedding.toHomeomorph.symm).comp
    ⟨fun x => ⟨centralRetraction i (toLeft i j x), retraction_mem_collar ha x⟩,
      ((centralRetraction i).continuous.comp (toLeft i j).continuous).subtype_mk _⟩

private theorem overlap_end {i j : Fin 8} (ha : e8Plumbing.toSimpleGraph.Adj i j)
    (x : Overlap i j) : overlapFlow ha.ne (1, x) = overlapBidisk ha (overlapRetraction ha x) := by
  apply Subtype.ext
  have he : collarWindow j (overlapRetraction ha x) = centralRetraction i (toLeft i j x) :=
    congrArg Subtype.val ((isOpenEmbedding_collarWindow j).isEmbedding.toHomeomorph.apply_symm_apply
      ⟨_, retraction_mem_collar ha x⟩)
  exact (congrArg (fun y : enlargedBlock i => y.val) (centralFlow_end i _)).trans
    (congrArg (block i) he.symm)

def overlapHomotopyEquiv {i j : Fin 8} (ha : e8Plumbing.toSimpleGraph.Adj i j) :
    (CollarDisk × UnitDisk) ≃ₕ Overlap i j where
  toFun := overlapBidisk ha
  invFun := overlapRetraction ha
  left_inv := by
    have he : (overlapRetraction ha).comp (overlapBidisk ha) =
        ContinuousMap.id (CollarDisk × UnitDisk) := by
      apply ContinuousMap.ext
      intro x
      have h := overlap_end ha (overlapBidisk ha x)
      have hfix := congrArg (fun z : enlargedBlock i => z.val)
        (centralFlow_central i (1 : I) (collarWindow j x))
      apply (isOpenEmbedding_collarWindow j).injective
      apply block_injective i
      exact (congrArg Subtype.val h).symm.trans hfix
    rw [he]
  right_inv := by
    refine ⟨ContinuousMap.Homotopy.symm ?_⟩
    exact { toFun := overlapFlow ha.ne
            continuous_toFun := (overlapFlow ha.ne).continuous
            map_zero_left := fun x => Subtype.ext
              (congrArg (fun y : enlargedBlock i => y.val) (centralFlow_start i _))
            map_one_left := overlap_end ha }

theorem contractibleSpace_overlap {i j : Fin 8} (ha : e8Plumbing.toSimpleGraph.Adj i j) :
    ContractibleSpace (Overlap i j) := by
  let : ContractibleSpace CollarDisk :=
    (convex_ball (0 : ℂ) (3 / 2)).contractibleSpace (by simp)
  let : ContractibleSpace UnitDisk :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace (nonempty_closedBall.mpr zero_le_one)
  exact (overlapHomotopyEquiv ha).symm.contractibleSpace

end Smoothability.EightPlumbing
