import Continuation.KirbySiebenmannE8PlumbingHomology.Radial

/-! Each enlarged geometric block retracts onto its actual central compact disk bundle. -/
noncomputable section
open Set Metric Topology unitInterval
open scoped ContinuousMap
namespace Smoothability.EightPlumbing
open TauCeti

private def collarPath {i j : Fin 8} (ha : e8Plumbing.toSimpleGraph.Adj i j) :
    C(CollarDisk × UnitDisk, C(I, enlargedBlock i)) :=
  (⟨fun z : (CollarDisk × UnitDisk) × I =>
    peripheral ha (shrinkCollar (z.2, z.1.1), z.1.2),
    (peripheral ha).continuous.comp
      ((shrinkCollar.continuous.comp (continuous_snd.prodMk continuous_fst.fst)).prodMk
        continuous_fst.snd)⟩ : C((CollarDisk × UnitDisk) × I, enlargedBlock i)).curry

private def piecePath (i : Fin 8) : C(PieceDomain i, C(I, enlargedBlock i)) :=
  ⟨Sum.elim (fun x => ContinuousMap.const I (central i x)) (fun z => collarPath z.1.property z.2),
    continuous_sum_dom.mpr ⟨ContinuousMap.continuous_const'.comp (central i).continuous,
      continuous_prod_of_discrete_left.mpr (fun j => (collarPath j.property).continuous)⟩⟩

private theorem central_agrees {i j : Fin 8} (ha : e8Plumbing.toSimpleGraph.Adj i j)
    (x : DiskBundle) (z : CollarDisk × UnitDisk) (h : central i x = peripheral ha z)
    (t : I) : peripheral ha (shrinkCollar (t, z.1), z.2) = central i x := by
  obtain ⟨_, w, _, hw⟩ := (block_eq_iff ha.ne x (collarWindow i z)).mp
    (congrArg (fun p : enlargedBlock i => p.val) h)
  have he : z = (unitToCollar w.2, w.1) :=
    (isOpenEmbedding_collarWindow i).injective (hw.trans (collarWindow_unit i w.2 w.1).symm)
  subst z
  rw [shrinkCollar_unit]
  exact h.symm

private theorem compatible (i : Fin 8) : Function.FactorsThrough (piecePath i) (pieceMap i) := by
  intro a b h
  rcases a with x | ⟨⟨j, ha⟩, z⟩ <;> rcases b with y | ⟨⟨k, hb⟩, w⟩
  · exact congrArg (ContinuousMap.const I) h
  · exact ContinuousMap.ext (fun t => (central_agrees hb x w h t).symm)
  · exact ContinuousMap.ext (fun t => central_agrees ha y z h.symm t)
  · obtain rfl := peripheral_index ha hb z w h
    have he : z = w := (isClosedEmbedding_peripheral ha).injective h
    subst w
    rfl

private def descentPath (i : Fin 8) : C(enlargedBlock i, C(I, enlargedBlock i)) :=
  (isQuotientMap_pieceMap i).lift (piecePath i) (compatible i)

private theorem descentPath_piece (i : Fin 8) (u : PieceDomain i) :
    descentPath i (pieceMap i u) = piecePath i u :=
  ContinuousMap.congr_fun ((isQuotientMap_pieceMap i).lift_comp (piecePath i) (compatible i)) u

private theorem endpoint_mem (i : Fin 8) (x : enlargedBlock i) :
    descentPath i x 1 ∈ range (central i) := by
  obtain ⟨u, rfl⟩ := (isQuotientMap_pieceMap i).surjective x
  rw [descentPath_piece]
  rcases u with y | ⟨⟨j, ha⟩, z⟩
  · exact ⟨y, rfl⟩
  · let u : UnitDisk := ⟨(shrinkCollar (1, z.1)).val,
      mem_closedBall_zero_iff.mpr (shrinkCollar_end _)⟩
    refine ⟨window j (z.2, u), Subtype.ext ((block_eq_iff ha.ne _ _).mpr ?_)⟩
    exact ⟨ha, (z.2, u), rfl, collarWindow_unit i u z.2⟩

def centralRetraction (i : Fin 8) : C(enlargedBlock i, DiskBundle) :=
  (ContinuousMap.ofClass (isClosedEmbedding_central i).isEmbedding.toHomeomorph.symm).comp
    ⟨fun x => ⟨descentPath i x 1, endpoint_mem i x⟩,
      ((continuous_eval_const 1).comp (descentPath i).continuous).subtype_mk _⟩

private theorem central_retraction_apply (i : Fin 8) (x : enlargedBlock i) :
    central i (centralRetraction i x) = descentPath i x 1 :=
  congrArg Subtype.val ((isClosedEmbedding_central i).isEmbedding.toHomeomorph.apply_symm_apply
    ⟨_, endpoint_mem i x⟩)

/-- The actual flow shrinking the attached collars. -/
def centralFlow (i : Fin 8) : C(I × enlargedBlock i, enlargedBlock i) :=
  (descentPath i).uncurry.comp ⟨Prod.swap, continuous_swap⟩

theorem centralFlow_central (i : Fin 8) (t : I) (x : DiskBundle) :
    centralFlow i (t, central i x) = central i x :=
  ContinuousMap.congr_fun (descentPath_piece i (Sum.inl x)) t

theorem centralFlow_peripheral {i j : Fin 8} (ha : e8Plumbing.toSimpleGraph.Adj i j)
    (t : I) (z : CollarDisk × UnitDisk) :
    centralFlow i (t, peripheral ha z) = peripheral ha (shrinkCollar (t, z.1), z.2) :=
  ContinuousMap.congr_fun (descentPath_piece i (Sum.inr (⟨j, ha⟩, z))) t

theorem centralFlow_start (i : Fin 8) (x : enlargedBlock i) : centralFlow i (0, x) = x := by
  rcases enlarged_pieces_cover i x with ⟨y, rfl⟩ | ⟨j, ha, z, rfl⟩
  · exact centralFlow_central _ _ _
  · rw [centralFlow_peripheral, shrinkCollar_zero]

theorem centralFlow_end (i : Fin 8) (x : enlargedBlock i) :
    centralFlow i (1, x) = central i (centralRetraction i x) :=
  (central_retraction_apply i x).symm

def centralHomotopyEquiv (i : Fin 8) : DiskBundle ≃ₕ enlargedBlock i where
  toFun := central i
  invFun := centralRetraction i
  left_inv := by
    have h : (centralRetraction i).comp (central i) = ContinuousMap.id DiskBundle := by
      apply ContinuousMap.ext
      intro x
      apply (isClosedEmbedding_central i).injective
      exact (central_retraction_apply i _).trans
        (ContinuousMap.congr_fun (descentPath_piece i (Sum.inl x)) 1)
    rw [h]
  right_inv := by
    refine ⟨ContinuousMap.Homotopy.symm ?_⟩
    refine { toFun := fun p => descentPath i p.2 p.1
             continuous_toFun := (descentPath i).uncurry.continuous.comp continuous_swap
             map_zero_left := ?_
             map_one_left := fun x => (central_retraction_apply i x).symm }
    intro x
    obtain ⟨u, rfl⟩ := (isQuotientMap_pieceMap i).surjective x
    rw [descentPath_piece]
    rcases u with y | ⟨⟨j, ha⟩, z⟩
    · rfl
    · change peripheral ha (shrinkCollar (0, z.1), z.2) = peripheral ha z
      rw [shrinkCollar_zero]

theorem homologyMap_central_bijective (i : Fin 8) (n : ℕ) :
    Function.Bijective (DifferentialGeometry.Topology.integralSingularHomologyMap n (central i)) :=
  (DifferentialGeometry.Topology.integralSingularHomologyHomotopyEquiv n
    (centralHomotopyEquiv i)).bijective

end Smoothability.EightPlumbing
