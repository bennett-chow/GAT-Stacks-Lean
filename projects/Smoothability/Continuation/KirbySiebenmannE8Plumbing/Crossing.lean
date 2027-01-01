import Continuation.KirbySiebenmannE8Plumbing.Separation

/-! Actual open product coordinates at each edge crossing, with the original cores as axes. -/
noncomputable section
open Set Topology Metric
namespace Smoothability.EightPlumbing
open Kummer TauCeti

abbrev OpenDisk := ↥(ball (0 : ℂ) 1)

private def closedCoord (z : OpenDisk × OpenDisk) : UnitDisk × UnitDisk :=
  (⟨z.1.val, ball_subset_closedBall z.1.property⟩, ⟨z.2.val, ball_subset_closedBall z.2.property⟩)

/-- The genuine vertex coordinate map on the interior of a plumbing bidisk. -/
def openWindow (i : Fin 8) : C(OpenDisk × OpenDisk, DiskBundle) :=
  (window i).comp ⟨closedCoord, by
    exact ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
      ((continuous_subtype_val.comp continuous_snd).subtype_mk _)⟩

theorem isOpenEmbedding_openWindow (i : Fin 8) : IsOpenEmbedding (openWindow i) := by
  let e : (ℂ × ℂ) ≃ₜ (ℂ × ℂ) := {
    toFun := fun z => (z.2, baseCoord i z.1)
    invFun := fun z => (32 * z.2 - 4 * (i.val : ℂ), z.1)
    left_inv := by rintro ⟨x, y⟩; exact Prod.ext (by dsimp [baseCoord]; ring) rfl
    right_inv := by rintro ⟨x, y⟩; exact Prod.ext rfl (by dsimp [baseCoord]; ring)
    continuous_toFun := by dsimp [baseCoord]; fun_prop
    continuous_invFun := by fun_prop }
  have hd := (isOpen_ball (x := (0 : ℂ)) (ε := 1)).isOpenEmbedding_subtypeVal
  have he : IsOpenEmbedding (fun z : OpenDisk × OpenDisk => (openWindow i z).val) :=
    (OpenGluing.isOpenEmbedding_left resolutionTransition).comp (e.isOpenEmbedding.comp
      (hd.prodMap hd))
  refine ⟨IsEmbedding.of_comp (openWindow i).continuous continuous_subtype_val he.isEmbedding, ?_⟩
  have hr : range (openWindow i) = (Subtype.val : DiskBundle → Resolution) ⁻¹'
      range (fun z => (openWindow i z).val) := by
    ext y
    exact ⟨fun ⟨z, hz⟩ => ⟨z, congrArg Subtype.val hz⟩,
      fun ⟨z, hz⟩ => ⟨z, Subtype.ext hz⟩⟩
  rw [hr]
  exact he.isOpen_range.preimage continuous_subtype_val

/-- The source end of an oriented edge gives the open product chart at its crossing. -/
def crossing (i j : Fin 8) : C(OpenDisk × OpenDisk, Plumbing) := (block i).comp (openWindow j)

theorem crossing_swap {i j : Fin 8} (ha : e8Plumbing.toSimpleGraph.Adj i j)
    (z : OpenDisk × OpenDisk) : crossing i j z = crossing j i z.swap :=
  (block_eq_iff ha.ne _ _).mpr ⟨ha, closedCoord z, rfl, rfl⟩

private theorem block_mem_crossing {i j : Fin 8} (ha : e8Plumbing.toSimpleGraph.Adj i j)
    (k : Fin 8) (x : DiskBundle) :
    block k x ∈ range (crossing i j) ↔ (k = i ∧ x ∈ range (openWindow j)) ∨
      (k = j ∧ x ∈ range (openWindow i)) := by
  constructor
  · rintro ⟨z, hz⟩
    by_cases hk : i = k
    · subst k
      exact Or.inl ⟨rfl, z, block_injective i hz⟩
    · obtain ⟨_, t, ht, hx⟩ := (block_eq_iff hk _ _).mp hz
      obtain ⟨hjk, hzt⟩ := window_eq_iff.mp ht
      exact Or.inr ⟨hjk.symm, z.swap, (congrArg (fun w => window i w.swap) hzt).trans hx.symm⟩
  · rintro (⟨rfl, z, rfl⟩ | ⟨rfl, z, rfl⟩)
    · exact ⟨z, rfl⟩
    · exact ⟨z.swap, crossing_swap ha z.swap⟩

theorem isOpenEmbedding_crossing {i j : Fin 8} (ha : e8Plumbing.toSimpleGraph.Adj i j) :
    IsOpenEmbedding (crossing i j) := by
  refine ⟨(isClosedEmbedding_block i).isEmbedding.comp
    (isOpenEmbedding_openWindow j).isEmbedding, ?_⟩
  let q := Quotient.mk plumbingSetoid
  have hq : IsQuotientMap q := isQuotientMap_quotient_mk'
  apply hq.isCoinducing.isOpen_preimage.mp
  have hr : q ⁻¹' range (crossing i j) =
      ({i} ×ˢ range (openWindow j)) ∪ ({j} ×ˢ range (openWindow i)) := by
    ext ⟨k, x⟩
    exact block_mem_crossing ha k x
  rw [hr]
  exact ((isOpen_discrete _).prod (isOpenEmbedding_openWindow j).isOpen_range).union
    ((isOpen_discrete _).prod (isOpenEmbedding_openWindow i).isOpen_range)

private theorem crossing_on_first_axis (i j : Fin 8) (z : OpenDisk × OpenDisk) :
    crossing i j z ∈ range (core i) ↔ (z.2 : ℂ) = 0 := by
  refine Iff.trans ?_ (window_on_zeroSection_iff j (closedCoord z))
  exact ⟨fun ⟨p, h⟩ => ⟨p, block_injective i h⟩, fun ⟨p, h⟩ => ⟨p, congrArg (block i) h⟩⟩

/-- The two original zero-section spheres in this open quotient chart are precisely the
complex coordinate axes. The same local coordinates serve for both statements. -/
theorem crossing_core_axes {i j : Fin 8} (ha : e8Plumbing.toSimpleGraph.Adj i j)
    (z : OpenDisk × OpenDisk) :
    (crossing i j z ∈ range (core i) ↔ (z.2 : ℂ) = 0) ∧
    (crossing i j z ∈ range (core j) ↔ (z.1 : ℂ) = 0) := by
  refine ⟨crossing_on_first_axis i j z, ?_⟩
  rw [crossing_swap ha]
  exact crossing_on_first_axis j i z.swap

end Smoothability.EightPlumbing
