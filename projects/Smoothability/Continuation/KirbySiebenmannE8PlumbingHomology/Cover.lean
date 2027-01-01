import Continuation.KirbySiebenmannE8Intersection.PortBase

/-! A genuine open cover of the compact plumbing by enlarged vertex blocks. -/
noncomputable section
open Set Metric Topology TopologicalSpace
namespace Smoothability.EightPlumbing
open Kummer TauCeti

abbrev CollarDisk := ↥(ball (0 : ℂ) (3 / 2))

def collarBase (i : Fin 8) : Set ProjectiveLine :=
  range (fun u : CollarDisk => projectiveLineLeft (baseCoord i u))

theorem isOpen_collarBase (i : Fin 8) : IsOpen (collarBase i) := by
  let e : ℂ ≃ₜ ℂ := {
    toFun := baseCoord i
    invFun := fun z => 32 * z - 4 * (i.val : ℂ)
    left_inv := by intro x; dsimp [baseCoord]; ring
    right_inv := by intro x; dsimp [baseCoord]; ring
    continuous_toFun := by
      change Continuous (fun z : ℂ => (4 * (i.val : ℂ) + z) / 32)
      fun_prop
    continuous_invFun := by fun_prop }
  exact (isOpenEmbedding_projectiveLineLeft.comp (e.isOpenEmbedding.comp
    (isOpen_ball (x := (0 : ℂ)) (ε := 3 / 2)).isOpenEmbedding_subtypeVal)).isOpen_range

theorem collarBase_index {i j : Fin 8} {p : ProjectiveLine}
    (hi : p ∈ collarBase i) (hj : p ∈ collarBase j) : i = j := by
  obtain ⟨u, rfl⟩ := hi
  obtain ⟨v, h⟩ := hj
  have h' : 4 * (i.val : ℂ) + u = 4 * (j.val : ℂ) + v :=
    (div_left_inj' (by norm_num : (32 : ℂ) ≠ 0)).mp (projectiveLineLeft_injective h.symm)
  have hre := congrArg Complex.re h'
  simp at hre
  have hu := abs_lt.mp ((Complex.abs_re_le_norm (u : ℂ)).trans_lt (mem_ball_zero_iff.mp u.property))
  have hv := abs_lt.mp ((Complex.abs_re_le_norm (v : ℂ)).trans_lt (mem_ball_zero_iff.mp v.property))
  apply Fin.ext
  apply le_antisymm <;> by_contra! hh
  · have hh' : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast (show j.val + 1 ≤ i.val from hh)
    linarith
  · have hh' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from hh)
    linarith

theorem window_base_mem_collar (j : Fin 8) (z : UnitDisk × UnitDisk) :
    resolutionBase (window j z).val ∈ collarBase j := by
  have h := mem_closedBall_zero_iff.mp z.1.property
  exact ⟨⟨z.1.val, mem_ball_zero_iff.mpr (lt_of_le_of_lt h (by norm_num))⟩,
    (resolutionBase_left (z.2.val, baseCoord j z.1.val)).symm⟩

private def region (i : Fin 8) : Set Blocks :=
  {x | x.1 = i ∨ e8Plumbing.toSimpleGraph.Adj i x.1 ∧ resolutionBase x.2.val ∈ collarBase i}

private theorem region_open (i : Fin 8) : IsOpen (region i) := by
  change IsOpen ((Prod.fst ⁻¹' ({i} : Set (Fin 8))) ∪
    ({k : Fin 8 | e8Plumbing.toSimpleGraph.Adj i k} ×ˢ
      ((fun x : DiskBundle => resolutionBase x.val) ⁻¹' collarBase i)))
  exact ((isOpen_discrete _).preimage continuous_fst).union
    ((isOpen_discrete _).prod ((isOpen_collarBase i).preimage
      (resolutionBase.continuous.comp continuous_subtype_val)))

private theorem region_saturated (i : Fin 8) {x y : Blocks} (hx : x ∈ region i)
    (h : Identifies x y) : y ∈ region i := by
  rcases h with rfl | ⟨ha, z, hxz, hyz⟩
  · exact hx
  · rcases hx with hi | ⟨_, hprev⟩
    · right
      refine ⟨hi ▸ ha, ?_⟩
      rw [hyz, ← hi]
      exact window_base_mem_collar _ _
    · left
      rw [hxz] at hprev
      exact collarBase_index (window_base_mem_collar _ _) hprev

/-- The whole vertex block with a base collar in each neighbor's actual compact chart. -/
def enlargedBlock (i : Fin 8) : Opens Plumbing where
  carrier := Quotient.mk plumbingSetoid '' region i
  is_open' := by
    have hq : IsQuotientMap (Quotient.mk plumbingSetoid) := isQuotientMap_quotient_mk'
    apply hq.isCoinducing.isOpen_preimage.mp
    have he : Quotient.mk plumbingSetoid ⁻¹' (Quotient.mk plumbingSetoid '' region i) =
        region i := by
      ext x
      exact ⟨fun ⟨y, hy, h⟩ => region_saturated i hy (Quotient.exact h),
        fun hx => ⟨x, hx, rfl⟩⟩
    rw [he]
    exact region_open i

theorem block_mem_enlarged (i k : Fin 8) (x : DiskBundle) :
    block k x ∈ enlargedBlock i ↔ k = i ∨
      e8Plumbing.toSimpleGraph.Adj i k ∧ resolutionBase x.val ∈ collarBase i :=
  ⟨fun ⟨_, hy, he⟩ => region_saturated i hy (Quotient.exact he), fun h => ⟨(k, x), h, rfl⟩⟩

theorem enlargedBlock_cover : (⋃ i : Fin 8, (enlargedBlock i : Set Plumbing)) = univ := by
  apply eq_univ_of_forall
  intro p
  obtain ⟨⟨i, x⟩, rfl⟩ := Quotient.mk_surjective p
  exact mem_iUnion.mpr ⟨i, (block_mem_enlarged i i x).mpr (Or.inl rfl)⟩

/-- Nonadjacent distinct enlarged blocks remain disjoint even at the entire topological boundary. -/
theorem disjoint_enlargedBlock_of_nonedge {i j : Fin 8} (hij : i ≠ j)
    (hna : ¬e8Plumbing.toSimpleGraph.Adj i j) :
    Disjoint (enlargedBlock i : Set Plumbing) (enlargedBlock j : Set Plumbing) := by
  apply disjoint_left.mpr
  rintro p hi hj
  obtain ⟨⟨k, x⟩, rfl⟩ := Quotient.mk_surjective p
  rcases (block_mem_enlarged i k x).mp hi with rfl | ⟨ha, hx⟩
  · rcases (block_mem_enlarged j _ x).mp hj with he | ⟨ha, _⟩
    · exact hij he
    · exact hna ha.symm
  · rcases (block_mem_enlarged j k x).mp hj with rfl | ⟨_, hy⟩
    · exact hna ha
    · exact hij (collarBase_index hx hy)

end Smoothability.EightPlumbing
