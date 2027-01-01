import Continuation.KirbySiebenmannE8PlumbingHomology.Cover

/-! Coordinates on the entire compact geometric fiber over an enlarged vertex port. -/
noncomputable section
open Set Metric Topology
namespace Smoothability.EightPlumbing
open Kummer

private theorem base_bound (i : Fin 8) (z : ℂ) (hz : ‖z‖ ≤ 3 / 2) : ‖baseCoord i z‖ < 1 := by
  have hi : (i.val : ℝ) ≤ 7 := by exact_mod_cast (show i.val ≤ 7 by omega)
  have hh := norm_add_le (4 * (i.val : ℂ)) z
  simp only [norm_mul, Complex.norm_ofNat, Complex.norm_natCast] at hh
  rw [baseCoord, norm_div, Complex.norm_ofNat]
  linarith

private abbrev WideDisk := ↥(closedBall (0 : ℂ) (3 / 2))

private def wideWindow (i : Fin 8) : C(WideDisk × UnitDisk, DiskBundle) where
  toFun z := ⟨OpenGluing.left resolutionTransition (z.2, baseCoord i z.1),
    Or.inl ⟨_, ⟨z.2.property, mem_closedBall_zero_iff.mpr
      (base_bound i z.1 (mem_closedBall_zero_iff.mp z.1.property)).le⟩, rfl⟩⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply (OpenGluing.left resolutionTransition).continuous.comp
    change Continuous (fun z : WideDisk × UnitDisk => ((z.2 : ℂ), (4 * (i.val : ℂ) + z.1) / 32))
    fun_prop

private theorem wide_injective (i : Fin 8) : Function.Injective (wideWindow i) := by
  intro x y h
  have he := (OpenGluing.isOpenEmbedding_left resolutionTransition).injective
    (congrArg (fun z : DiskBundle => z.val) h)
  obtain ⟨hv, hu⟩ := Prod.mk.inj he
  have hb := (div_left_inj' (by norm_num : (32 : ℂ) ≠ 0)).mp hu
  exact Prod.ext (Subtype.ext (add_left_cancel hb)) (Subtype.ext hv)

private def intoWide : CollarDisk → WideDisk := inclusion ball_subset_closedBall

/-- Full closed fiber over the open base disk extending a plumbing window. -/
def collarWindow (i : Fin 8) : C(CollarDisk × UnitDisk, DiskBundle) :=
  (wideWindow i).comp ⟨Prod.map intoWide id,
    (continuous_inclusion (ball_subset_closedBall (x := (0 : ℂ)) (ε := 3 / 2))).prodMap
      continuous_id⟩

theorem collarWindow_range (i : Fin 8) :
    range (collarWindow i) = (fun x : DiskBundle => resolutionBase x.val) ⁻¹' collarBase i := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z.1, (resolutionBase_left (z.2.val, baseCoord i z.1.val)).symm⟩
  · rintro ⟨u, hu⟩
    change projectiveLineLeft (baseCoord i u.val) = resolutionBase x.val at hu
    rcases x.property with ⟨⟨s, t⟩, ⟨hs, _⟩, he⟩ | ⟨⟨s, t⟩, ⟨_, ht⟩, he⟩
    · rw [← he, resolutionBase_left] at hu
      have hbase := projectiveLineLeft_injective hu
      exact ⟨(u, ⟨s, hs⟩), Subtype.ext ((congrArg
        (fun b => OpenGluing.left resolutionTransition (s, b)) hbase).trans he)⟩
    · rw [← he, resolutionBase_right] at hu
      obtain ⟨h0, ht'⟩ := (projectiveLineLeft_eq_right_iff _ _).mp hu
      change t = (baseCoord i u)⁻¹ at ht'
      have hi : 1 < ‖t‖ := by
        rw [ht', norm_inv]
        exact (one_lt_inv₀ (norm_pos_iff.mpr h0)).mpr
          (base_bound i u (mem_ball_zero_iff.mp u.property).le)
      exact (hi.not_ge (mem_closedBall_zero_iff.mp ht)).elim

theorem isOpenEmbedding_collarWindow (i : Fin 8) : IsOpenEmbedding (collarWindow i) := by
  have h₁ : IsEmbedding intoWide := IsEmbedding.subtypeVal.codRestrict _ _
  refine ⟨((wideWindow i).continuous.isClosedEmbedding (wide_injective i)).isEmbedding.comp
    (h₁.prodMap (IsEmbedding.id (X := UnitDisk))), ?_⟩
  rw [collarWindow_range]
  exact (isOpen_collarBase i).preimage (resolutionBase.continuous.comp continuous_subtype_val)

end Smoothability.EightPlumbing
