import Continuation.KirbySiebenmannE8PlumbingHomology.Descent

/-! Radial contraction of each added base collar relative to its entire closed plumbing window. -/
noncomputable section
open Set Metric Topology unitInterval
namespace Smoothability.EightPlumbing
open TauCeti

def unitToCollar (z : UnitDisk) : CollarDisk :=
  ⟨z.val, mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp z.property).trans_lt (by norm_num))⟩

theorem collarWindow_unit (i : Fin 8) (u v : UnitDisk) :
    collarWindow i (unitToCollar u, v) = window i (u, v) := rfl

/-- The radial deformation equals the identity on the whole closed unit disk and ends
in that disk. It remains inside the original larger open disk at all times. -/
def shrinkCollar : C(I × CollarDisk, CollarDisk) where
  toFun p := by
    let r := max (1 : ℝ) ‖(p.2 : ℂ)‖
    have hr : 1 ≤ r := le_max_left _ _
    have hpos : 0 < r := zero_lt_one.trans_le hr
    let a := 1 - p.1.val + p.1.val / r
    have ha : 0 ≤ a :=
      add_nonneg (sub_nonneg.mpr p.1.property.2) (div_nonneg p.1.property.1 hpos.le)
    have ha' : a ≤ 1 := by
      have h := div_le_self p.1.property.1 hr
      dsimp [a]
      linarith
    refine ⟨a • (p.2 : ℂ), mem_ball_zero_iff.mpr ?_⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha').trans_lt (mem_ball_zero_iff.mp p.2.property)
  continuous_toFun := by
    apply Continuous.subtype_mk
    change Continuous (fun p : I × CollarDisk =>
      (1 - p.1.val + p.1.val / max 1 ‖(p.2 : ℂ)‖) • (p.2 : ℂ))
    have ht : Continuous (fun p : I × CollarDisk => p.1.val) :=
      continuous_subtype_val.comp continuous_fst
    have hu : Continuous (fun p : I × CollarDisk => p.2.val) :=
      continuous_subtype_val.comp continuous_snd
    exact ((continuous_const.sub ht).add (ht.div (continuous_const.max hu.norm)
      (fun p => (zero_lt_one.trans_le (le_max_left 1 ‖(p.2 : ℂ)‖)).ne'))).smul hu

theorem shrinkCollar_zero (z : CollarDisk) : shrinkCollar (0, z) = z := by
  apply Subtype.ext
  change (1 - (0 : I).val + (0 : I).val / max 1 ‖(z : ℂ)‖) • (z : ℂ) = _
  simp

theorem shrinkCollar_unit (t : I) (z : UnitDisk) :
    shrinkCollar (t, unitToCollar z) = unitToCollar z := by
  apply Subtype.ext
  change (1 - t.val + t.val / max 1 ‖(z : ℂ)‖) • (z : ℂ) = (z : ℂ)
  rw [max_eq_left (mem_closedBall_zero_iff.mp z.property), div_one, sub_add_cancel, one_smul]

theorem shrinkCollar_end (z : CollarDisk) : ‖(shrinkCollar (1, z) : ℂ)‖ ≤ 1 := by
  have hr : (0 : ℝ) < max 1 ‖(z : ℂ)‖ := zero_lt_one.trans_le (le_max_left _ _)
  change ‖((1 : ℝ) - 1 + 1 / max 1 ‖(z : ℂ)‖) • (z : ℂ)‖ ≤ 1
  simp only [sub_self, zero_add, norm_smul, Real.norm_eq_abs, one_div]
  rw [abs_of_pos (inv_pos.mpr hr), inv_mul_le_iff₀ hr, mul_one]
  exact le_max_right _ _

end Smoothability.EightPlumbing
