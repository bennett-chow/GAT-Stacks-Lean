import Continuation.KirbySiebenmannE8Plumbing.Crossing
import Smoothability.Kummer.ProjectiveLinePuncture

/-! The original compact block on a base port contains its entire disk fiber. -/
noncomputable section
open Set Topology Metric
namespace Smoothability.EightPlumbing
open Kummer

theorem norm_baseCoord_lt_one (i : Fin 8) (u : UnitDisk) : ‖baseCoord i u‖ < 1 := by
  have hi : (i.val : ℝ) ≤ 7 := by exact_mod_cast (show i.val ≤ 7 by omega)
  have hu := mem_closedBall_zero_iff.mp u.property
  have hh := norm_add_le (4 * (i.val : ℂ)) (u : ℂ)
  simp only [norm_mul, Complex.norm_ofNat, Complex.norm_natCast] at hh
  rw [baseCoord, norm_div, Complex.norm_ofNat]
  linarith

/-- The port's open base disk, in the original projective line. -/
def portBase (i : Fin 8) : Set ProjectiveLine :=
  range (fun u : OpenDisk => projectiveLineLeft (baseCoord i u))

theorem isOpen_portBase (i : Fin 8) : IsOpen (portBase i) := by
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
    (isOpen_ball (x := (0 : ℂ)) (ε := 1)).isOpenEmbedding_subtypeVal)).isOpen_range

/-- Every point in the compact block over this base coordinate lies in the displayed
window. The parameter v ranges through the whole complex closed disk. -/
theorem exists_window_of_base {x : DiskBundle} {i : Fin 8} {u : UnitDisk}
    (h : resolutionBase x.val = projectiveLineLeft (baseCoord i u)) :
    ∃ v : UnitDisk, x = window i (u, v) := by
  rcases x.property with ⟨⟨s, t⟩, ⟨hs, _⟩, he⟩ | ⟨⟨s, t⟩, ⟨_, ht⟩, he⟩
  · rw [← he, resolutionBase_left] at h
    have hbase := projectiveLineLeft_injective h
    exact ⟨⟨s, hs⟩, Subtype.ext (he.symm.trans (congrArg
      (fun b => OpenGluing.left resolutionTransition (s, b)) hbase))⟩
  · rw [← he, resolutionBase_right] at h
    obtain ⟨h0, ht'⟩ := (projectiveLineLeft_eq_right_iff _ _).mp h.symm
    change t = (baseCoord i u)⁻¹ at ht'
    have hi : 1 < ‖t‖ := by
      rw [ht', norm_inv]
      exact (one_lt_inv₀ (norm_pos_iff.mpr h0)).mpr (norm_baseCoord_lt_one i u)
    exact (hi.not_ge (mem_closedBall_zero_iff.mp ht)).elim

private theorem norm_left (s t : ℂ) (ht : ‖t‖ ≤ 1) :
    ‖(resolutionMapLeft (s, t)).val‖ = ‖s‖ := by
  change max ‖s‖ (max ‖s * t‖ ‖s * t ^ 2‖) = ‖s‖
  rw [norm_mul, norm_mul, norm_pow]
  apply max_eq_left
  exact max_le (mul_le_of_le_one_right (norm_nonneg _) ht)
    (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht))

/-- The ambient blowdown norm along a normalized first-chart window is exactly the fiber norm. -/
theorem norm_resolutionMap_window (i : Fin 8) (z : UnitDisk × UnitDisk) :
    ‖(resolutionMap (window i z).val).val‖ = ‖(z.2 : ℂ)‖ := by
  change ‖(resolutionMap (OpenGluing.left resolutionTransition (_, _))).val‖ = _
  rw [resolutionMap_left]
  exact norm_left _ _ (norm_baseCoord_lt_one i z.1).le

end Smoothability.EightPlumbing
