import Continuation.KirbySiebenmannE8PlumbingBoundary.Cross
import Continuation.KirbySiebenmannE8PlumbingBoundary.Corner
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-! Norm-preserving polar charts and an ambient straightening of the two radial coordinates. -/
noncomputable section
open Set Topology Metric TopologicalSpace
namespace Smoothability.EightPlumbing

private def collarOpen : Opens ℂ := ⟨ball 0 (3 / 2), isOpen_ball⟩
private theorem collar_nonempty : Nonempty collarOpen :=
  ⟨⟨0, mem_ball_zero_iff.mpr (by norm_num)⟩⟩

/-- Every nonzero point of the enlarged base disk has a polar chart whose first
coordinate is exactly the native norm. The alternate slit is needed on the negative real ray. -/
theorem exists_collar_polar (z : CollarDisk) (hz : (z : ℂ) ≠ 0) :
    ∃ e : OpenPartialHomeomorph CollarDisk (ℝ × ℝ), z ∈ e.source ∧
      ∀ w, (e w).1 = ‖(w : ℂ)‖ := by
  rcases Complex.mem_slitPlane_or_neg_mem_slitPlane hz with h | h
  · let e := Complex.polarCoord.subtypeRestr (s := collarOpen) collar_nonempty
    refine ⟨e, ?_, fun w => congrArg Prod.fst (Complex.polarCoord_apply w.val)⟩
    rw [show e.source = Subtype.val ⁻¹' Complex.polarCoord.source from
      Complex.polarCoord.subtypeRestr_source collar_nonempty]
    exact h
  · let a := (Homeomorph.neg ℂ).transOpenPartialHomeomorph Complex.polarCoord
    let e := a.subtypeRestr (s := collarOpen) collar_nonempty
    refine ⟨e, ?_, ?_⟩
    · rw [show e.source = Subtype.val ⁻¹' a.source from a.subtypeRestr_source _]
      exact h
    · intro w
      exact (congrArg Prod.fst (Complex.polarCoord_apply (-w.val))).trans (norm_neg _)

abbrev RadialFour := (ℝ × ℝ) × (ℝ × ℝ)

/-- Combine the two angles, then translate radii by one. -/
private def arrangePolar : RadialFour ≃ₜ RadialFour where
  toFun z := ((z.1.2, z.2.2), (z.1.1 - 1, z.2.1 - 1))
  invFun z := ((z.2.1 + 1, z.1.1), (z.2.2 + 1, z.1.2))
  left_inv := by rintro ⟨⟨a, b⟩, c, d⟩; simp
  right_inv := by rintro ⟨⟨a, b⟩, c, d⟩; simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def straightenedPolar (e f : OpenPartialHomeomorph CollarDisk (ℝ × ℝ)) :
    OpenPartialHomeomorph (CollarDisk × CollarDisk) RadialFour :=
  (e.prod f).transHomeomorph (arrangePolar.trans ((Homeomorph.refl _).prodCongr radialCorner))

theorem straightenedPolar_source (e f : OpenPartialHomeomorph CollarDisk (ℝ × ℝ)) :
    (straightenedPolar e f).source = e.source ×ˢ f.source := rfl

theorem straightenedPolar_height (e f : OpenPartialHomeomorph CollarDisk (ℝ × ℝ))
    (he : ∀ w, (e w).1 = ‖(w : ℂ)‖) (hf : ∀ w, (f w).1 = ‖(w : ℂ)‖)
    (z : CollarDisk × CollarDisk) : (straightenedPolar e f z).2.2 =
      (radialCorner (‖(z.1 : ℂ)‖ - 1, ‖(z.2 : ℂ)‖ - 1)).2 := by
  change (radialCorner ((e z.1).1 - 1, (f z.2).1 - 1)).2 = _
  rw [he, hf]

/-- A closed linear half-space in real dimension four, with the last coordinate
nonpositive. The coordinates are the two angles, radial difference and signed height. -/
def radialHalfSet : Set RadialFour := {p | p.2.2 ≤ 0}

theorem straightenedPolar_isImage (e f : OpenPartialHomeomorph CollarDisk (ℝ × ℝ))
    (he : ∀ w, (e w).1 = ‖(w : ℂ)‖) (hf : ∀ w, (f w).1 = ‖(w : ℂ)‖) :
    (straightenedPolar e f).IsImage edgeCrossSet radialHalfSet := by
  intro z _
  change (straightenedPolar e f z).2.2 ≤ 0 ↔ _
  rw [straightenedPolar_height e f he hf, radialCorner_halfPlane]
  exact or_congr sub_nonpos sub_nonpos

end Smoothability.EightPlumbing
