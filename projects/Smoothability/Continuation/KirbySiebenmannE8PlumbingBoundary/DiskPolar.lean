import Continuation.KirbySiebenmannE8PlumbingBoundary.BlockCoordinates
import Continuation.KirbySiebenmannE8PlumbingBoundary.Polar
import Continuation.KirbySiebenmannE8PlumbingBoundary.Relative

/-! Half-space coordinates on the genuine closed fiber disk at unit fiber radius. -/
noncomputable section
open Set Topology Metric TopologicalSpace
namespace Smoothability.EightPlumbing

private def baseAngleHeight : RadialFour ≃ₜ RadialFour where
  toFun z := (z.2, (z.1.2, z.1.1 - 1))
  invFun z := ((z.2.2 + 1, z.2.1), z.1)
  left_inv := by rintro ⟨⟨r, a⟩, u, v⟩; simp
  right_inv := by rintro ⟨⟨u, v⟩, a, r⟩; simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem exists_signed_polar (z : ℂ) (hz : z ≠ 0) :
    ∃ e : OpenPartialHomeomorph ℂ (ℝ × ℝ), z ∈ e.source ∧ ∀ w, (e w).1 = ‖w‖ := by
  rcases Complex.mem_slitPlane_or_neg_mem_slitPlane hz with h | h
  · exact ⟨Complex.polarCoord, h, fun w => congrArg Prod.fst (Complex.polarCoord_apply w)⟩
  · exact ⟨(Homeomorph.neg ℂ).transOpenPartialHomeomorph Complex.polarCoord, h,
      fun w => (congrArg Prod.fst (Complex.polarCoord_apply (-w))).trans (norm_neg _)⟩

/-- Two base coordinates, one fiber-angle coordinate, and the original fiber radius
minus one give a true half-space chart on the normalized single-block disk. -/
theorem exists_planeDisk_halfChart (p : planeDisk) (hp : ‖p.val.1‖ = 1) :
    ∃ (U : Opens planeDisk) (V : Opens radialHalfSet), p ∈ U ∧
      ∃ e : U ≃ₜ V, ∀ w : U, (e w).val.val.2.2 = ‖w.val.val.1‖ - 1 := by
  have hz : p.val.1 ≠ 0 := fun he => by simp [he] at hp
  obtain ⟨f, hmem, hf⟩ := exists_signed_polar p.val.1 hz
  let b := Complex.equivRealProdCLM.toHomeomorph.toOpenPartialHomeomorph
  let c := (f.prod b).transHomeomorph baseAngleHeight
  have hc (w : ℂ × ℂ) : (c w).2.2 = ‖w.1‖ - 1 := congrArg (· - 1) (hf w.1)
  have ha : c.IsImage planeDisk radialHalfSet := by
    intro z _
    change (c z).2.2 ≤ 0 ↔ ‖z.1‖ ≤ 1
    rw [hc, sub_nonpos]
  refine ⟨relativeOpen planeDisk c.source c.open_source,
    relativeOpen radialHalfSet c.target c.open_target, ⟨hmem, trivial⟩, relativeChart c ha, ?_⟩
  exact fun w => hc w.val.val

end Smoothability.EightPlumbing
