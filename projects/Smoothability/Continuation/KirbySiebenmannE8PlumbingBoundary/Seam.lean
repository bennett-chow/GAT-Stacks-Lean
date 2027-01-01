import Continuation.KirbySiebenmannE8PlumbingBoundary.Coordinates
import Continuation.KirbySiebenmannE8PlumbingBoundary.Faces
import Continuation.KirbySiebenmannE8PlumbingBoundary.Corner

/-! The exposed faces are exactly the zero boundary coordinate in each original edge overlap. -/
noncomputable section
open Set Metric Topology
namespace Smoothability.EightPlumbing
open Kummer TauCeti

private theorem port_in_collar (k : Fin 8) : portBase k ⊆ collarBase k := by
  rintro _ ⟨u, rfl⟩
  exact ⟨⟨u.val, mem_ball_zero_iff.mpr
    ((mem_ball_zero_iff.mp u.property).trans (by norm_num))⟩, rfl⟩

private theorem base_in_port (k : Fin 8) (z : EdgeSide) :
    resolutionBase (collarWindow k z).val ∈ portBase k ↔ ‖(z.1 : ℂ)‖ < 1 := by
  have he : resolutionBase (collarWindow k z).val = projectiveLineLeft (baseCoord k z.1) :=
    resolutionBase_left (z.2.val, baseCoord k z.1.val)
  rw [he]
  constructor
  · rintro ⟨u, hu⟩
    have ht := (div_left_inj' (by norm_num : (32 : ℂ) ≠ 0)).mp (projectiveLineLeft_injective hu)
    have h : u.val = z.1.val := add_left_cancel ht
    exact h ▸ mem_ball_zero_iff.mp u.property
  · intro h
    exact ⟨⟨z.1.val, mem_ball_zero_iff.mpr h⟩, rfl⟩

private theorem collar_norm (k : Fin 8) (z : EdgeSide) :
    ‖(resolutionMap (collarWindow k z).val).val‖ = ‖(z.2 : ℂ)‖ := by
  change ‖(resolutionMap (OpenGluing.left resolutionTransition
    (z.2.val, baseCoord k z.1.val))).val‖ = _
  rw [norm_blowdown_left]
  have hi : (k.val : ℝ) ≤ 7 := by exact_mod_cast (show k.val ≤ 7 by omega)
  have hb := norm_add_le (4 * (k.val : ℂ)) (z.1 : ℂ)
  simp only [norm_mul, Complex.norm_ofNat, Complex.norm_natCast] at hb
  have hc := mem_ball_zero_iff.mp z.1.property
  have h : ‖baseCoord k z.1‖ ≤ 1 := by
    rw [baseCoord, norm_div, Complex.norm_ofNat]
    linarith
  rw [chartRadius, max_eq_left (pow_le_one₀ (norm_nonneg _) h), mul_one]

private theorem block_collar_face {i j : Fin 8} (a : e8Plumbing.toSimpleGraph.Adj i j)
    (z : EdgeSide) : block i (collarWindow j z) ∈ exposedFaces ↔
      ‖(z.2 : ℂ)‖ = 1 ∧ 1 ≤ ‖(z.1 : ℂ)‖ := by
  rw [block_mem_exposedFaces, collar_norm]
  apply and_congr_right
  intro _
  constructor
  · intro h
    exact le_of_not_gt (fun ht => h j a ((base_in_port j z).mpr ht))
  · intro h k _ hk
    have he := collarBase_index (collarWindow_base_mem j z) (port_in_collar k hk)
    subst k
    exact h.not_gt ((base_in_port j z).mp hk)

/-- Boundary height in the original adjacent coordinate system, straightened at the
reentrant corner. It is nonpositive on the entire region, with zero on the exposed faces. -/
def edgeHeight (x : EdgeCross) : ℝ :=
  (radialCorner (‖(x.val.1 : ℂ)‖ - 1, ‖(x.val.2 : ℂ)‖ - 1)).2

theorem edgeHeight_nonpos (x : EdgeCross) : edgeHeight x ≤ 0 := by
  apply (radialCorner_halfPlane _ _).mpr
  exact x.property.imp sub_nonpos.mpr sub_nonpos.mpr

private theorem edgeHeight_left_zero (z : EdgeSide) : edgeHeight (edgeCrossLeft z) = 0 ↔
    ‖(z.2 : ℂ)‖ = 1 ∧ 1 ≤ ‖(z.1 : ℂ)‖ := by
  have hf := mem_closedBall_zero_iff.mp z.2.property
  change (radialCorner (‖(z.1 : ℂ)‖ - 1, ‖(z.2 : ℂ)‖ - 1)).2 = 0 ↔ _
  rw [radialCorner_face]
  constructor
  · rintro (⟨hx, hy⟩ | ⟨hy, hx⟩) <;> constructor <;> linarith
  · rintro ⟨hy, hx⟩
    exact Or.inr ⟨sub_eq_zero.mpr hy, sub_nonneg.mpr hx⟩

/-- In particular the torus at both unit radii lies on the actual same external
zero-height locus as the two incident unit-circle faces. -/
theorem mem_exposedFaces_iff_edgeHeight_zero {i j : Fin 8} (a : e8Plumbing.toSimpleGraph.Adj i j)
    (x : Overlap i j) : x.val ∈ exposedFaces ↔ edgeHeight (edgeCoordinates a x) = 0 := by
  rcases edgeSide_cover a x with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · rw [edgeCoordinates_left, edgeHeight_left_zero]
    exact block_collar_face a z
  · rw [edgeCoordinates_right]
    have he : edgeHeight (edgeCrossRight z) = edgeHeight (edgeCrossLeft z) := min_comm _ _
    rw [he, edgeHeight_left_zero]
    exact block_collar_face a.symm z

end Smoothability.EightPlumbing
