/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import TauCeti.Topology.Homotopy.AvoidPoint

/-! # Collapsing a small coordinate ball through an actual homotopy -/

public section
noncomputable section

open Set Topology Metric ContinuousMap

namespace Smoothability

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M]

/-- A continuous radial map collapsing the unit ball and fixing radii at least two. -/
@[expose] def radialShrink (v : E) : E := min 1 (max 0 (‖v‖ - 1)) • v

theorem continuous_radialShrink : Continuous (radialShrink (E := E)) :=
  (continuous_const.min (continuous_const.max (continuous_norm.sub continuous_const))).smul
    continuous_id

theorem radialShrink_eq_zero {v : E} (hv : ‖v‖ ≤ 1) : radialShrink v = 0 := by
  rw [radialShrink, max_eq_left (by linarith), min_eq_right (by norm_num), zero_smul]

theorem radialShrink_eq_self {v : E} (hv : 2 ≤ ‖v‖) : radialShrink v = v := by
  rw [radialShrink, min_eq_left (le_trans (by linarith) (le_max_right _ _)), one_smul]

/-- A full coordinate embedding gives an ambient collapse homotopic to the identity.
The collapse has the prescribed radial formula and fixes the exterior of radius two. -/
theorem exists_coordinateCollapse [ProperSpace E] [T2Space M]
    (f : C(E, M)) (hf : IsOpenEmbedding f) :
    ∃ F : C(M, M), Homotopic (ContinuousMap.id M) F ∧
      (∀ v, F (f v) = f (radialShrink v)) ∧
      (∀ x, x ∉ f '' ball (0 : E) 2 → F x = x) := by
  let φ := (hf.toOpenPartialHomeomorph f).symm
  have hsource : φ.source = range f := hf.toOpenPartialHomeomorph_target f
  have htarget : φ.target = univ := hf.toOpenPartialHomeomorph_source f
  have hleft (v : E) : φ (f v) = v := hf.toOpenPartialHomeomorph_left_inv f
  have hright (x : M) (hx : x ∈ φ.source) : f (φ x) = x :=
    hf.toOpenPartialHomeomorph_right_inv f (hsource ▸ hx)
  let w : M → E := fun x => radialShrink (φ x)
  have hw : ContinuousOn w φ.source := continuous_radialShrink.comp_continuousOn φ.continuousOn
  let K : Set M := f '' closedBall (0 : E) 2
  have hK : IsClosed K := ((isCompact_closedBall (0 : E) 2).image f.continuous).isClosed
  have hKS : K ⊆ φ.source := by
    rw [hsource]
    exact image_subset_range _ _
  have hmove : {x : M | x ∈ φ.source ∧ w x ≠ φ x} ⊆ K := by
    intro x hx
    have hn : ‖φ x‖ < 2 := lt_of_not_ge fun h => hx.2 (radialShrink_eq_self h)
    exact ⟨φ x, mem_closedBall_zero_iff.mpr hn.le, hright x hx.1⟩
  have hclosure : closure {x : M | x ∈ φ.source ∧ w x ≠ φ x} ⊆ φ.source :=
    (closure_minimal hmove hK).trans hKS
  have hseg (x : M) (_ : x ∈ φ.source) : segment ℝ (φ x) (w x) ⊆ φ.target := by
    rw [htarget]
    exact subset_univ _
  let S : Set M := (f '' ball (0 : E) 2)ᶜ
  have hfix (x : M) (hx : x ∈ S) (hxs : x ∈ φ.source) : w x = φ x := by
    apply radialShrink_eq_self
    by_contra hn
    exact hx ⟨φ x, mem_ball_zero_iff.mpr (lt_of_not_ge hn), hright x hxs⟩
  obtain ⟨F, hF, hFo, ⟨H⟩⟩ := (ContinuousMap.id M).exists_homotopyRel_of_segment_subset_target
    φ hw hclosure hseg hfix
  refine ⟨F, ⟨H.toHomotopy⟩, ?_, ?_⟩
  · intro v
    have hfv : f v ∈ φ.source := hsource ▸ mem_range_self v
    rw [hF (f v) hfv]
    change f (radialShrink (φ (f v))) = f (radialShrink v)
    rw [hleft]
  · intro x hx
    by_cases hxs : x ∈ φ.source
    · rw [hF x hxs, hfix x hx hxs]
      exact φ.left_inv hxs
    · exact hFo x hxs

end Smoothability
