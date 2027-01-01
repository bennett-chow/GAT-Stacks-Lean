/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-! # Real bilinear tensors and their mixed entries

Expand a complex bilinear tensor on the vectors (u - i Ju)/2 and (v + i Jv)/2.
The application to Ricci flow uses the real residual tensor at one point.
-/

namespace RicciFlow.Geometry.KahlerCoordinates

open Complex

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Four terms from a pair of conjugate types, with both halves included. -/
noncomputable def mixed (J : E →ₗ[ℝ] E) (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (u v : E) : ℂ :=
  ((B u v : ℂ) + I * B u (J v) - I * B (J u) v + B (J u) (J v)) / 4

/-- For an invariant real tensor the two pairs of terms agree. -/
-- BEGIN READER mixed_entry
theorem mixed_entry (J : E →ₗ[ℝ] E) (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hJ : ∀ u, J (J u) = -u)
    (hB : ∀ u v, B (J u) (J v) = B u v) (u v : E) :
    mixed J B u v = ((B u v : ℂ) - I * B (J u) v) / 2 := by
  have h := hB (J u) v
  rw [hJ, map_neg, LinearMap.neg_apply] at h
  unfold mixed
  rw [hB, ← h]
  push_cast
  ring
-- END READER mixed_entry

/-- The mixed equation recovers the entire invariant residual tensor. -/
-- BEGIN READER mixed_vanishes_iff
theorem mixed_vanishes_iff (J : E →ₗ[ℝ] E) (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hJ : ∀ u, J (J u) = -u)
    (hB : ∀ u v, B (J u) (J v) = B u v) :
    (∀ u v, mixed J B u v = 0) ↔ B = 0 := by
  constructor
  · intro h
    ext u v
    have hzero := h u v
    rw [mixed_entry J B hJ hB, div_eq_zero_iff] at hzero
    have hr := congrArg Complex.re (hzero.resolve_right two_ne_zero)
    simpa using hr
  · rintro rfl u v
    simp [mixed]
-- END READER mixed_vanishes_iff

/-- Pair each real direction with its quarter turn. For a symmetric tensor
the imaginary terms cancel without any invariance assumption. -/
-- BEGIN READER trace_in_pairs
theorem trace_in_pairs {ι : Type*} [Fintype ι]
    (J : E →ₗ[ℝ] E) (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hs : ∀ u v, B u v = B v u) (e : ι → E) :
    4 * ∑ j, mixed J B (e j) (e j) =
      ((∑ j, (B (e j) (e j) + B (J (e j)) (J (e j)))) : ℝ) := by
  rw [Finset.mul_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold mixed
  rw [hs (e j) (J (e j)), Complex.ofReal_add]
  ring
-- END READER trace_in_pairs

end RicciFlow.Geometry.KahlerCoordinates
