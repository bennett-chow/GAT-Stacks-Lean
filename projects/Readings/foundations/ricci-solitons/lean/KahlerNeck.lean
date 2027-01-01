/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith

/-!
# Ricci forms and closed surfaces

Algebra for the primitive of the Ricci form, the passage from a vanishing
integral to a zero of the density, and the comparison at that zero.
Stokes' theorem and the geometric input to tangent flow convergence are external.
-/

noncomputable section

namespace RicciFlow.Geometry.KahlerNeck

open MeasureTheory
open scoped RealInnerProductSpace

/-- Antisymmetrization after differentiating the potential one-form. -/
theorem exterior {E : Type*} (H : E → E → ℝ) (J : E → E)
    (hs : ∀ v w, H v w = H w v) (hj : ∀ v w, H v (J w) = -H (J v) w) (x y : E) :
    -H x (J y) + H y (J x) = 2 * H (J x) y := by
  rw [hj x y, hs y]
  ring

variable {S : Type*} [TopologicalSpace S] [PreconnectedSpace S] [MeasurableSpace S]
  {μ : Measure S} [NeZero μ] {f : S → ℝ}

/-- A continuous integrable real density of integral zero must vanish somewhere. -/
theorem zero_density (hc : Continuous f) (hi : Integrable f μ) (hz : ∫ x, f x ∂μ = 0) :
    ∃ x, f x = 0 := by
  by_cases h : ∀ x, 0 ≤ f x
  · exact ((integral_eq_zero_iff_of_nonneg h hi).mp hz).exists
  by_cases h' : ∀ x, f x ≤ 0
  · have hn : 0 ≤ -f := fun x => neg_nonneg.mpr (h' x)
    have hz' : ∫ x, -f x ∂μ = 0 := by rw [integral_neg, hz, neg_zero]
    obtain ⟨x, hx⟩ := ((integral_eq_zero_iff_of_nonneg hn hi.neg).mp hz').exists
    exact ⟨x, neg_eq_zero.mp hx⟩
  obtain ⟨x, hx⟩ := not_forall.mp h
  obtain ⟨y, hy⟩ := not_forall.mp h'
  exact intermediate_value_univ x y hc ⟨(not_le.mp hx).le, (not_le.mp hy).le⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- At a zero of the pulled-back Ricci form, the rotation of A v is normal. -/
theorem comparison {A J : E → E} {T : Set E} {b : ℝ}
    (hs : ∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫)
    (hj : ∀ v, ‖J v‖ = ‖v‖) (ha : ∀ v, A (J v) = J (A v))
    (hzero : ∀ v ∈ T, ∀ w ∈ T, ⟪J (A v), w⟫ = 0)
    (hn : ∀ z, (∀ w ∈ T, ⟪z, w⟫ = 0) → ‖A z‖ ≤ b * ‖z‖)
    (hb : 0 ≤ b) {v : E} (hv : v ∈ T) :
    ‖A v‖ ≤ b * ‖v‖ := by
  have hu := hn (J (A v)) (hzero v hv)
  rw [ha, hj, hj] at hu
  have hc := real_inner_le_norm (A (A v)) v
  rw [hs, real_inner_self_eq_norm_sq] at hc
  rcases (norm_nonneg (A v)).eq_or_lt with h | h
  · rw [← h]
    exact mul_nonneg hb (norm_nonneg v)
  apply le_of_mul_le_mul_left _ h
  nlinarith only [hc, mul_le_mul_of_nonneg_right hu (norm_nonneg v)]

/-- One point works for all vectors in the plane. -/
theorem surface {A J : S → E → E} {T : S → Set E} {b : S → ℝ}
    (hc : Continuous f) (hi : Integrable f μ) (hz : ∫ x, f x ∂μ = 0)
    (hs : ∀ x v w, ⟪A x v, w⟫ = ⟪v, A x w⟫)
    (hj : ∀ x v, ‖J x v‖ = ‖v‖) (ha : ∀ x v, A x (J x v) = J x (A x v))
    (hzero : ∀ x, f x = 0 → ∀ v ∈ T x, ∀ w ∈ T x, ⟪J x (A x v), w⟫ = 0)
    (hn : ∀ x z, (∀ w ∈ T x, ⟪z, w⟫ = 0) → ‖A x z‖ ≤ b x * ‖z‖)
    (hb : ∀ x, 0 ≤ b x) :
    ∃ x, ∀ v ∈ T x, ‖A x v‖ ≤ b x * ‖v‖ := by
  obtain ⟨x, hx⟩ := zero_density hc hi hz
  exact ⟨x, fun _ hv => comparison (hs x) (hj x) (ha x) (hzero x hx) (hn x) (hb x) hv⟩

/-- Apply the conclusion at one point to a unit tangent vector. -/
theorem half_gap {A : E → E} {v : E} {r δ : ℝ}
    (hv : ‖v‖ = 1) (hr : 0 ≤ r) (h : ‖A v‖ ≤ δ * ‖v‖)
    (he : ‖r • v - A v‖ ≤ δ) : r / 2 ≤ δ := by
  have hs := norm_add_le (r • v - A v) (A v)
  rw [sub_add_cancel, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, hv] at hs
  rw [hv] at h
  linarith

/-- Even allowing a different error bound and curvature scale at every
point, the error must reach half the scale somewhere. -/
theorem obstruction {A J : S → E → E} {T : S → Set E} {r δ : S → ℝ}
    (hc : Continuous f) (hi : Integrable f μ) (hz : ∫ x, f x ∂μ = 0)
    (hs : ∀ x v w, ⟪A x v, w⟫ = ⟪v, A x w⟫)
    (hj : ∀ x v, ‖J x v‖ = ‖v‖) (ha : ∀ x v, A x (J x v) = J x (A x v))
    (hzero : ∀ x, f x = 0 → ∀ v ∈ T x, ∀ w ∈ T x, ⟪J x (A x v), w⟫ = 0)
    (hn : ∀ x z, (∀ w ∈ T x, ⟪z, w⟫ = 0) → ‖A x z‖ ≤ δ x * ‖z‖)
    (hd : ∀ x, 0 ≤ δ x) (hr : ∀ x, 0 ≤ r x)
    (ht : ∀ x, ∃ v ∈ T x, ‖v‖ = 1 ∧ ‖r x • v - A x v‖ ≤ δ x) :
    ∃ x, r x / 2 ≤ δ x := by
  obtain ⟨x, hx⟩ := surface hc hi hz hs hj ha hzero hn hd
  obtain ⟨v, hv, hu, he⟩ := ht x
  exact ⟨x, half_gap hu (hr x) (hx v hv) he⟩

/-- A rotation takes a unit axial vector to a perpendicular unit vector
on which the Ricci endomorphism has exactly the same length. -/
theorem axis {A J : E → E} {v : E} (hv : ‖v‖ = 1)
    (hj : ∀ w, ‖J w‖ = ‖w‖) (hp : ⟪J v, v⟫ = 0) (ha : A (J v) = J (A v)) :
    ∃ w, ‖w‖ = 1 ∧ ⟪w, v⟫ = 0 ∧ ‖A w‖ = ‖A v‖ := by
  exact ⟨J v, (hj v).trans hv, hp, by rw [ha, hj]⟩

end RicciFlow.Geometry.KahlerNeck
