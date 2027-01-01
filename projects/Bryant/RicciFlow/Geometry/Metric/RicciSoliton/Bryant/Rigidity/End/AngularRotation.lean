/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.TraceFreeIsotropy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-! # Angular oscillation from infinitesimal plane rotations

A sector from a unit vector to an orthogonal unit vector has length `π/2`. Two such
sectors suffice to compare any pair of unit vectors in dimension at least three.
At a fixed point the isotropy action on a covariant two-tensor directly compares the
diagonal entries on an orthogonal pair of tangent directions.
-/

noncomputable section
open Set Submodule Module
open scoped RealInnerProductSpace

namespace BryantBlueprint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Infinitesimal rotation in the oriented plane of `u,v` when these are orthonormal. -/
def planeGenerator (u v : E) : E →L[ℝ] E :=
  (innerSL ℝ u).smulRight v - (innerSL ℝ v).smulRight u

@[simp] theorem planeGenerator_apply (u v x : E) :
    planeGenerator u v x = inner ℝ u x • v - inner ℝ v x • u := rfl

/-- A unit vector perpendicular to two prescribed vectors in dimension at least three. -/
theorem exists_common_perpendicular_unit [FiniteDimensional ℝ E] (hdim : 3 ≤ finrank ℝ E)
    (u v : E) : ∃ z : E, ‖z‖ = 1 ∧ inner ℝ u z = 0 ∧ inner ℝ v z = 0 := by
  classical
  let P : Submodule ℝ E := ℝ ∙ u ⊔ ℝ ∙ v
  have hline (w : E) : finrank ℝ (ℝ ∙ w) ≤ 1 := finrank_span_le_card ({w} : Set E)
  have hP : finrank ℝ P ≤ 2 :=
    (finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add (hline u) (hline v))
  have hsum := P.finrank_add_finrank_orthogonal
  obtain ⟨w, hw⟩ := (finrank_pos_iff_exists_ne_zero (R := ℝ) (M := Pᗮ)).mp (by omega)
  have hne : (w : E) ≠ 0 := fun h => hw (Subtype.ext h)
  refine ⟨‖(w : E)‖⁻¹ • (w : E), by simp [norm_smul, norm_ne_zero_iff.mpr hne], ?_, ?_⟩
  · simp [inner_smul_right, inner_right_of_mem_orthogonal
      (le_sup_left (α := Submodule ℝ E) (mem_span_singleton_self u)) w.2]
  · simp [inner_smul_right, inner_right_of_mem_orthogonal
      (le_sup_right (α := Submodule ℝ E) (mem_span_singleton_self v)) w.2]

/-- A unit-speed round sector, from `u` at zero to `v` at `π/2`. -/
def roundSector (u v : E) (t : ℝ) : E := Real.cos t • u + Real.sin t • v

theorem norm_roundSector {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : inner ℝ u v = 0) (t : ℝ) : ‖roundSector u v t‖ = 1 := by
  have hvu : inner ℝ v u = 0 := by rwa [real_inner_comm]
  have h : inner ℝ (roundSector u v t) (roundSector u v t) = 1 := by
    simp only [roundSector, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, huv, hvu, norm_smul, hu, hv,
      Real.norm_eq_abs, sq_abs, mul_one, mul_zero, add_zero, zero_add]
    nlinarith only [Real.sin_sq_add_cos_sq t]
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith only [h, norm_nonneg (roundSector u v t)]

theorem hasDerivAt_roundSector {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : inner ℝ u v = 0) (t : ℝ) :
    HasDerivAt (roundSector u v) (planeGenerator u v (roundSector u v t)) t := by
  have hvu : inner ℝ v u = 0 := by rwa [real_inner_comm]
  have hg : planeGenerator u v (roundSector u v t) = -Real.sin t • u + Real.cos t • v := by
    simp only [planeGenerator_apply, roundSector, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu, hv, huv, hvu, one_pow, mul_one, mul_zero, add_zero,
      zero_add, neg_smul]
    abel
  rw [hg]
  exact ((Real.hasDerivAt_cos t).smul_const u).add ((Real.hasDerivAt_sin t).smul_const v)

/-- Angular derivative control gives a uniform bound along the quarter-circle in its
own plane, including the endpoints. -/
theorem quarter_circle_oscillation {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : E → F) {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = 0)
    {δ : ℝ} (hd : ∀ z, ‖z‖ = 1 → DifferentiableAt ℝ a z)
    (hrot : ∀ z, ‖z‖ = 1 → ‖fderiv ℝ a z (planeGenerator u v z)‖ ≤ δ) :
    ‖a v - a u‖ ≤ δ * (Real.pi / 2) := by
  let γ := roundSector u v
  have hγ t : ‖γ t‖ = 1 := norm_roundSector hu hv huv t
  have hder t : HasDerivAt (fun z => a (γ z))
      (fderiv ℝ a (γ t) (planeGenerator u v (γ t))) t :=
    (hd _ (hγ t)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_roundSector hu hv huv t)
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (a := (0 : ℝ)) (b := Real.pi / 2) (fun t _ => (hder t).hasDerivWithinAt)
    (fun t _ => hrot _ (hγ t)) (Real.pi / 2) ⟨by positivity, le_rfl⟩
  simpa [γ, roundSector] using h

/-- Uniform bounds for the infinitesimal action control every angular scalar difference
on a round sphere in dimension at least three. -/
theorem sphere_oscillation_of_generator_bound [FiniteDimensional ℝ E] (hdim : 3 ≤ finrank ℝ E)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (a : E → F) {δ : ℝ}
    (hd : ∀ z, ‖z‖ = 1 → DifferentiableAt ℝ a z)
    (hrot : ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → inner ℝ u v = 0 → ∀ z, ‖z‖ = 1 →
      ‖fderiv ℝ a z (planeGenerator u v z)‖ ≤ δ)
    (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : ‖a u - a v‖ ≤ Real.pi * δ := by
  obtain ⟨z, hz, huz, hvz⟩ := exists_common_perpendicular_unit hdim u v
  have h₁ := quarter_circle_oscillation a hu hz huz hd (hrot _ _ hu hz huz)
  have h₂ := quarter_circle_oscillation a hv hz hvz hd (hrot _ _ hv hz hvz)
  rw [norm_sub_rev (a z)] at h₁
  calc
    ‖a u - a v‖ ≤ ‖a u - a z‖ + ‖a z - a v‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ δ * (Real.pi / 2) + δ * (Real.pi / 2) := add_le_add h₁ h₂
    _ = Real.pi * δ := by ring

/-- Quantitative isotropy from the stabilizer Lie algebra at a single point. The
derivative bound here is precisely the two slot terms of the Lie derivative at a
fixed point. The common perpendicular is taken in the tangent space itself. -/
theorem bilinear_bound_of_infinitesimal_isotropy [FiniteDimensional ℝ E]
    (hdim : 3 ≤ finrank ℝ E) (S : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hsymm : ∀ u v, S u v = S v u)
    {ι : Type*} [Fintype ι] [Nonempty ι] (e : ι → E) (w : ι → ℝ)
    (he : ∀ i, ‖e i‖ = 1) (hw : ∀ i, 0 < w i) (htrace : ∑ i, w i * S (e i) (e i) = 0)
    {δ : ℝ} (hiso : ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → inner ℝ u v = 0 →
      |S (planeGenerator u v u) v + S u (planeGenerator u v v)| ≤ δ) :
    ∀ x y : E, |S x y| ≤ (2 * δ) * ‖x‖ * ‖y‖ := by
  apply bilinear_bound_of_trace_zero_of_unit_oscillation S hsymm e w he hw htrace
  have hpair u v (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = 0) :
      |S v v - S u u| ≤ δ := by
    have hvu : inner ℝ v u = 0 := by rwa [real_inner_comm]
    simpa [planeGenerator_apply, hu, hv, huv, hvu, real_inner_self_eq_norm_sq, sub_eq_add_neg]
      using hiso u v hu hv huv
  intro u v hu hv
  obtain ⟨z, hz, huz, hvz⟩ := exists_common_perpendicular_unit hdim u v
  have h₁ := hpair u z hu hz huz
  have h₂ := hpair v z hv hz hvz
  rw [abs_sub_comm] at h₁
  calc
    |S u u - S v v| ≤ |S u u - S z z| + |S z z - S v v| := abs_sub_le _ _ _
    _ ≤ δ + δ := add_le_add h₁ h₂
    _ = 2 * δ := by ring

end BryantBlueprint
