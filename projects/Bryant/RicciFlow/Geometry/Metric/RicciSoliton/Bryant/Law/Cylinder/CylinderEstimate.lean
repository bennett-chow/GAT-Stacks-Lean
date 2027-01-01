/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/


import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.InitialBounds
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.RoundTensorModes

/-! # Brendle–Law estimate on the round shrinking cylinder

The scalar coefficient of the Ricci tensor is half the mean of the normalized
horizontal trace, because the cylinder Ricci tensor is twice the unit link metric.
We first reassemble the four modes and state the universal decay estimate below.
-/

noncomputable section
open Set Bundle Manifold
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
namespace BryantLaw
private local instance : Fact (Module.finrank ℝ LinkAmbient = 3 + 1) := ⟨by simp [LinkAmbient]⟩
local notation "I₃" => 𝓡 3
local notation "P" => ModelWithCorners.prod (𝓡 3) 𝓘(ℝ)
local notation "g₃" => roundLinkMetric
local notation "LField" => Tensor0SField (I := I₃) (M := RoundLink) (n := ∞)
local notation "PField" => Tensor0SField (I := P) (M := RoundLink × ℝ) (n := ∞)

/-- The round shrinking Ricci flow `4(1-t) g_{S³}+dz²` with extinction time one. -/
def roundShrinkingMetric (t : ℝ) (ht : t < 1) : SmoothRiemannianMetric P (RoundLink × ℝ) :=
  cylinderMetric (scaleMetric (4 * (1 - t)) (mul_pos (by norm_num) (sub_pos.mpr ht)) g₃)

private theorem corrected_norm_from_bounds {t B μ : ℝ} (ht : 0 ≤ t) (ht' : t < 1) (hB : 0 ≤ B)
    {A : PField 2} {H : LField 2} {σ : LField 1} {χ : LField 0}
    (hor : IsCylinderComponent A H horizontalSlots) (mix : IsCylinderComponent A σ mixedSlots)
    (ax : IsCylinderComponent A χ axialSlots) (x : RoundLink) (z : ℝ)
    (sym : ∀ v w, A (x, z) (vec2 (I := P) v w) = A (x, z) (vec2 w v))
    (hφ : |horizontalTrace H x - μ| ≤ B * (1 - t) ^ (3 / 4 : ℝ))
    (hk : Real.sqrt (normSq0S g₃ x 2 (horizontalTF H x)) ≤ B * (1 - t) ^ (3 / 2 : ℝ))
    (hσ : Real.sqrt (normSq0S g₃ x 1 (σ x)) ≤ B * (1 - t) ^ (1 / 2 : ℝ))
    (hχ : |χ x Fin.elim0| ≤ B) :
    Real.sqrt (normSq0S (roundShrinkingMetric t ht') (x, z) 2
      (A (x, z) - (μ / 2) • metricRicciAt (roundShrinkingMetric t ht') (x, z))) ≤
      2 * B * (1 - t) ^ (-1 / 4 : ℝ) := by
  let G := roundShrinkingMetric t ht'
  let R := metricRicciAt G (x, z)
  let U := A (x, z) - (μ / 2) • R
  have hR (v w : TangentSpace P (x, z)) :
      R (vec2 (I := P) v w) = 2 * roundLinkMetric.inner x v.1 w.1 := by
    exact (metricRicciAt_apply_eq_ricciTensor G (x, z) v w).trans
      (ricci_shrinking_cylinder _ (x, z) v w)
  apply shrinking_round_cylinder_norm_bound ht ht' hB x z U (horizontalTF H x) (σ x)
    (φ := horizontalTrace H x - μ) (χ := χ x Fin.elim0) _ _ _ hφ hk hσ hχ
  · intro v w
    let u := vec2 (I := I₃) v w
    change A (x, z) _ - μ / 2 * R _ = (horizontalTrace H x - μ) * metricTensor0S g₃ x u +
      horizontalTF H x u
    rw [hor.horizontal_eval, hR (v, 0) (w, 0), horizontalTF_apply, metricTensor0S_apply]
    change H x u - μ / 2 * (2 * roundLinkMetric.inner x v w) =
      (horizontalTrace H x - μ) * roundLinkMetric.inner x v w +
        (H x u - horizontalTrace H x * metricTensor0S g₃ x u)
    rw [metricTensor0S_apply]
    change H x u - μ / 2 * (2 * roundLinkMetric.inner x v w) =
      (horizontalTrace H x - μ) * roundLinkMetric.inner x v w +
        (H x u - horizontalTrace H x * roundLinkMetric.inner x v w)
    ring
  · intro v
    have he := mix.mixed_eval x z v
    constructor
    · change A (x, z) _ - μ / 2 * R _ = _
      rw [he, hR (v, 0) (0, 1)]
      simp only [Integral.Measure.metricForMeasure_inner, sub_eq_self, mul_eq_zero, div_eq_zero_iff,
        OfNat.ofNat_ne_zero, or_false, false_or]
      exact Or.inr ((roundLinkMetric.inner x v).map_zero)
    · change A (x, z) _ - μ / 2 * R _ = _
      rw [sym (0, 1) (v, 0), he, hR (0, 1) (v, 0)]
      simp only [Integral.Measure.metricForMeasure_inner, sub_eq_self, mul_eq_zero, div_eq_zero_iff,
        OfNat.ofNat_ne_zero, or_false, false_or]
      exact Or.inr (congrArg (fun F : TangentSpace I₃ x →L[ℝ] ℝ => F v)
        (roundLinkMetric.inner x).map_zero)
  · change A (x, z) _ - μ / 2 * R _ = _
    rw [ax.axial_eval, hR (0, 1) (0, 1)]
    simp only [Integral.Measure.metricForMeasure_inner, sub_eq_self, mul_eq_zero, div_eq_zero_iff,
        OfNat.ofNat_ne_zero, or_false, false_or]
    exact Or.inr ((roundLinkMetric.inner x 0).map_zero)

private theorem mode_power_bound {p t B : ℝ} (ht : t < 1) (hB : 0 ≤ B) (hp : p ≤ 2) :
    2 * B * (2 * (1 - t)) ^ p ≤ (8 * B) * (1 - t) ^ p := by
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (sub_nonneg.mpr ht.le)]
  have hp' := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp
  rw [Real.rpow_two] at hp'
  nlinarith only [mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp' hB) (Real.rpow_nonneg (sub_nonneg.mpr ht.le) p)]

/-- After subtracting the trace mean times half the cylinder Ricci tensor,
the non-scalar modes cost only a universal multiple of the initial tensor norm.
The scalar bound comes separately from the round heat spectral gap. -/
theorem shrinking_cylinder_estimate_of_trace {T B C μ : ℝ} (hT : 1 / 2 ≤ T) (hT' : T < 1)
    (hB : 0 ≤ B) (hC : 0 ≤ C) {A : ℝ → PField 2}
    (sol : SolvesShrinkingCylinderLichnerowicz A (1 / 2) T)
    {H : ℝ → LField 2} {σ : ℝ → LField 1} {χ : ℝ → LField 0}
    (hor : ∀ t ∈ Icc (1 / 2) T, IsCylinderComponent (A t) (H t) horizontalSlots)
    (mix : ∀ t ∈ Icc (1 / 2) T, IsCylinderComponent (A t) (σ t) mixedSlots)
    (ax : ∀ t ∈ Icc (1 / 2) T, IsCylinderComponent (A t) (χ t) axialSlots)
    (hσc : ContinuousOn (fun p : ℝ × RoundLink => normSq0S g₃ p.2 1 (σ p.1 p.2))
      (Icc (1 / 2) T ×ˢ univ))
    (hkc : ContinuousOn (fun p : ℝ × RoundLink => normSq0S g₃ p.2 2 (horizontalTF (H p.1) p.2))
      (Icc (1 / 2) T ×ˢ univ))
    (hχc : ContinuousOn (fun p : ℝ × RoundLink => normSq0S g₃ p.2 0 (χ p.1 p.2))
      (Icc (1 / 2) T ×ˢ univ))
    (hinit : ∀ x, Real.sqrt (normSq0S (roundShrinkingMetric (1 / 2) (by norm_num)) (x, 0) 2
      (A (1 / 2) (x, 0))) ≤ B)
    (hφ : ∀ x, |horizontalTrace (H T) x - μ| ≤ C * B * (1 - T) ^ (3 / 4 : ℝ))
    (x : RoundLink) (z : ℝ) :
    Real.sqrt (normSq0S (roundShrinkingMetric T hT') (x, z) 2
      (A T (x, z) - (μ / 2) • metricRicciAt (roundShrinkingMetric T hT') (x, z))) ≤
        2 * ((C + 8) * B) * (1 - T) ^ (-1 / 4 : ℝ) := by
  have hs : (1 / 2 : ℝ) ∈ Icc (1 / 2) T := ⟨le_rfl, hT⟩
  have hT₀ : T ∈ Icc (1 / 2) T := ⟨hT, le_rfl⟩
  have hb (y) := cylinder_initial_block_bounds (hor _ hs) (mix _ hs) (ax _ hs) y 0
    (sol.symmetric _ hs (y, 0)) (by
      simpa only [roundShrinkingMetric, show (4 * (1 - 1 / 2) : ℝ) = 2 by norm_num] using hinit y)
  have hσk := shrinking_round_tensor_mode_bounds σ (fun r => horizontalTF (H r)) hT hT'
    (mul_nonneg (by norm_num) hB) hσc hkc (sol.mixed_heat hT' mix) (sol.tracefree_heat hT' hor)
    (fun y => (hb y).2.2.1.trans (by linarith only [hB])) (fun y => (hb y).2.1) x
  have hχ := shrinking_link_tensor_heat_bound g₃ χ hT hT' hB hχc (sol.axial_heat hT' ax)
    (fun y => (hb y).2.2.2) x
  rw [round_rank_zero_norm] at hχ
  norm_num only [zero_div, Real.rpow_zero, mul_one] at hχ
  have hD : 8 * B ≤ (C + 8) * B := by nlinarith only [mul_nonneg hC hB]
  have hDB : 0 ≤ (C + 8) * B := by positivity
  apply corrected_norm_from_bounds (by linarith only [hT]) hT' hDB (hor _ hT₀) (mix _ hT₀)
    (ax _ hT₀) x z (sol.symmetric _ hT₀ (x, z)) _ _ _ _
  · exact (hφ x).trans (mul_le_mul_of_nonneg_right (by nlinarith only [hB])
      (Real.rpow_nonneg (sub_nonneg.mpr hT'.le) _))
  · exact hσk.2.trans ((mode_power_bound hT' hB (by norm_num : (3 / 2 : ℝ) ≤ 2)).trans
      (mul_le_mul_of_nonneg_right hD (Real.rpow_nonneg (sub_nonneg.mpr hT'.le) _)))
  · exact hσk.1.trans ((mode_power_bound hT' hB (by norm_num : (1 / 2 : ℝ) ≤ 2)).trans
      (mul_le_mul_of_nonneg_right hD (Real.rpow_nonneg (sub_nonneg.mpr hT'.le) _)))
  · exact hχ.trans ((by linarith only [hB] : B ≤ 8 * B).trans hD)

end BryantLaw
