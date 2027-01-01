/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # A parameter image inside a time slab times an affine box

The `k`-coordinate replacement for `volume_image_le_of_triangular_coordinate_bounds`
(`TriangularImageBound`, two coordinates). If every point of `U` has time within `h` of `t₀`
and the transformed coordinates `B (Y - c)` lie in `[-C, C]^k`, then the image of `U` in
`ℝ × ℝᵏ` lies in `[t₀ - h, t₀ + h] × (c + B⁻¹ [-C, C]^k)`, whose Lebesgue measure is
`2h (2C)^k / det B`. The image itself is not assumed measurable.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace RicciFlow.Bamler.Structure

/-- **Slab-times-affine-box image bound.** A parameter image whose time stays within `h` of
`t₀` and whose transformed coordinates `B (Y - c)` stay in `[-C, C]^k` has outer Lebesgue
measure at most `2h (2C)^k / det B`. -/
theorem volume_image_le_of_matrix_coordinate_bounds {α : Type*} {k : ℕ} (U : Set α)
    (f : α → ℝ × (Fin k → ℝ)) (B : Matrix (Fin k) (Fin k) ℝ) (hB : 0 < B.det)
    (c : Fin k → ℝ) (t₀ h C : ℝ) (hh : 0 ≤ h) (hC : 0 ≤ C)
    (htime : ∀ z ∈ U, (f z).1 ∈ Icc (t₀ - h) (t₀ + h))
    (hcoord : ∀ z ∈ U, ∀ i, |∑ j, B i j * ((f z).2 j - c j)| ≤ C) :
    volume (f '' U) ≤ ENNReal.ofReal (2 * h * (2 * C) ^ k / B.det) := by
  let Q : Set (Fin k → ℝ) := Icc (fun _ => -C) (fun _ => C)
  let T : Set (Fin k → ℝ) := (fun v => v + -c) ⁻¹' ((Matrix.toLin' B) ⁻¹' Q)
  have hsub : f '' U ⊆ Icc (t₀ - h) (t₀ + h) ×ˢ T := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨htime z hz, ?_⟩
    change Matrix.toLin' B ((f z).2 + -c) ∈ Q
    rw [Matrix.toLin'_apply]
    refine ⟨fun i => ?_, fun i => ?_⟩
    all_goals
      have hi := abs_le.mp (hcoord z hz i)
      simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.neg_apply, ← sub_eq_add_neg]
    · exact hi.1
    · exact hi.2
  have hdet : LinearMap.det (Matrix.toLin' B) ≠ 0 := by
    rw [LinearMap.det_toLin']
    exact hB.ne'
  have hvolT : volume T = ENNReal.ofReal (B.det⁻¹) * ENNReal.ofReal ((2 * C) ^ k) := by
    dsimp only [T]
    rw [measure_preimage_add_right, Measure.addHaar_preimage_linearMap _ hdet,
      LinearMap.det_toLin', abs_of_pos (inv_pos.mpr hB)]
    congr 1
    dsimp only [Q]
    rw [Real.volume_Icc_pi]
    simp only [sub_neg_eq_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (p := C + C) (by linarith only [hC])]
    congr 1
    ring
  calc
    volume (f '' U) ≤ volume (Icc (t₀ - h) (t₀ + h) ×ˢ T) := measure_mono hsub
    _ = volume (Icc (t₀ - h) (t₀ + h)) * volume T := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
    _ = ENNReal.ofReal (2 * h) *
        (ENNReal.ofReal (B.det⁻¹) * ENNReal.ofReal ((2 * C) ^ k)) := by
      rw [Real.volume_Icc, hvolT]
      congr 2
      ring
    _ = ENNReal.ofReal (2 * h * (2 * C) ^ k / B.det) := by
      rw [← ENNReal.ofReal_mul (inv_pos.mpr hB).le,
        ← ENNReal.ofReal_mul (p := 2 * h) (by linarith only [hh])]
      congr 1
      rw [div_eq_mul_inv]
      ring

end RicciFlow.Bamler.Structure
