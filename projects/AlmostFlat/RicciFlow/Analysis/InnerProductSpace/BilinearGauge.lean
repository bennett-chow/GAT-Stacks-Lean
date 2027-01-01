/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.InnerProductSpace.BilinearHilbertSchmidt
import RicciFlow.Analysis.Normed.Operator.NearIdentityEquiv
import Mathlib.Tactic.FieldSimp

/-! # Near-identity gauge bounds in the ordered tensor norm

The input inner product is fixed throughout. The expression `e ∘ B(e⁻¹·,e⁻¹·)`
is exactly the coefficient representation of B after pulling the metric back
by e. No tensor operator norm is substituted for the ordered Hilbert–Schmidt
norm. The inverse-correction estimate is purely pointwise algebra.
-/

noncomputable section
namespace ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The sharp type (1,2) metric-transport factor for a near-identity gauge. -/
theorem bilinearHilbertSchmidtNorm_gauge_le (e : E ≃L[ℝ] E)
    (B : E →L[ℝ] E →L[ℝ] E) {δ : ℝ} (hδ : δ < 1)
    (hclose : ‖e.toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖ ≤ δ) :
    bilinearHilbertSchmidtNorm ((compL ℝ E E E e.toContinuousLinearMap).comp
      (B.bilinearComp e.symm.toContinuousLinearMap e.symm.toContinuousLinearMap)) ≤
        ((1 + δ) / (1 - δ) ^ 2) * B.bilinearHilbertSchmidtNorm := by
  obtain ⟨he, hs, _⟩ := e.norm_bounds_of_sub_id_le hδ hclose
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hclose
  have hb := B.bilinearHilbertSchmidtNorm_nonneg
  calc
    _ ≤ (‖e.toContinuousLinearMap‖ * ‖e.symm.toContinuousLinearMap‖ *
        ‖e.symm.toContinuousLinearMap‖) * B.bilinearHilbertSchmidtNorm :=
      bilinearHilbertSchmidtNorm_transport_le _ _ _ _
    _ ≤ ((1 + δ) * (1 - δ)⁻¹ * (1 - δ)⁻¹) * B.bilinearHilbertSchmidtNorm := by
      gcongr
    _ = _ := by rw [div_eq_mul_inv, ← inv_pow]; ring

/-- The actual inverse-gauge correction `(I-s)B+sR` is bounded in the
original ordered tensor norm, where s is the inverse of e. -/
theorem bilinearHilbertSchmidtNorm_inverse_correction_le (e : E ≃L[ℝ] E)
    (B R : E →L[ℝ] E →L[ℝ] E) {δ : ℝ} (hδ : δ < 1)
    (hclose : ‖e.toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖ ≤ δ) :
    (((compL ℝ E E E (ContinuousLinearMap.id ℝ E - e.symm.toContinuousLinearMap)).comp B) +
      (compL ℝ E E E e.symm.toContinuousLinearMap).comp R).bilinearHilbertSchmidtNorm ≤
        (δ * B.bilinearHilbertSchmidtNorm + R.bilinearHilbertSchmidtNorm) / (1 - δ) := by
  obtain ⟨_, hs, hsi⟩ := e.norm_bounds_of_sub_id_le hδ hclose
  rw [norm_sub_rev] at hsi
  calc
    _ ≤ bilinearHilbertSchmidtNorm
          ((compL ℝ E E E (ContinuousLinearMap.id ℝ E - e.symm.toContinuousLinearMap)).comp B) +
        ((compL ℝ E E E e.symm.toContinuousLinearMap).comp R).bilinearHilbertSchmidtNorm :=
      bilinearHilbertSchmidtNorm_add_le _ _
    _ ≤ ‖ContinuousLinearMap.id ℝ E - e.symm.toContinuousLinearMap‖ * B.bilinearHilbertSchmidtNorm +
        ‖e.symm.toContinuousLinearMap‖ * R.bilinearHilbertSchmidtNorm :=
      add_le_add (bilinearHilbertSchmidtNorm_postcomp_le _ _)
        (bilinearHilbertSchmidtNorm_postcomp_le _ _)
    _ ≤ (δ / (1 - δ)) * B.bilinearHilbertSchmidtNorm +
        (1 - δ)⁻¹ * R.bilinearHilbertSchmidtNorm :=
      add_le_add (mul_le_mul_of_nonneg_right hsi (bilinearHilbertSchmidtNorm_nonneg _))
        (mul_le_mul_of_nonneg_right hs (bilinearHilbertSchmidtNorm_nonneg _))
    _ = _ := by simp only [div_eq_mul_inv]; ring

/-- The full tensor action differs from the identity by an explicit bound
that tends to zero linearly with the original operator-norm perturbation. -/
theorem bilinearHilbertSchmidtNorm_gauge_sub_self_le (e : E ≃L[ℝ] E)
    (B : E →L[ℝ] E →L[ℝ] E) {δ : ℝ} (hδ : δ < 1)
    (hclose : ‖e.toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖ ≤ δ) :
    bilinearHilbertSchmidtNorm (((compL ℝ E E E e.toContinuousLinearMap).comp
      (B.bilinearComp e.symm.toContinuousLinearMap e.symm.toContinuousLinearMap)) - B) ≤
        (((1 + δ) / (1 - δ) ^ 2) - 1) * B.bilinearHilbertSchmidtNorm := by
  let s := e.symm.toContinuousLinearMap
  let A := (compL ℝ E E E (e.toContinuousLinearMap - ContinuousLinearMap.id ℝ E)).comp
    (B.bilinearComp s s)
  let C := B.bilinearComp (s - ContinuousLinearMap.id ℝ E) s
  let D := (B.flip.comp (s - ContinuousLinearMap.id ℝ E)).flip
  have hsplit : (compL ℝ E E E e.toContinuousLinearMap).comp (B.bilinearComp s s) - B =
      (A + C) + D := by
    ext x y
    simp only [A, C, D, comp_apply, compL_apply, bilinearComp_apply, sub_apply, add_apply,
      id_apply, flip_apply, map_sub]
    abel
  obtain ⟨_, hs, hsi⟩ := e.norm_bounds_of_sub_id_le hδ hclose
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hclose
  have hb := B.bilinearHilbertSchmidtNorm_nonneg
  have hden : 0 < 1 - δ := sub_pos.mpr hδ
  have hA : A.bilinearHilbertSchmidtNorm ≤
      (δ * (1 - δ)⁻¹ * (1 - δ)⁻¹) * B.bilinearHilbertSchmidtNorm := by
    calc
      _ ≤ (‖e.toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖ * ‖s‖ * ‖s‖) *
          B.bilinearHilbertSchmidtNorm := bilinearHilbertSchmidtNorm_transport_le _ _ _ _
      _ ≤ _ := by gcongr
  have hC : C.bilinearHilbertSchmidtNorm ≤
      B.bilinearHilbertSchmidtNorm * (δ / (1 - δ)) * (1 - δ)⁻¹ := by
    calc
      _ ≤ B.bilinearHilbertSchmidtNorm * ‖s - ContinuousLinearMap.id ℝ E‖ * ‖s‖ :=
        bilinearHilbertSchmidtNorm_bilinearComp_le _ _ _
      _ ≤ _ := by gcongr
  have hD : D.bilinearHilbertSchmidtNorm ≤
      B.bilinearHilbertSchmidtNorm * (δ / (1 - δ)) := by
    rw [show D = (B.flip.comp (s - ContinuousLinearMap.id ℝ E)).flip from rfl,
      bilinearHilbertSchmidtNorm_flip]
    calc
      _ ≤ B.flip.bilinearHilbertSchmidtNorm * ‖s - ContinuousLinearMap.id ℝ E‖ :=
        bilinearHilbertSchmidtNorm_comp_le _ _
      _ = B.bilinearHilbertSchmidtNorm * ‖s - ContinuousLinearMap.id ℝ E‖ := by
        rw [bilinearHilbertSchmidtNorm_flip]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsi hb
  have hnorm := congrArg (fun T : E →L[ℝ] E →L[ℝ] E => T.bilinearHilbertSchmidtNorm) hsplit
  apply hnorm.le.trans
  calc
    _ ≤ (A.bilinearHilbertSchmidtNorm + C.bilinearHilbertSchmidtNorm) +
        D.bilinearHilbertSchmidtNorm :=
      (bilinearHilbertSchmidtNorm_add_le (A + C) D).trans
        (add_le_add (bilinearHilbertSchmidtNorm_add_le A C) (le_refl _))
    _ ≤ ((δ * (1 - δ)⁻¹ * (1 - δ)⁻¹) * B.bilinearHilbertSchmidtNorm +
        B.bilinearHilbertSchmidtNorm * (δ / (1 - δ)) * (1 - δ)⁻¹) +
        B.bilinearHilbertSchmidtNorm * (δ / (1 - δ)) := add_le_add (add_le_add hA hC) hD
    _ = _ := by field_simp; ring

end ContinuousLinearMap
