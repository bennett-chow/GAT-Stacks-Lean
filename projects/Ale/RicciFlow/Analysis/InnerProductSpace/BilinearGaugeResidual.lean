/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.InnerProductSpace.BilinearGauge

/-! # The tensor residual after an inverse gauge

The new-frame estimate uses the exact cancellation e(e⁻¹R)=R. It therefore
loses only two inverse factors, one from each input slot.
-/

noncomputable section
namespace ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Old-metric and new-frame residual estimates from the actual tensor
correction identity. No projection or estimate on a correction solver is assumed. -/
theorem bilinearHilbertSchmidtNorm_gauge_residual_le (e : E ≃L[ℝ] E)
    (T B₀ B₁ R : E →L[ℝ] E →L[ℝ] E) {δ : ℝ} (hδ : δ < 1)
    (hclose : ‖e.toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖ ≤ δ)
    (hT : ∀ v w, T v w = B₀ v w + B₁ v w + e.symm (-B₁ v w + R v w)) :
    (T - B₀).bilinearHilbertSchmidtNorm ≤
        (δ * B₁.bilinearHilbertSchmidtNorm + R.bilinearHilbertSchmidtNorm) / (1 - δ) ∧
      bilinearHilbertSchmidtNorm ((compL ℝ E E E e.toContinuousLinearMap).comp
        (T.bilinearComp e.symm.toContinuousLinearMap e.symm.toContinuousLinearMap) - B₀) ≤
        (((1 + δ) / (1 - δ) ^ 2) - 1) * B₀.bilinearHilbertSchmidtNorm +
          (δ * B₁.bilinearHilbertSchmidtNorm + R.bilinearHilbertSchmidtNorm) /
            (1 - δ) ^ 2 := by
  let s := e.symm.toContinuousLinearMap
  let P := (compL ℝ E E E (e.toContinuousLinearMap - ContinuousLinearMap.id ℝ E)).comp B₁ + R
  have hold : T - B₀ =
      (compL ℝ E E E (ContinuousLinearMap.id ℝ E - s)).comp B₁ +
        (compL ℝ E E E s).comp R := by
    ext v w
    change T v w - B₀ v w = (B₁ v w - e.symm (B₁ v w)) + e.symm (R v w)
    rw [hT, map_add, map_neg]
    abel
  constructor
  · exact (congrArg bilinearHilbertSchmidtNorm hold).le.trans
      (bilinearHilbertSchmidtNorm_inverse_correction_le e B₁ R hδ hclose)
  · have hnew : (compL ℝ E E E e.toContinuousLinearMap).comp
        (T.bilinearComp s s) - B₀ =
        ((compL ℝ E E E e.toContinuousLinearMap).comp (B₀.bilinearComp s s) - B₀) +
          P.bilinearComp s s := by
      ext v w
      change e (T (e.symm v) (e.symm w)) - B₀ v w =
        (e (B₀ (e.symm v) (e.symm w)) - B₀ v w) +
          ((e (B₁ (e.symm v) (e.symm w)) - B₁ (e.symm v) (e.symm w)) +
            R (e.symm v) (e.symm w))
      rw [hT, map_add, map_add, e.apply_symm_apply]
      abel
    have hP : P.bilinearHilbertSchmidtNorm ≤
        δ * B₁.bilinearHilbertSchmidtNorm + R.bilinearHilbertSchmidtNorm := by
      calc
        _ ≤ bilinearHilbertSchmidtNorm ((compL ℝ E E E
            (e.toContinuousLinearMap - ContinuousLinearMap.id ℝ E)).comp B₁) +
              R.bilinearHilbertSchmidtNorm :=
          bilinearHilbertSchmidtNorm_add_le _ _
        _ ≤ ‖e.toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖ *
            B₁.bilinearHilbertSchmidtNorm + R.bilinearHilbertSchmidtNorm :=
          add_le_add (bilinearHilbertSchmidtNorm_postcomp_le _ _) le_rfl
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hclose
          (bilinearHilbertSchmidtNorm_nonneg _)) le_rfl
    obtain ⟨_, hs, _⟩ := e.norm_bounds_of_sub_id_le hδ hclose
    have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hclose
    have hPbound : (P.bilinearComp s s).bilinearHilbertSchmidtNorm ≤
        (δ * B₁.bilinearHilbertSchmidtNorm + R.bilinearHilbertSchmidtNorm) /
          (1 - δ) ^ 2 := by
      have hB₁ := B₁.bilinearHilbertSchmidtNorm_nonneg
      have hR := R.bilinearHilbertSchmidtNorm_nonneg
      calc
        _ ≤ P.bilinearHilbertSchmidtNorm * ‖s‖ * ‖s‖ :=
          bilinearHilbertSchmidtNorm_bilinearComp_le _ _ _
        _ ≤ (δ * B₁.bilinearHilbertSchmidtNorm + R.bilinearHilbertSchmidtNorm) *
            (1 - δ)⁻¹ * (1 - δ)⁻¹ := by gcongr
        _ = _ := by rw [div_eq_mul_inv, ← inv_pow]; ring
    apply (congrArg bilinearHilbertSchmidtNorm hnew).le.trans
    exact (bilinearHilbertSchmidtNorm_add_le _ _).trans
      (add_le_add (bilinearHilbertSchmidtNorm_gauge_sub_self_le e B₀ hδ hclose) hPbound)

end ContinuousLinearMap
