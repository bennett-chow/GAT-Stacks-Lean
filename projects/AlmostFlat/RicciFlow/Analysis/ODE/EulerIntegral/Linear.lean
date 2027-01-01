/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.ODE.EulerIntegral.Local

/-! # Exact linear laws and local bounds for Euler integrals -/

noncomputable section
open Set MeasureTheory

namespace EulerIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Scalar multiplication commutes with the actual weighted integral. -/
theorem average_smul (l c : ℝ) (F : ℝ → E) (s : ℝ) :
    average l (c • F) s = c • average l F s := by
  simp only [average, Pi.smul_apply, smul_comm _ c,
    intervalIntegral.integral_smul]

/-- Scalar multiplication commutes with the actual primitive. -/
theorem primitive_smul (l c : ℝ) (F : ℝ → E) (s : ℝ) :
    primitive l (c • F) s = c • primitive l F s := by
  simp only [primitive, average_smul, smul_comm s c]

/-- Additivity of the integral follows from local integrability of both inputs. -/
theorem average_add_Icc {l a b : ℝ} (hl : 0 ≤ l) (ha : a ≤ 0) (hb : 0 ≤ b)
    {F G : ℝ → E} (hF : ContinuousOn F (Icc a b)) (hG : ContinuousOn G (Icc a b))
    {s : ℝ} (hs : s ∈ Icc a b) :
    average l (F + G) s = average l F s + average l G s := by
  have h := average_sub_Icc hl ha hb hF (hG.const_smul (-1 : ℝ)) hs
  simpa only [neg_one_smul, sub_neg_eq_add, average, Pi.neg_apply,
    smul_neg, intervalIntegral.integral_neg] using h

/-- Additivity of the primitive on the original interval. -/
theorem primitive_add_Icc {l a b : ℝ} (hl : 0 ≤ l) (ha : a ≤ 0) (hb : 0 ≤ b)
    {F G : ℝ → E} (hF : ContinuousOn F (Icc a b)) (hG : ContinuousOn G (Icc a b))
    {s : ℝ} (hs : s ∈ Icc a b) :
    primitive l (F + G) s = primitive l F s + primitive l G s := by
  rw [primitive, primitive, primitive, average_add_Icc hl ha hb hF hG hs, smul_add]

/-- The exact average bound on any closed interval containing zero. -/
theorem norm_average_le_Icc {l a b M : ℝ} (hl : 0 ≤ l) (ha : a ≤ 0)
    (hb : 0 ≤ b) {F : ℝ → E} (hF : ∀ t ∈ Icc a b, ‖F t‖ ≤ M)
    {s : ℝ} (hs : s ∈ Icc a b) : ‖average l F s‖ ≤ M / (l + 1) := by
  apply norm_average_le hl
  intro t ht
  apply hF
  have h := (convex_Icc a b) ⟨ha, hb⟩ hs (sub_nonneg.mpr ht.2) ht.1
    (by ring : (1 - t) + t = 1)
  simpa only [smul_eq_mul, mul_zero, zero_add, mul_comm t s] using h

end EulerIntegral
