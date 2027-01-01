/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedScalarSwitch

/-! # The size and support of the joining correction on the exterior scalar band -/

namespace RicciFlow.VolumeDichotomy

/-- Uniform expansion of the actual signed ratio on the small-lower-block region.
Here A ≤ K N, N δ ≤ 1, and c may be the regularized gap. -/
theorem signed_join_ratio_error {m W D K α : ℝ} (hm : 0 < m) (hW : 0 ≤ W)
    (hD : 0 ≤ D) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a w b c N A δ ρ : ℝ), m ≤ a → m ≤ w → w ≤ W →
      0 ≤ A → A ≤ K * N → 0 ≤ δ → N * δ ≤ 1 → |b| ≤ D * δ → |c| ≤ D * δ →
      |a - (w + b)| ≤ δ →
      let φ := w - (N + 2 * w) * b + A * b^2 / w + α * c
      |φ / a - (1 - ρ) - (ρ - N * b / a)| ≤ C * δ := by
  let C := (1 + D + 2 * W * D + K * D^2 / m + |α| * D) / m + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro a w b c N A δ ρ ha hw hwW hA hAK hδ hNδ hb hc htr φ
  have ha0 := hm.trans_le ha
  have hw0 := hm.trans_le hw
  have hwerr : |w - a| ≤ (1 + D) * δ := by
    have hle := abs_add_le (a - (w + b)) b
    rw [show a - (w + b) + b = a - w by ring,abs_sub_comm] at hle
    linarith only [hle,htr,hb]
  have hlin : |2 * w * b| ≤ (2 * W * D) * δ := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ 2 * w by positivity)]
    have hh := mul_le_mul (show 2 * w ≤ 2 * W by linarith) hb (abs_nonneg b) (by positivity)
    linarith only [hh]
  have hb2 : b^2 ≤ D^2 * δ^2 := by nlinarith only [sq_le_sq' (abs_le.mp hb).1 (abs_le.mp hb).2]
  have hAN : A * δ ≤ K := by
    have ht := mul_le_mul_of_nonneg_right hAK hδ
    have hs := mul_le_mul_of_nonneg_left hNδ hK
    linarith only [ht,hs]
  have hquad : |A * b^2 / w| ≤ (K * D^2 / m) * δ := by
    rw [abs_of_nonneg (by positivity : 0 ≤ A * b^2 / w)]
    have ht := mul_le_mul_of_nonneg_left hb2 hA
    have hs := mul_le_mul_of_nonneg_right hAN (show 0 ≤ D^2 * δ by positivity)
    have heq : (K * D^2 / m) * m = K * D^2 := div_mul_cancel₀ _ hm.ne'
    have hden := mul_le_mul_of_nonneg_left hw (show 0 ≤ (K * D^2 / m) * δ by positivity)
    apply (div_le_iff₀ hw0).mpr
    nlinarith only [ht,hs,hden,congrArg (fun t : ℝ => t * δ) heq]
  have hlast : |α * c| ≤ (|α| * D) * δ := by
    rw [abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left hc (abs_nonneg _)
  have he : φ / a - (1 - ρ) - (ρ - N * b / a) =
      (w - a + (-(2 * w * b)) + A * b^2 / w + α * c) / a := by
    dsimp [φ]; field_simp; ring
  rw [he,abs_div,abs_of_pos ha0]
  apply (div_le_iff₀ ha0).mpr
  have hsum := (abs_add_le (w - a) (-(2 * w * b))).trans (add_le_add hwerr (by simpa using hlin))
  have hsum' := (abs_add_le _ _).trans (add_le_add hsum hquad)
  have hsum'' := (abs_add_le _ _).trans (add_le_add hsum' hlast)
  have hden := mul_le_mul_of_nonneg_left ha (mul_nonneg hC.le hδ)
  have hfac : C * m = 1 + D + 2 * W * D + K * D^2 / m + |α| * D + m := by
    dsimp only [C]; rw [add_mul,div_mul_cancel₀ _ hm.ne',one_mul]
  nlinarith only [hsum'',hden,congrArg (fun t : ℝ => t * δ) hfac,mul_nonneg hm.le hδ]

/-- The region where the two definitions meet lies on the constant left tail of J.
Every point of the smoothing transition has positive lower trace at the δ scale. -/
theorem signed_join_collar_and_transition {q a w b N δ ρ : ℝ}
    (hN : 0 < N) (hδ : 0 ≤ δ) (hscale : N * δ = ρ)
    (ha : 0 < a) (haw : a ≤ 3 * w / 2) (herr : |q - (ρ - N * b / a)| ≤ ρ / 4) :
    (3 * δ * w ≤ b → q ≤ -(ρ / 4)) ∧ (q ≤ ρ / 4 → a * δ / 2 ≤ b) := by
  have h := abs_le.mp herr
  constructor
  · intro hb
    have hratio : 2 * ρ ≤ N * b / a := by
      apply (le_div_iff₀ ha).mpr
      have hden := mul_le_mul_of_nonneg_left haw (show 0 ≤ 2 * (N * δ) by positivity)
      have hnum := mul_le_mul_of_nonneg_left hb hN.le
      rw [← hscale]; nlinarith only [hden,hnum]
    linarith only [h.2,hratio,hscale,mul_nonneg hN.le hδ]
  · intro hq
    have hratio : ρ / 2 ≤ N * b / a := by linarith only [h.1,hq]
    have hb := (le_div_iff₀ ha).mp hratio
    apply le_of_mul_le_mul_left (a := N) _ hN
    rw [← hscale] at hb
    linarith only [hb]

end RicciFlow.VolumeDichotomy
