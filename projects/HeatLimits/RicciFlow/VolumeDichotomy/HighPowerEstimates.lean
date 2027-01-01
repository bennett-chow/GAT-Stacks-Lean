import RicciFlow.VolumeDichotomy.PowerMargin

/-! # Quantitative margins for the high-scalar weight in §3 -/
noncomputable section
namespace RicciFlow.VolumeDichotomy

/-- Normalized scalar density coefficient, with L = ΔS/S² and R = 2|Ric|²/S². -/
def normalizedHighPowerH (T S L R : ℝ) : ℝ :=
  (2 - 2 / T) * L + (1 - 2 / T) * (R - 1 / S)

/-- The cylindrical limiting margin survives explicit errors in both curvature terms. -/
theorem normalizedHighPowerH_lower {S T L R : ℝ} (hS : 4 ≤ S) (hT : 4 ≤ T)
    {e d : ℝ} (he : |L| ≤ e) (hd : 1 - d ≤ R) (hd' : d ≤ 3 / 4) :
    3 / 8 - 2 * e - d / 2 ≤ normalizedHighPowerH T S L R := by
  have hS' : 0 < S := by linarith
  have hT' : 0 < T := by linarith
  have hs : 1 / S ≤ 1 / 4 := (div_le_div_iff₀ hS' (by norm_num)).2 (by linarith)
  have ht : 2 / T ≤ 1 / 2 := (div_le_iff₀ hT').2 (by linarith)
  have ht' : 0 ≤ 2 / T := by positivity
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp he).1
    (show 0 ≤ 2 - 2 / T by linarith)
  have h₂ := mul_le_mul (show 1 / 2 ≤ 1 - 2 / T by linarith)
    (show 3 / 4 - d ≤ R - 1 / S by linarith) (by linarith) (by linarith)
  dsimp [normalizedHighPowerH]
  nlinarith only [h₁, h₂, mul_nonneg ht' ((abs_nonneg L).trans he)]

theorem normalizedHighPowerH_quarter {S T L R : ℝ} (hS : 4 ≤ S) (hT : 4 ≤ T)
    (hL : |L| ≤ 1 / 32) (hR : 7 / 8 ≤ R) : 1 / 4 ≤ normalizedHighPowerH T S L R := by
  have h := normalizedHighPowerH_lower hS hT hL
    (d := 1 / 8) (by linarith : 1 - 1 / 8 ≤ R) (by norm_num)
  linarith

/-- A common bound for the normalized H term on the high-scalar band. -/
theorem abs_normalizedHighPowerH_le {S T L R B : ℝ} (hS : 4 ≤ S) (hT : 4 ≤ T)
    (hL : |L| ≤ B) (hR : |R| ≤ B) : |normalizedHighPowerH T S L R| ≤ 3*B+1 := by
  have hs : 0 < S := by linarith
  have ht : 0 < T := by linarith
  have h₀ : 0 ≤ 2 / T := by positivity
  have h₁ : 2 / T ≤ 1 := (div_le_iff₀ ht).2 (by linarith)
  have hr : 0 ≤ 1 / S := by positivity
  have hr₁ : 1 / S ≤ 1 := (div_le_iff₀ hs).2 (by linarith)
  have hsub := abs_sub R (1/S)
  rw [abs_of_nonneg hr] at hsub
  have hleft := mul_le_mul (show 2-2/T ≤ 2 by linarith) hL (abs_nonneg L) (by norm_num)
  have hright := mul_le_mul (show 1-2/T ≤ 1 by linarith)
    (show |R-1/S| ≤ B+1 by linarith) (abs_nonneg _) zero_le_one
  rw [normalizedHighPowerH]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2-2/T),
    abs_of_nonneg (by linarith : 0 ≤ 1-2/T)]
  linarith

/-- The strict margin in the cylindrical neighborhood after the potential cutoff is chosen. -/
theorem highPowerReaction_near_cylinder {p D H G : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (hD : D ≤ p / 32) (hH : 1 / 4 ≤ H) (hG : G ≤ 1 / 32) :
    highPowerReaction p D H G ≤ -p / 8 := by
  have hG' := mul_le_mul_of_nonneg_left hG (show 0 ≤ p * (p+1) by positivity)
  have h₁ := mul_le_mul_of_nonneg_left hp₁ hp
  have h₂ := mul_le_mul_of_nonneg_left hH hp
  dsimp [highPowerReaction]
  nlinarith

/-- A uniform negative defect outside the cylindrical neighborhood absorbs the other terms
for an interval of powers independent of the center and of T. -/
theorem highPowerReaction_away_of_gap {p D H G η B : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (hB : 0 ≤ B) (hsmall : p * (3 * B + 1) ≤ η) (hD : D ≤ -η)
    (hH : |H| ≤ B) (hG : G ≤ B) : highPowerReaction p D H G ≤ -p := by
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp hH).1 hp
  have h₂ := mul_le_mul_of_nonneg_left hG (show 0 ≤ p * (p+1) by positivity)
  have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp₁ hp) hB
  dsimp [highPowerReaction]
  nlinarith

/-- One absolute bound for all powers in [0,1]. -/
theorem abs_highPowerReaction_le {p D H G B : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (hD : |D| ≤ B) (hH : |H| ≤ B) (hG : |G| ≤ B) :
    |highPowerReaction p D H G| ≤ 4 * B := by
  have hB := (abs_nonneg D).trans hD
  have hpG : p * (p+1) ≤ 2 := by nlinarith [mul_le_mul_of_nonneg_left hp₁ hp]
  have h₁ : |p*H| ≤ B := by
    rw [abs_mul, abs_of_nonneg hp]
    simpa using mul_le_mul hp₁ hH (abs_nonneg H) zero_le_one
  have h₂ : |p*(p+1)*G| ≤ 2*B := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ p*(p+1))]
    exact mul_le_mul hpG hG (abs_nonneg _) (by norm_num)
  dsimp [highPowerReaction]
  linarith [abs_add_le (D-p*H) (p*(p+1)*G), abs_sub D (p*H)]

end RicciFlow.VolumeDichotomy
