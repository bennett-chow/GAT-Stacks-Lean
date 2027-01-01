/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.PositivePoleSpacetimeDefect

/-! # Paying for a potential cutoff with the centered second moment -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace RicciFlow.VolumeDichotomy

/-- Uniform tail estimate under a probability measure. Only the centered
coordinate has a prescribed second moment. The slope can depend on the row. -/
theorem affineMoment_cutoff_lintegral {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] (F U e : X → ℝ)
    {a b B K C L : ℝ} (ha : 0 < a) (hb : |b| ≤ B) (hK : 0 ≤ K) (hL : 1 ≤ L)
    (hF : ∀ x, 0 ≤ F x) (hU : ∀ x, U x = a * F x + b)
    (he : ∀ x, e x ≤ if L ≤ F x then K * (1 + F x) else 0)
    (hi : Integrable (fun x => (U x) ^ 2) ν) (hC : (∫ x, (U x) ^ 2 ∂ν) ≤ C) :
    (∫⁻ x, ENNReal.ofReal (e x) ∂ν) ≤ ENNReal.ofReal ((4*K/(L*a^2)) * (C+B^2)) := by
  let A := 4*K/(L*a^2)
  have hL' : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hbb : b^2 ≤ B^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb 2
  have hpoint (x : X) : e x ≤ A*((U x) ^ 2+B^2) := by
    apply (he x).trans
    by_cases hx : L ≤ F x
    · simp only [hx,ite_true]
      have hprod := mul_le_mul_of_nonneg_right hx (show 0 ≤ 1+F x by linarith [hF x])
      have hsq := mul_nonneg (hF x) (show 0 ≤ F x-1 by linarith)
      have hu := sq_nonneg (U x+b)
      have haF : (a*F x)^2 ≤ 2*((U x) ^ 2+B^2) := by
        rw [show a*F x = U x-b by linarith [hU x]]
        nlinarith
      have hbound : ((1+F x)*L)*a^2 ≤ 4*((U x) ^ 2+B^2) := by
        have h2 : (1+F x)*L ≤ 2*(F x)^2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg a)]
      dsimp only [A]
      rw [div_mul_eq_mul_div,le_div_iff₀ (mul_pos hL' (sq_pos_of_pos ha))]
      nlinarith [mul_le_mul_of_nonneg_left hbound hK]
    · simp only [hx,ite_false]; positivity
  let v (x : X) := A*((U x) ^ 2+B^2)
  have hv : Integrable v ν := (hi.add (integrable_const (B^2))).const_mul A
  have hv0 (x : X) : 0 ≤ v x := mul_nonneg hA (add_nonneg (sq_nonneg _) (sq_nonneg _))
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (v x) ∂ν := lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hpoint x)
    _ = ENNReal.ofReal (∫ x, v x ∂ν) := (ofReal_integral_eq_lintegral_ofReal hv
      (Eventually.of_forall hv0)).symm
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      simp only [v,integral_const_mul, integral_add hi (integrable_const _),integral_const,
        probReal_univ,one_smul]
      exact mul_le_mul_of_nonneg_left (add_le_add_left hC _) hA

end RicciFlow.VolumeDichotomy
