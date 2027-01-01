/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.CutoffScalarProfile

/-! # Uniform bounds on the transition region of a potential cutoff -/
noncomputable section
open Set Filter
open scoped Topology
namespace RicciFlow.VolumeDichotomy

private theorem derivs_zero_of_locally_const {χ : ℝ → ℝ} {z c : ℝ}
    (he : χ =ᶠ[𝓝 z] fun _ => c) : deriv χ z = 0 ∧ deriv (deriv χ) z = 0 := by
  simpa only [deriv_const',deriv_const] using
    And.intro he.deriv.eq_of_nhds he.deriv.deriv.eq_of_nhds

/-- The cutoff heat residual and the change in its squared gradient both
vanish below level L. Above L they grow at most linearly in F, with one
constant independent of the cutoff level and the time-dependent intercept b. -/
theorem potentialCutoff_tail_bounds (χ : ℝ → ℝ) (a B C Q : ℝ)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hQ : 0 < Q) (hχ : ∀ z, χ z ∈ Icc 0 1)
    (hone : ∀ z ≤ 1, χ z = 1) (hzero : ∀ z ≥ 2, χ z = 0)
    (hd : ∀ z, |deriv χ z| ≤ C ∧ |deriv (deriv χ) z| ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (L F G b : ℝ), 1 ≤ L → 0 ≤ F → 0 ≤ G → G ≤ F/Q → |b| ≤ B →
      let z := F/L
      let U := a*F+b
      let E := -(2/Q)*U*deriv χ z/L -
        (2*a*deriv χ z/L + U*deriv (deriv χ) z/L^2)*G
      let D := ((a*χ z + U*deriv χ z/L)^2-a^2)*G
      |E| + |D| ≤ if L ≤ F then K*(1+F) else 0 := by
  let A := 2*|a| +B
  let J := 2*|a| *C+A*C
  let D := (|a| +A*C)^2+a^2
  let K := (2*A*C+J+D)/Q
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K,hK,?_⟩
  intro L F G b hL hF hG hG' hb z U E diff
  have hL' : 0 < L := by linarith
  by_cases hl : L ≤ F
  · simp only [hl,ite_true]
    by_cases hh : F ≤ 2*L
    · have hu : |U/L| ≤ A := by
        rw [abs_div,abs_of_pos hL',div_le_iff₀ hL']
        have h1 := abs_add_le (a*F) b
        rw [abs_mul,abs_of_nonneg hF] at h1
        have h2 := mul_le_mul_of_nonneg_left hh (abs_nonneg a)
        have h3 := mul_le_mul_of_nonneg_left hL hB
        dsimp [U,A]; nlinarith
      have hdz : |deriv χ z| ≤ C := (hd z).1
      have hddz : |deriv (deriv χ) z| ≤ C := (hd z).2
      have hUχ : |(U/L)*deriv χ z| ≤ A*C := by
        rw [abs_mul]; exact mul_le_mul hu hdz (abs_nonneg _) hA
      have hUχ' : |(U/L)*deriv (deriv χ) z/L| ≤ A*C := by
        rw [abs_div,abs_of_pos hL',abs_mul]
        exact (div_le_self (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hL).trans
          (mul_le_mul hu hddz (abs_nonneg _) hA)
      have hlin : |2*a*deriv χ z/L| ≤ 2*|a| *C := by
        rw [abs_div,abs_of_pos hL',abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
        exact (div_le_self (by positivity) hL).trans
          (mul_le_mul_of_nonneg_left hdz (by positivity))
      have hχb : |a*χ z| ≤ |a| := by
        rw [abs_mul,abs_of_nonneg (hχ z).1]
        simpa using mul_le_mul_of_nonneg_left (hχ z).2 (abs_nonneg a)
      have hsum := (abs_add_le (a*χ z) ((U/L)*deriv χ z)).trans (add_le_add hχb hUχ)
      have hsq : |(a*χ z+(U/L)*deriv χ z)^2-a^2| ≤ D := by
        apply (abs_sub _ _).trans
        simp only [abs_sq]
        dsimp only [D]
        apply add_le_add_left
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hsum 2
      have hsum' := (abs_add_le (2*a*deriv χ z/L) ((U/L)*deriv (deriv χ) z/L)).trans
        (add_le_add hlin hUχ')
      have hfirst := mul_le_mul_of_nonneg_left hUχ (show 0 ≤ 2/Q by positivity)
      have hsecond := mul_le_mul hsum' hG' hG hJ
      have hthird := mul_le_mul hsq hG' hG hD
      have he : |E| ≤ (2/Q)*(A*C)+J*(F/Q) := by
        rw [show E = -((2/Q)*((U/L)*deriv χ z)) -
          (2*a*deriv χ z/L+(U/L)*deriv (deriv χ) z/L)*G by dsimp [E]; ring]
        apply (abs_sub _ _).trans
        rw [abs_neg, abs_mul (2/Q), abs_of_nonneg (by positivity : 0 ≤ 2/Q),
          abs_mul _ G,abs_of_nonneg hG]
        exact add_le_add hfirst hsecond
      have he' : |diff| ≤ D*(F/Q) := by
        rw [show diff = ((a*χ z+(U/L)*deriv χ z)^2-a^2)*G by dsimp [diff]; ring,
          abs_mul,abs_of_nonneg hG]
        exact hthird
      apply (add_le_add he he').trans
      dsimp only [K]; field_simp
      nlinarith [mul_nonneg (mul_nonneg hA hC) hF]
    · have hz : 2 < z := (lt_div_iff₀ hL').2 (by linarith)
      obtain ⟨h₁,h₂⟩ := derivs_zero_of_locally_const
        ((lt_mem_nhds hz).mono fun w hw => hzero w (le_of_lt hw))
      simp only [E,diff,hzero _ hz.le,h₁,h₂,mul_zero,zero_div,zero_add,zero_mul,sub_self,
        add_zero, zero_pow (by decide : 2 ≠ 0),zero_sub,abs_zero,abs_mul,abs_neg,
        abs_of_nonneg (sq_nonneg a),abs_of_nonneg hG]
      calc
        a^2*G ≤ D*(F/Q) := mul_le_mul (by dsimp [D]; nlinarith [sq_nonneg (|a| +A*C)]) hG' hG hD
        _ ≤ K*(1+F) := by
          dsimp only [K]; field_simp
          nlinarith [mul_nonneg (mul_nonneg hA hC) hF,mul_nonneg hJ hF]
  · have hz : z < 1 := (div_lt_one hL').2 (lt_of_not_ge hl)
    obtain ⟨h₁,h₂⟩ := derivs_zero_of_locally_const
      ((gt_mem_nhds hz).mono fun w hw => hone w (le_of_lt hw))
    simp [E,diff,hl,h₁,h₂,hone _ hz.le]

end RicciFlow.VolumeDichotomy
