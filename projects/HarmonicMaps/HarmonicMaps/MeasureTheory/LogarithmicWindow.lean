/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.MonotoneDecrements
import HarmonicMaps.MeasureTheory.LogarithmicMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# A logarithmic window estimate from monotone decrements

A two-step geometric-shell estimate yields a factor
two relative to the sharp sliding-window constant. This finite fixed factor
is sufficient for the annular absorption route. No measurability of the scalar
integrand is assumed: the nonnegative lower integral is bounded directly.
-/

open Set MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace MeasureTheory

private theorem antitone_tsum_two_step_drop_le
    {f : ℕ → ℝ} (hf : Antitone f) {b : ℝ} (hb : ∀ j, b ≤ f j) :
    (∑' j, ENNReal.ofReal (f j - f (j + 2))) ≤
      2 * ENNReal.ofReal (f 0 - b) := by
  have hfirst : (∑' j, ENNReal.ofReal (f j - f (j + 1))) ≤
      ENNReal.ofReal (f 0 - b) := by
    simpa only [ite_true, max_eq_left (sub_nonneg.mpr (hb 0))] using
      hf.tsum_selected_sub_succ_le (fun _ => True) b (fun j _ => hb (j + 1))
  have hg : Antitone (fun j => f (j + 1)) := fun i j hij => hf (Nat.add_le_add_right hij 1)
  have hsecond : (∑' j, ENNReal.ofReal (f (j + 1) - f (j + 2))) ≤
      ENNReal.ofReal (f 0 - b) := by
    have hh := hg.tsum_selected_sub_succ_le (fun _ => True) b
      (fun j _ => hb (j + 1 + 1))
    simp only [ite_true, Nat.add_assoc, max_eq_left (sub_nonneg.mpr (hb 1)),
      zero_add] at hh
    exact hh.trans (ENNReal.ofReal_le_ofReal (sub_le_sub_right (hf (by omega : 0 ≤ 1)) b))
  have hsplit (j : ℕ) : ENNReal.ofReal (f j - f (j + 2)) =
      ENNReal.ofReal (f j - f (j + 1)) +
        ENNReal.ofReal (f (j + 1) - f (j + 2)) := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr (hf (by omega)))
      (sub_nonneg.mpr (hf (by omega)))]
    congr 1
    ring
  simp_rw [hsplit]
  rw [ENNReal.tsum_add]
  simpa only [two_mul] using add_le_add hfirst hsecond

/-- For a monotone energy profile, a fixed multiplicative window has finite
logarithmic integral, uniformly in its lower endpoint. The estimate uses a
factor two and retains the actual upper endpoint f(U*R). -/
theorem lintegral_monotone_window_invDensity_le
    {f : ℝ → ℝ} {R U L T : ℝ}
    (hR : 0 < R) (hL : 0 < L) (hLU : L < U) (hUT : U * R ≤ T)
    (hf : MonotoneOn f (Icc 0 T)) :
    (∫⁻ r in Ioc 0 R, ENNReal.ofReal (f (U * r) - f (L * r))
      ∂(volume.withDensity (fun r : ℝ => ENNReal.ofReal r⁻¹))) ≤
        ENNReal.ofReal (2 * Real.log (U / L)) *
          ENNReal.ofReal (f (U * R) - f 0) := by
  let q := L / U
  let ρ := fun j : ℕ => R * q ^ j
  let ν : Measure ℝ := volume.withDensity (fun r : ℝ => ENNReal.ofReal r⁻¹)
  let g := fun j : ℕ => f (U * ρ j)
  have hU : 0 < U := hL.trans hLU
  have hq : 0 < q := div_pos hL hU
  have hq1 : q < 1 := (div_lt_one hU).mpr hLU
  have hρ (j : ℕ) : 0 < ρ j := mul_pos hR (pow_pos hq j)
  have hρR (j : ℕ) : ρ j ≤ R := by
    calc
      ρ j ≤ R * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hq.le hq1.le) hR.le
      _ = R := mul_one R
  have hpoint (j : ℕ) : U * ρ j ∈ Icc 0 T :=
    ⟨(mul_pos hU (hρ j)).le,
      (mul_le_mul_of_nonneg_left (hρR j) hU.le).trans hUT⟩
  have hT : 0 ≤ T := (mul_pos hU hR).le.trans hUT
  have hg : Antitone g := by
    intro i j hij
    apply hf (hpoint j) (hpoint i)
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq.le hq1.le hij) hR.le) hU.le
  have hb (j : ℕ) : f 0 ≤ g j := hf ⟨le_rfl, hT⟩ (hpoint j) (hpoint j).1
  have hstep (j : ℕ) : ρ (j + 1) = q * ρ j := by
    dsimp only [ρ]
    rw [pow_succ]
    ring
  have hρle (j : ℕ) : ρ (j + 1) ≤ ρ j := by
    rw [hstep]
    exact mul_le_of_le_one_left (hρ j).le hq1.le
  have hcover : Ioc 0 R ⊆ ⋃ j : ℕ, Ioc (ρ (j + 1)) (ρ j) := by
    intro r hr
    obtain ⟨j, hjlo, hjhi⟩ := exists_nat_pow_near_of_lt_one
      (div_pos hr.1 hR) ((div_le_one hR).mpr hr.2) hq hq1
    refine mem_iUnion.mpr ⟨j, ?_, ?_⟩
    · simpa only [ρ, mul_comm] using (lt_div_iff₀ hR).mp hjlo
    · simpa only [ρ, mul_comm] using (div_le_iff₀ hR).mp hjhi
  have hmass (j : ℕ) : ν (Ioc (ρ (j + 1)) (ρ j)) =
      ENNReal.ofReal (Real.log (U / L)) := by
    dsimp only [ν]
    rw [volume_withDensity_inv_Ioc (hρ (j + 1)) (hρle j), hstep]
    congr 2
    dsimp only [q]
    field_simp [(hρ j).ne', hU.ne', hL.ne']
  have hterm (j : ℕ) :
      (∫⁻ r in Ioc (ρ (j + 1)) (ρ j),
        ENNReal.ofReal (f (U * r) - f (L * r)) ∂ν) ≤
        ENNReal.ofReal (Real.log (U / L)) * ENNReal.ofReal (g j - g (j + 2)) := by
    calc
      _ ≤ ∫⁻ _r in Ioc (ρ (j + 1)) (ρ j),
          ENNReal.ofReal (g j - g (j + 2)) ∂ν := by
        apply setLIntegral_mono' measurableSet_Ioc
        intro r hr
        have hr0 : 0 < r := (hρ (j + 1)).trans hr.1
        have hrR : r ≤ R := hr.2.trans (hρR j)
        have hUr : U * r ∈ Icc 0 T :=
          ⟨(mul_pos hU hr0).le, (mul_le_mul_of_nonneg_left hrR hU.le).trans hUT⟩
        have hLr : L * r ∈ Icc 0 T :=
          ⟨(mul_pos hL hr0).le,
            (mul_le_mul_of_nonneg_right hLU.le hr0.le).trans hUr.2⟩
        have heq : U * ρ (j + 2) = L * ρ (j + 1) := by
          rw [show j + 2 = (j + 1) + 1 by omega, hstep]
          dsimp only [q]
          field_simp
        have hlo := hf (hpoint (j + 2)) hLr
          (by rw [heq]; exact mul_le_mul_of_nonneg_left hr.1.le hL.le)
        have hhi := hf hUr (hpoint j) (mul_le_mul_of_nonneg_left hr.2 hU.le)
        exact ENNReal.ofReal_le_ofReal (sub_le_sub hhi hlo)
      _ = _ := by rw [setLIntegral_const, hmass]; exact mul_comm _ _
  have hseries := antitone_tsum_two_step_drop_le hg hb
  calc
    _ ≤ ∫⁻ r in ⋃ j : ℕ, Ioc (ρ (j + 1)) (ρ j),
        ENNReal.ofReal (f (U * r) - f (L * r)) ∂ν := lintegral_mono_set hcover
    _ ≤ ∑' j : ℕ, ∫⁻ r in Ioc (ρ (j + 1)) (ρ j),
        ENNReal.ofReal (f (U * r) - f (L * r)) ∂ν :=
      lintegral_iUnion_le _ _
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (Real.log (U / L)) *
        ENNReal.ofReal (g j - g (j + 2)) := ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (Real.log (U / L)) *
        ∑' j : ℕ, ENNReal.ofReal (g j - g (j + 2)) := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (Real.log (U / L)) *
        (2 * ENNReal.ofReal (g 0 - f 0)) := mul_le_mul' le_rfl hseries
    _ = _ := by
      simp only [g, ρ, pow_zero, mul_one]
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num only [ENNReal.ofReal_ofNat]
      ac_rfl

end MeasureTheory
end
