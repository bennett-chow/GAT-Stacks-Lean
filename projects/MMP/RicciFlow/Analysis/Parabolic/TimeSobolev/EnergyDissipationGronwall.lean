/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Basic
import DifferentialGeometry.Analysis.ODE.Gronwall.Integral

/-! # Physical energy and accumulated dissipation via integral Gronwall -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

theorem energy_and_dissipation_le_exp
    {T K : ℝ} (hT : 0 < T) (hK : 0 ≤ K)
    (E d Q : ℝ → ℝ) (hE : ContinuousOn E (Icc 0 T))
    (hd : Integrable d (timeMeasure T)) (hQ : Integrable Q (timeMeasure T))
    (hd0 : ∀ᵐ t ∂timeMeasure T, 0 ≤ d t)
    (hrate : ∀ᵐ t ∂timeMeasure T, Q t + 2 * d t ≤ K * E t)
    (hFTC : ∀ t ∈ Icc (0 : ℝ) T, E t - E 0 = ∫ r in (0 : ℝ)..t, Q r) :
    ∀ t ∈ Icc (0 : ℝ) T,
      E t + 2 * (∫ r in (0 : ℝ)..t, d r) ≤ E 0 * Real.exp (K * t)
 := by
  let F := fun t => E t + 2 * (∫ r in (0 : ℝ)..t, d r)
  have hdc : ContinuousOn (fun t => ∫ r in (0 : ℝ)..t, d r) (Icc 0 T) := by
    have hh := intervalIntegral.continuousOn_primitive_interval
      (show IntegrableOn d (uIcc 0 T) volume by
        rw [uIcc_of_le hT.le]
        exact hd)
    simpa only [uIcc_of_le hT.le] using hh
  have hFc : ContinuousOn F (Icc 0 T) := hE.add (continuousOn_const.mul hdc)
  have hEF (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : E t ≤ F t := by
    have hn := intervalIntegral.integral_nonneg_of_ae_restrict ht.1
      (ae_mono (Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl) hd0)
    dsimp only [F]
    linarith
  have hI (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      F t ≤ E 0 + K * ∫ r in (0 : ℝ)..t, F r := by
    have hz : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
    have hdI : IntervalIntegrable d volume 0 t :=
      (intervalIntegrable_iff').mpr (IntegrableOn.mono_set hd (uIcc_subset_Icc hz ht))
    have hQI : IntervalIntegrable Q volume 0 t :=
      (intervalIntegrable_iff').mpr (IntegrableOn.mono_set hQ (uIcc_subset_Icc hz ht))
    have hFI : IntervalIntegrable (fun r => K * F r) volume 0 t :=
      ContinuousOn.intervalIntegrable_of_Icc ht.1
        (continuousOn_const.mul (hFc.mono (Icc_subset_Icc le_rfl ht.2)))
    have hr : (fun r => Q r + 2 * d r) ≤ᵐ[volume.restrict (Icc 0 t)] (fun r => K * F r) := by
      filter_upwards [ae_mono (Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl) hrate,
        ae_restrict_mem measurableSet_Icc] with r hr hrt
      exact hr.trans (mul_le_mul_of_nonneg_left (hEF r ⟨hrt.1, hrt.2.trans ht.2⟩) hK)
    have hh := intervalIntegral.integral_mono_ae_restrict ht.1 (hQI.add (hdI.const_mul 2)) hFI hr
    rw [intervalIntegral.integral_add hQI (hdI.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hh
    have hf := hFTC t ht
    dsimp only [F] at *
    linarith
  exact DifferentialGeometry.Analysis.ODE.gronwall_integral_le hT.le hK hFc hI

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev
