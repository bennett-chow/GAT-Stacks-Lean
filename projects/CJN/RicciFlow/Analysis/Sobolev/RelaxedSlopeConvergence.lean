/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.MinimalRelaxedSlope
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# Strong convergence of canonical relaxed slopes

Strong scalar convergence and convergence of the actual relaxed-slope norms to
limit Cheeger energy force strong slope convergence. Hilbert weak compactness,
closure of the actual relation and uniqueness of the energy-attaining slope
identify every subsequential limit. Quadraticity of the energy is not assumed.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ENNReal NNReal BoundedContinuousFunction RealInnerProductSpace
namespace MeasureTheory
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Actual relaxed slopes whose squared norms recover the limit energy converge
strongly to the canonical minimal slope. No quadraticity of energy is needed. -/
theorem tendsto_relaxedSlope_of_energy_convergence {μ : Measure X}
    (v G : ℕ → Lp ℝ 2 μ) (hG : ∀ n, IsRelaxedSlope μ (v n) (G n))
    (u : Lp ℝ 2 μ) (hu : cheegerEnergy μ u ≠ ∞)
    (hlim : Tendsto v atTop (𝓝 u))
    (hE : Tendsto (fun n => (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (‖G n‖ ^ 2))
      atTop (𝓝 (cheegerEnergy μ u))) :
    Tendsto G atTop (𝓝 (minimalRelaxedSlope u hu)) := by
  have hnormlim : Tendsto (fun n => ‖G n‖ ^ 2) atTop
      (𝓝 (2 * (cheegerEnergy μ u).toReal)) := by
    have hh := ((ENNReal.tendsto_toReal hu).comp hE).const_mul 2
    simpa only [Function.comp_def, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (sq_nonneg _),
      ← mul_assoc, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_mul] using hh
  obtain ⟨B, hB⟩ := hnormlim.cauchySeq.isBounded_range.exists_norm_le
  have hbound (n : ℕ) : ‖G n‖ ≤ B + 1 := by
    have hb := hB _ (mem_range_self n)
    rw [Real.norm_of_nonneg (sq_nonneg _)] at hb
    nlinarith [sq_nonneg (‖G n‖ - 1 / 2)]
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨σ, W, hσ, _hWbound, hweak⟩ :=
    DifferentialGeometry.Analysis.InnerProductSpace.exists_weak_subsequence_of_norm_bounded
      (fun n => G (ns n)) (fun n => hbound (ns n))
  have hvlim : Tendsto (fun n => v (ns (σ n))) atTop (𝓝 u) :=
    (hlim.comp hns).comp hσ.tendsto_atTop
  have hrel : IsRelaxedSlope μ u W :=
    (convex_relaxedSlopePairs μ).mem_of_strong_weak_limit (isClosed_relaxedSlopePairs μ)
      (fun n => hG (ns (σ n))) hvlim hweak
  have hnlim := (hnormlim.comp hns).comp hσ.tendsto_atTop
  have hWnorm : ‖W‖ ^ 2 ≤ 2 * (cheegerEnergy μ u).toReal :=
    InnerProductSpace.norm_sq_le_of_weak_limit hweak hnlim
  have he : cheegerEnergy μ u = (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (‖W‖ ^ 2) := by
    apply le_antisymm hrel.cheegerEnergy_le
    calc
      _ ≤ (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (2 * (cheegerEnergy μ u).toReal) := by
        gcongr
      _ = cheegerEnergy μ u := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
          ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul,
          ENNReal.ofReal_toReal hu]
  have hnW : ‖W‖ ^ 2 = 2 * (cheegerEnergy μ u).toReal := by
    have ht := congrArg ENNReal.toReal he
    simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal (sq_nonneg _)] at ht
    linarith
  have hWlim : Tendsto (fun n => G (ns (σ n))) atTop (𝓝 W) := by
    apply InnerProductSpace.tendsto_of_weak_of_norm_sq hweak
    rw [hnW]
    exact hnlim
  have hWeq : W = minimalRelaxedSlope u hu :=
    hrel.eq_of_energy_eq (minimalRelaxedSlope_spec u hu).1 he
      (minimalRelaxedSlope_spec u hu).2
  exact ⟨σ, by simpa only [hWeq] using hWlim⟩

/-- Strong scalar convergence with exact convergence of finite Cheeger energies
forces strong convergence of the actual canonical minimal slopes. -/
theorem tendsto_minimalRelaxedSlope_of_energy_convergence {μ : Measure X}
    (v : ℕ → Lp ℝ 2 μ) (hv : ∀ n, cheegerEnergy μ (v n) ≠ ∞)
    (u : Lp ℝ 2 μ) (hu : cheegerEnergy μ u ≠ ∞)
    (hlim : Tendsto v atTop (𝓝 u))
    (hE : Tendsto (fun n => cheegerEnergy μ (v n)) atTop (𝓝 (cheegerEnergy μ u))) :
    Tendsto (fun n => minimalRelaxedSlope (v n) (hv n))
      atTop (𝓝 (minimalRelaxedSlope u hu)) := by
  apply tendsto_relaxedSlope_of_energy_convergence v _
    (fun n => (minimalRelaxedSlope_spec (v n) (hv n)).1) u hu hlim
  simpa only [← (minimalRelaxedSlope_spec _ _).2] using hE

end MeasureTheory
