/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.RelaxedSlopeRelation
import RicciFlow.Analysis.FunctionalAnalysis.HilbertMixedClosure
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.InnerProductSpace.HilbertWeakSequence

/-!
# Strong slope recovery and the unique energy-attaining relaxed slope

Bounded Lipschitz Cheeger recovery yields a bounded sequence of actual L2
slopes. Hilbert weak compactness and the closed convex relaxed-slope relation
give an energy-attaining limit. Equality of its norm upgrades the subsequence
to strong L2 convergence. The midpoint identity proves uniqueness.

This is norm-minimality in the actual relaxed-slope relation. Pointwise
minimality, locality, and singular-limit quadraticity are further results.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ENNReal NNReal BoundedContinuousFunction RealInnerProductSpace
namespace MeasureTheory
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

theorem exists_cheegerEnergy_slope_recovery {μ : Measure X} (u : Lp ℝ 2 μ)
    (hu : cheegerEnergy μ u ≠ ∞) :
    ∃ (f : ℕ → X →ᵇ ℝ) (K : ℕ → ℝ≥0) (_ : ∀ n, LipschitzWith (K n) (f n))
      (hf : ∀ n, MemLp (f n) 2 μ)
      (hs : ∀ n, MemLp (fun x => (asymptoticLipschitz (f n) x).toReal) 2 μ)
      (G : Lp ℝ 2 μ), IsRelaxedSlope μ u G ∧
      Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 u) ∧
      Tendsto (fun n => (hs n).toLp (fun x => (asymptoticLipschitz (f n) x).toReal))
        atTop (𝓝 G) ∧
      cheegerEnergy μ u = (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (‖G‖ ^ 2) := by
  obtain ⟨f, K, hK, hf, hlim, hE⟩ := exists_cheegerEnergy_recovery u hu
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hE.eventually (Iio_mem_nhds (lt_top_iff_ne_top.mpr hu)))
  have hfinite (n : ℕ) : lipschitzPreEnergy μ (f (n + N)) ≠ ∞ :=
    (hN (n + N) (Nat.le_add_left N n)).ne
  have hs (n : ℕ) : MemLp (fun x => (asymptoticLipschitz (f (n + N)) x).toReal) 2 μ :=
    (memLp_asymptoticLipschitz_toReal_iff (hK (n + N))).mpr (hfinite n)
  let V (n : ℕ) : Lp ℝ 2 μ := (hs n).toLp
    (fun x => (asymptoticLipschitz (f (n + N)) x).toReal)
  have hnormeq (n : ℕ) : ‖V n‖ ^ 2 = 2 * (lipschitzPreEnergy μ (f (n + N))).toReal := by
    have he := lipschitzPreEnergy_eq_half_norm_slope_toLp_sq (hK (n + N)) (hs n)
    have ht := congrArg ENNReal.toReal he
    simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal (sq_nonneg _)] at ht
    change _ = _ * ‖V n‖ ^ 2 at ht
    linarith
  have hnormlim : Tendsto (fun n => ‖V n‖ ^ 2) atTop
      (𝓝 (2 * (cheegerEnergy μ u).toReal)) := by
    simp_rw [hnormeq]
    exact ((ENNReal.tendsto_toReal hu).comp (hE.comp (tendsto_add_atTop_nat N))).const_mul 2
  obtain ⟨B, hB⟩ := hnormlim.cauchySeq.isBounded_range.exists_norm_le
  have hbound (n : ℕ) : ‖V n‖ ≤ B + 1 := by
    have hb := hB _ (mem_range_self n)
    rw [Real.norm_of_nonneg (sq_nonneg _)] at hb
    nlinarith [sq_nonneg (‖V n‖ - 1 / 2)]
  obtain ⟨σ, G, hσ, _hGbound, hweak⟩ :=
    DifferentialGeometry.Analysis.InnerProductSpace.exists_weak_subsequence_of_norm_bounded V hbound
  have hflim : Tendsto (fun n => (hf (σ n + N)).toLp (f (σ n + N))) atTop (𝓝 u) :=
    (hlim.comp (tendsto_add_atTop_nat N)).comp hσ.tendsto_atTop
  have hpair (n : ℕ) : ((hf (n + N)).toLp (f (n + N)), V n) ∈ boundedLipschitzSlopePairs μ := by
    refine ⟨f (n + N), K (n + N), hK (n + N), hf (n + N), rfl, ?_⟩
    filter_upwards [(hs n).coeFn_toLp] with x hx
    exact hx.symm.le
  have hrel : IsRelaxedSlope μ u G :=
    (convex_relaxedSlopePairs μ).mem_of_strong_weak_limit (isClosed_relaxedSlopePairs μ)
      (fun n => subset_closure (hpair (σ n))) hflim hweak
  have hGnorm : ‖G‖ ^ 2 ≤ 2 * (cheegerEnergy μ u).toReal :=
    InnerProductSpace.norm_sq_le_of_weak_limit hweak (hnormlim.comp hσ.tendsto_atTop)
  have he : cheegerEnergy μ u = (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (‖G‖ ^ 2) := by
    apply le_antisymm hrel.cheegerEnergy_le
    calc
      _ ≤ (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (2 * (cheegerEnergy μ u).toReal) := by
        gcongr
      _ = cheegerEnergy μ u := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
          ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul,
          ENNReal.ofReal_toReal hu]
  have hnG : ‖G‖ ^ 2 = 2 * (cheegerEnergy μ u).toReal := by
    have ht := congrArg ENNReal.toReal he
    simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal (sq_nonneg _)] at ht
    linarith
  have hVlim : Tendsto (fun n => V (σ n)) atTop (𝓝 G) := by
    apply InnerProductSpace.tendsto_of_weak_of_norm_sq hweak
    rw [hnG]
    exact hnormlim.comp hσ.tendsto_atTop
  exact ⟨fun n => f (σ n + N), fun n => K (σ n + N), fun n => hK (σ n + N),
    fun n => hf (σ n + N), fun n => hs (σ n), G, hrel, hflim, hVlim, he⟩

theorem exists_relaxedSlope_energy_eq {μ : Measure X} (u : Lp ℝ 2 μ)
    (hu : cheegerEnergy μ u ≠ ∞) :
    ∃ G : Lp ℝ 2 μ, IsRelaxedSlope μ u G ∧
      cheegerEnergy μ u = (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (‖G‖ ^ 2) := by
  obtain ⟨_f, _K, _hK, _hf, _hs, G, hG, _hu, _hlim, he⟩ :=
    exists_cheegerEnergy_slope_recovery u hu
  exact ⟨G, hG, he⟩

omit [OpensMeasurableSpace X] in
theorem IsRelaxedSlope.eq_of_energy_eq {μ : Measure X} {u G H : Lp ℝ 2 μ}
    (hG : IsRelaxedSlope μ u G) (hH : IsRelaxedSlope μ u H)
    (heG : cheegerEnergy μ u = (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (‖G‖ ^ 2))
    (heH : cheegerEnergy μ u = (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (‖H‖ ^ 2)) : G = H := by
  have hmid : IsRelaxedSlope μ u ((1 / 2 : ℝ) • (G + H)) := by
    have h := convex_relaxedSlopes μ u hG hH (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simpa only [mem_ofPred_eq, ← smul_add] using h
  have hb := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) hmid.cheegerEnergy_le
  have hGreal := congrArg ENNReal.toReal heG
  have hHreal := congrArg ENNReal.toReal heH
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (sq_nonneg _)] at hb hGreal hHreal
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hb
  have hp := parallelogram_law_with_norm ℝ G H
  have hd : ‖G - H‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖G - H‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (G - H)]))

theorem exists_unique_relaxedSlope_energy_eq {μ : Measure X} (u : Lp ℝ 2 μ)
    (hu : cheegerEnergy μ u ≠ ∞) :
    ∃! G : Lp ℝ 2 μ, IsRelaxedSlope μ u G ∧
      cheegerEnergy μ u = (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (‖G‖ ^ 2) := by
  obtain ⟨G, hG, he⟩ := exists_relaxedSlope_energy_eq u hu
  exact ⟨G, ⟨hG, he⟩, fun H hH => hH.1.eq_of_energy_eq hG hH.2 he⟩

end MeasureTheory
