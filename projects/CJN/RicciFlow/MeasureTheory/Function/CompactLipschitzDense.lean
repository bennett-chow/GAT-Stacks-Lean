/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Topology.MetricSpace.CompactLipschitzApproximation
import RicciFlow.MeasureTheory.Integral.ScalarL2Approximation
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! Actual scalar L2 approximation by compactly supported Lipschitz functions
on proper metric spaces with a regular finite Borel measure. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal CompactlySupported BoundedContinuousFunction
namespace MeasureTheory

/-- Compactly supported Lipschitz functions are dense in actual scalar L2 on
a proper metric space with a regular finite Borel measure. -/
theorem MemLp.exists_compact_lipschitz_integral_sq_sub_le
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] [Nonempty Y]
    [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y} [IsFiniteMeasure μ] [μ.Regular]
    {f : Y → ℝ} (hf : MemLp f 2 μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : Y →ᵇ ℝ) (L : ℝ≥0), LipschitzWith L (g : Y → ℝ) ∧
      HasCompactSupport (g : Y → ℝ) ∧ MemLp (g : Y → ℝ) 2 μ ∧
        (∫ y, (f y - g y) ^ 2 ∂μ) ≤ ε := by
  have hf' : MemLp f (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hf
  obtain ⟨v, hvc, hve, hvcont, hvmem⟩ :=
    hf'.exists_hasCompactSupport_integral_rpow_sub_le (by norm_num : (0 : ℝ) < 2)
      (show 0 < ε / 4 by positivity)
  have hv2 : MemLp v 2 μ := by simpa using hvmem
  have hve' : (∫ y, (f y - v y) ^ 2 ∂μ) ≤ ε / 4 := by
    simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs] using hve
  let η := Real.sqrt (ε / (4 * (μ.real univ + 1)))
  have hmass0 : 0 ≤ μ.real univ := measureReal_nonneg
  have hη : 0 < η := Real.sqrt_pos.mpr (div_pos hε (by positivity))
  have hηsq : η ^ 2 = ε / (4 * (μ.real univ + 1)) := Real.sq_sqrt (by positivity)
  let v' : C_c(Y, ℝ) := ⟨⟨v, hvcont⟩, hvc⟩
  obtain ⟨w, L, hw, hwc, hwe⟩ := Metric.exists_compact_lipschitz_approximation v' hη
  let w' : C_c(Y, ℝ) := ⟨⟨w, hw.continuous⟩, hwc⟩
  let g := w'.toBoundedContinuousFunction
  have hw2 : MemLp w 2 μ := hw.continuous.memLp_of_hasCompactSupport hwc
  have he : (∫ y, (v y - w y) ^ 2 ∂μ) ≤ ε / 4 := by
    have hp (y : Y) : (v y - w y) ^ 2 ≤ η ^ 2 := by
      apply sq_le_sq.mpr
      have hh : |w y - v y| ≤ η := hwe y
      simpa only [abs_sub_comm, abs_of_pos hη] using hh
    calc
      _ ≤ ∫ _y : Y, η ^ 2 ∂μ :=
        integral_mono (hv2.sub hw2).integrable_sq (integrable_const _) hp
      _ = μ.real univ * η ^ 2 := by rw [integral_const, smul_eq_mul]
      _ ≤ ε / 4 := by
        rw [hηsq]
        have hd : 0 < 4 * (μ.real univ + 1) := by positivity
        apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
        have heq : ε / (4 * (μ.real univ + 1)) * (4 * (μ.real univ + 1)) = ε :=
          div_mul_cancel₀ _ hd.ne'
        nlinarith [div_pos hε hd]
  refine ⟨g, L, hw, hwc, hw2, ?_⟩
  have hp (y : Y) : (f y - w y) ^ 2 ≤ 2 * (f y - v y) ^ 2 + 2 * (v y - w y) ^ 2 := by
    nlinarith [sq_nonneg (f y - v y - (v y - w y))]
  have hfv : Integrable (fun y => 2 * (f y - v y) ^ 2) μ :=
    (hf.sub hv2).integrable_sq.const_mul 2
  have hvw : Integrable (fun y => 2 * (v y - w y) ^ 2) μ :=
    (hv2.sub hw2).integrable_sq.const_mul 2
  have hb := integral_mono (hf.sub hw2).integrable_sq (hfv.add hvw) hp
  change (∫ y, (f y - w y) ^ 2 ∂μ) ≤
    ∫ y, 2 * (f y - v y) ^ 2 + 2 * (v y - w y) ^ 2 ∂μ at hb
  rw [integral_add hfv hvw, integral_const_mul, integral_const_mul] at hb
  exact hb.trans (by linarith)

end MeasureTheory
