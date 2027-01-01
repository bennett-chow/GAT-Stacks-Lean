/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.RelaxedSlopeLipschitzMultiplier
import RicciFlow.MeasureTheory.Function.L2DominatedConvergence
import RicciFlow.Analysis.Sobolev.CompactCheegerRecovery

/-!
# Finite-energy cutoff approximation

Bounded Lipschitz multipliers vanishing pointwise with vanishing Lipschitz constants
have product energy tending to zero. On proper spaces, the actual expanding compact
cutoffs therefore approximate every finite-energy class in L2 and in difference
energy. No finite total measure or quadraticity is assumed.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

theorem cheegerEnergy_mulL2_tendsto_zero {μ : Measure X} (u : Lp ℝ 2 μ)
    (hu : cheegerEnergy μ u ≠ ∞) (ψ : ℕ → X →ᵇ ℝ) (K : ℕ → ℝ≥0)
    (hK : ∀ n, LipschitzWith (K n) (ψ n)) {C : ℝ≥0}
    (hC : ∀ n, ‖ψ n‖ ≤ C) (hKlim : Tendsto (fun n => (K n : ℝ)) atTop (𝓝 0))
    (hpoint : ∀ᵐ x ∂μ, Tendsto (fun n => ψ n x) atTop (𝓝 0)) :
    Tendsto (fun n => cheegerEnergy μ ((ψ n).mulL2 μ u)) atTop (𝓝 0) := by
  let G := minimalRelaxedSlope u hu
  have hG : IsRelaxedSlope μ u G := (minimalRelaxedSlope_spec u hu).1
  choose w R hR hw hrepr using fun n => hG.exists_lipschitz_mul (ψ n) (hK n)
  have he (n : ℕ) : w n = (ψ n).mulL2 μ u := by
    apply Lp.ext
    filter_upwards [hw n, BoundedContinuousFunction.coeFn_mulL2 (ψ n) μ u] with x hx hy
    exact hx.trans hy.symm
  have hslope (n : ℕ) (x : X) : (asymptoticLipschitz (ψ n) x).toReal ≤ K n := by
    simpa only [ENNReal.coe_toReal] using ENNReal.toReal_mono
      ENNReal.coe_ne_top (asymptoticLipschitz_le (hK n) x)
  have hRpoint : ∀ᵐ x ∂μ, Tendsto (fun n => R n x) atTop (𝓝 0) := by
    filter_upwards [hpoint, countable_iInter_mem.mpr hrepr] with x hx he'
    have hlip : Tendsto (fun n => (asymptoticLipschitz (ψ n) x).toReal)
        atTop (𝓝 (0 : ℝ)) :=
      squeeze_zero (fun n => ENNReal.toReal_nonneg) (fun n => hslope n x) hKlim
    have ht := (hx.abs.mul_const (G x)).add (hlip.mul_const |u x|)
    have ht' : Tendsto (fun n => |ψ n x| * G x +
        (asymptoticLipschitz (ψ n) x).toReal * |u x|) atTop (𝓝 0) := by
      simpa only [abs_zero, zero_mul, zero_add] using ht
    exact ht'.congr' (Eventually.of_forall fun n => (mem_iInter.mp he' n).symm)
  have hB : MemLp (fun x => (C : ℝ) * |G x| + |u x|) 2 μ :=
    ((Lp.memLp G).abs.const_mul (C : ℝ)).add (Lp.memLp u).abs
  have hbound : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, ‖R n x‖ ≤ (C : ℝ) * |G x| + |u x| := by
    filter_upwards [hKlim.eventually (gt_mem_nhds zero_lt_one)] with n hn
    filter_upwards [hrepr n] with x hx
    rw [hx]
    calc
      _ ≤ ‖|ψ n x| * G x‖ + ‖(asymptoticLipschitz (ψ n) x).toReal * |u x|‖ := norm_add_le _ _
      _ = |ψ n x| * |G x| + (asymptoticLipschitz (ψ n) x).toReal * |u x| := by
        simp only [norm_mul, Real.norm_eq_abs, abs_abs,
          abs_of_nonneg ENNReal.toReal_nonneg]
      _ ≤ (C : ℝ) * |G x| + 1 * |u x| :=
        add_le_add (mul_le_mul_of_nonneg_right ((ψ n).norm_coe_le_norm x |>.trans (hC n))
          (abs_nonneg _))
          (mul_le_mul_of_nonneg_right ((hslope n x).trans hn.le) (abs_nonneg _))
      _ = _ := by rw [one_mul]
  have hRlim := Lp.tendsto_zero_of_dominated R hB hbound hRpoint
  have hnorm : Tendsto (fun n => ‖R n‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa only [norm_zero, zero_pow (by decide : 2 ≠ 0)] using hRlim.norm.pow 2
  have hupper : Tendsto (fun n => (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (‖R n‖ ^ 2))
      atTop (𝓝 0) := by
    have hh := ENNReal.Tendsto.const_mul
      ((ENNReal.continuous_ofReal.tendsto 0).comp hnorm)
      (a := (2 : ℝ≥0∞)⁻¹) (Or.inr (by norm_num))
    simpa only [Function.comp_def, ENNReal.ofReal_zero, mul_zero] using hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun n => bot_le) (fun n => ?_)
  rw [← he n]
  exact (hR n).cheegerEnergy_le

end MeasureTheory

namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]

theorem exists_compact_finiteEnergy_approximation (o : X) {μ : Measure X}
    (u : Lp ℝ 2 μ) (hu : cheegerEnergy μ u ≠ ∞) :
    ∃ (f : ℕ → X → ℝ) (_ : ∀ n, HasCompactSupport (f n)) (hf : ∀ n, MemLp (f n) 2 μ),
      (∀ n, cheegerEnergy μ ((hf n).toLp (f n)) ≠ ∞) ∧
      Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 u) ∧
      Tendsto (fun n => cheegerEnergy μ ((hf n).toLp (f n) - u)) atTop (𝓝 0) := by
  obtain ⟨χ, hχLip, hχc, hχ01, hχone⟩ := Metric.exists_compact_lipschitz_cutoff_sequence o
  have hχlim : ∀ᵐ x ∂μ, Tendsto (fun n => χ n x) atTop (𝓝 1) := by
    apply Eventually.of_forall
    intro x
    apply tendsto_const_nhds.congr'
    obtain ⟨N, hN⟩ := exists_nat_ge (dist x o)
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (hχone n x (hN.trans (by exact_mod_cast hn))).symm
  let ψ : ℕ → X →ᵇ ℝ := fun n => χ n - 1
  have hψLip (n : ℕ) : LipschitzWith ((n + 1 : ℝ≥0)⁻¹) (ψ n) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      simpa only [ψ, BoundedContinuousFunction.sub_apply,
      BoundedContinuousFunction.coe_one,
        Pi.one_apply, dist_sub_right] using (hχLip n).dist_le_mul x y
  have hψnorm (n : ℕ) : ‖ψ n‖ ≤ (1 : ℝ≥0) := by
    apply (BoundedContinuousFunction.norm_le (by norm_num)).mpr
    intro x
    change |χ n x - 1| ≤ 1
    exact abs_le.mpr ⟨by linarith [(hχ01 n x).1], by linarith [(hχ01 n x).2]⟩
  have hKlim : Tendsto (fun n : ℕ => (((n + 1 : ℝ≥0)⁻¹) : ℝ)) atTop (𝓝 0) := by
    simpa only [NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, one_div]
      using (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
  have hψlim : ∀ᵐ x ∂μ, Tendsto (fun n => ψ n x) atTop (𝓝 0) := by
    filter_upwards [hχlim] with x hx
    simpa only [ψ, BoundedContinuousFunction.sub_apply,
      BoundedContinuousFunction.coe_one,
      Pi.one_apply, sub_self] using hx.sub_const 1
  have henergy := cheegerEnergy_mulL2_tendsto_zero u hu ψ
    (fun n => (n + 1 : ℝ≥0)⁻¹) hψLip hψnorm hKlim hψlim
  let f (n : ℕ) (x : X) := χ n x * u x
  have hf (n : ℕ) : MemLp (f n) 2 μ := ((χ n).memLp_top).mul (Lp.memLp u)
  have he (n : ℕ) : (hf n).toLp (f n) = (χ n).mulL2 μ u := by
    apply Lp.ext
    exact (hf n).coeFn_toLp.trans (BoundedContinuousFunction.coeFn_mulL2 (χ n) μ u).symm
  have hdiff (n : ℕ) : (ψ n).mulL2 μ u = (χ n).mulL2 μ u - u := by
    apply Lp.ext
    filter_upwards [BoundedContinuousFunction.coeFn_mulL2 (ψ n) μ u,
      BoundedContinuousFunction.coeFn_mulL2 (χ n) μ u,
      Lp.coeFn_sub ((χ n).mulL2 μ u) u] with x hx hy hz
    rw [hx, hz, Pi.sub_apply, hy]
    change (χ n x - 1) * u x = χ n x * u x - u x
    ring
  refine ⟨f, fun n => (hχc n).mul_right, hf, ?_, ?_, ?_⟩
  · intro n
    apply cheegerEnergy_lipschitz_mul_ne_top u _ hu (χ n) (hχLip n)
    exact (hf n).coeFn_toLp
  · simpa only [he] using BoundedContinuousFunction.tendsto_mulL2_of_pointwise_one χ hχ01 hχlim u
  · simpa only [he, hdiff] using henergy

end MeasureTheory
