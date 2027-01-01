/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.RelaxedSlopeStability
import RicciFlow.Analysis.Sobolev.RelaxedSlopeLevelSets
import RicciFlow.MeasureTheory.Function.L2ContractionConvergence
import RicciFlow.MeasureTheory.Function.L2DominatedConvergence

/-!
# Bounded approximation in finite Cheeger energy

Actual scalar truncations approximate every finite-energy class in L2 and in the
energy of the difference. Equality-set locality and dominated convergence control
the tail slope; canonical slopes also converge strongly. No quadraticity or finite
measure is assumed.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ENNReal NNReal
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [ProperSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X]

theorem exists_bounded_finiteEnergy_approximation {μ : Measure X}
    (u : Lp ℝ 2 μ) (hu : cheegerEnergy μ u ≠ ∞) :
    ∃ (w : ℕ → Lp ℝ 2 μ) (hw : ∀ n, cheegerEnergy μ (w n) ≠ ∞),
      (∀ n, ∀ᵐ x ∂μ, |w n x| ≤ (n : ℝ) + 1) ∧
      Tendsto w atTop (𝓝 u) ∧
      Tendsto (fun n => cheegerEnergy μ (w n - u)) atTop (𝓝 0) ∧
      Tendsto (fun n => minimalRelaxedSlope (w n) (hw n)) atTop
        (𝓝 (minimalRelaxedSlope u hu)) := by
  let ψ (n : ℕ) (t : ℝ) := max (-((n : ℝ) + 1)) (min ((n : ℝ) + 1) t)
  have hψ (n : ℕ) : LipschitzWith 1 (ψ n) :=
    (LipschitzWith.id.const_min ((n : ℝ) + 1)).const_max (-((n : ℝ) + 1))
  have h0 (n : ℕ) : ψ n 0 = 0 := by
    have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    simp only [ψ, min_eq_right hn, max_eq_right (neg_nonpos.mpr hn)]
  have hfix (n : ℕ) (t : ℝ) (ht : |t| ≤ (n : ℝ) + 1) : ψ n t = t := by
    have hb := abs_le.mp ht
    simp only [ψ, min_eq_right hb.2, max_eq_right hb.1]
  have hψlim (t : ℝ) : Tendsto (fun n => ψ n t) atTop (𝓝 t) := by
    apply tendsto_const_nhds.congr'
    obtain ⟨N, hN⟩ := exists_nat_ge |t|
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (hfix n t (hN.trans (by exact_mod_cast Nat.le_add_right_of_le hn))).symm
  let w (n : ℕ) := (hψ n).compLp (h0 n) u
  let G := minimalRelaxedSlope u hu
  have hG := (minimalRelaxedSlope_spec u hu).1
  have hwrel (n : ℕ) : IsRelaxedSlope μ (w n) G := by
    simpa only [NNReal.coe_one, one_smul] using hG.compLp (hψ n) (h0 n)
  have hw (n : ℕ) : cheegerEnergy μ (w n) ≠ ∞ := (hwrel n).cheegerEnergy_ne_top
  have hdrel (n : ℕ) : IsRelaxedSlope μ (w n - u) (G + G) := (hwrel n).sub hG
  have hd (n : ℕ) : cheegerEnergy μ (w n - u) ≠ ∞ := (hdrel n).cheegerEnergy_ne_top
  let D (n : ℕ) := minimalRelaxedSlope (w n - u) (hd n)
  have hDpoint : ∀ᵐ x ∂μ, Tendsto (fun n => D n x) atTop (𝓝 0) := by
    have hdata (n : ℕ) : ∀ᵐ x ∂μ,
        (w n - u) x = w n x - u x ∧ w n x = ψ n (u x) ∧
          ((w n - u) x = 0 → D n x = 0) := by
      filter_upwards [Lp.coeFn_sub (w n) u, (hψ n).coeFn_compLp (h0 n) u,
        minimalRelaxedSlope_eq_zero_on_level (w n - u) (hd n) 0] with x hx hy hz
      exact ⟨hx, hy, hz⟩
    filter_upwards [countable_iInter_mem.mpr hdata] with x hx
    apply tendsto_const_nhds.congr'
    obtain ⟨N, hN⟩ := exists_nat_ge |u x|
    filter_upwards [eventually_ge_atTop N] with n hn
    have hb : |u x| ≤ (n : ℝ) + 1 := by
      have hh : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hn' := mem_iInter.mp hx n
    have hz : (w n - u) x = 0 := by rw [hn'.1, hn'.2.1, hfix n (u x) hb, sub_self]
    exact (hn'.2.2 hz).symm
  have hDbound : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, ‖D n x‖ ≤ 2 * |G x| := by
    apply Eventually.of_forall
    intro n
    filter_upwards [(Lp.coeFn_le _ _).mpr (minimalRelaxedSlope_le (w n - u) (hd n) (hdrel n)),
      Lp.coeFn_add G G, (Lp.coeFn_nonneg _).mpr (minimalRelaxedSlope_nonneg (w n - u) (hd n))]
      with x hx hy hz
    rw [Real.norm_eq_abs, abs_of_nonneg hz]
    rw [hy, Pi.add_apply] at hx
    exact hx.trans (by linarith [le_abs_self (G x)])
  have hDlim := Lp.tendsto_zero_of_dominated D ((Lp.memLp G).abs.const_mul 2) hDbound hDpoint
  have hnorm : Tendsto (fun n => ‖D n‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa only [norm_zero, zero_pow (by decide : 2 ≠ 0)] using hDlim.norm.pow 2
  have henergy : Tendsto (fun n => cheegerEnergy μ (w n - u)) atTop (𝓝 0) := by
    have he (n : ℕ) := (minimalRelaxedSlope_spec (w n - u) (hd n)).2
    simp_rw [he]
    have hh := ENNReal.Tendsto.const_mul
      ((ENNReal.continuous_ofReal.tendsto 0).comp hnorm)
      (a := (2 : ℝ≥0∞)⁻¹) (Or.inr (by norm_num))
    simpa only [Function.comp_def, ENNReal.ofReal_zero, mul_zero] using hh
  refine ⟨w, hw, ?_, LipschitzWith.tendsto_compLp_of_pointwise_id ψ hψ h0 hψlim u,
    henergy, tendsto_minimalRelaxedSlope_of_energy_sub_tendsto_zero w u hw hu henergy⟩
  intro n
  filter_upwards [(hψ n).coeFn_compLp (h0 n) u] with x hx
  rw [show w n x = ψ n (u x) from hx]
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    (min_le_left _ _)⟩

end MeasureTheory
