/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.MeasureTheory.Function.CompactLipschitzDense
import RicciFlow.MeasureTheory.Function.BoundedL2Multiplier
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Lipschitz approximation of measurable L2 multipliers

On a proper metric space, a measurable weight in [0,1] can be approximated
by bounded Lipschitz weights in [0,1] acting on any fixed actual L2 class.
The proof uses the finite measure weighted by the squared L2 representative,
so the original measure need not have finite total mass or be locally finite.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [ProperSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X]

theorem exists_lipschitz_unitInterval_integral_sq_error_le
    {ν : Measure X} [IsFiniteMeasure ν] [ν.Regular]
    {θ : X → ℝ} (hθ : Measurable θ) (h01 : ∀ x, θ x ∈ Icc (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (χ : X →ᵇ ℝ) (L : ℝ≥0), LipschitzWith L χ ∧
      (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧ (∫ x, (χ x - θ x)^2 ∂ν) ≤ ε := by
  have hθ2 : MemLp θ 2 ν := MemLp.of_bound hθ.aestronglyMeasurable 1
    (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (h01 x).1]; exact (h01 x).2)
  obtain ⟨v, L, hL, _hvc, hv2, he⟩ := hθ2.exists_compact_lipschitz_integral_sq_sub_le hε
  let χ : X →ᵇ ℝ := (0 : X →ᵇ ℝ) ⊔ ((1 : X →ᵇ ℝ) ⊓ v)
  have hχ (x : X) : χ x = max 0 (min 1 (v x)) := rfl
  have hχ01 (x : X) : χ x ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hχ2 : MemLp χ 2 ν := MemLp.of_bound χ.continuous.aestronglyMeasurable 1
    (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hχ01 x).1]; exact (hχ01 x).2)
  refine ⟨χ, L, (hL.const_min 1).const_max 0, hχ01, ?_⟩
  apply le_trans (integral_mono (hχ2.sub hθ2).integrable_sq (hθ2.sub hv2).integrable_sq ?_) he
  intro x
  have hc : LipschitzWith 1 (fun y : ℝ => max 0 (min 1 y)) :=
    (LipschitzWith.id.const_min 1).const_max 0
  have ht : max 0 (min 1 (θ x)) = θ x := by
    rw [min_eq_right (h01 x).2, max_eq_right (h01 x).1]
  have hd := hc.dist_le_mul (v x) (θ x)
  simp only [NNReal.coe_one, one_mul, ht, Real.dist_eq] at hd
  exact (sq_le_sq.mpr hd).trans_eq (by change (v x - θ x)^2 = (θ x - v x)^2; ring)

theorem exists_lipschitz_weight_L2_approximation
    {μ : Measure X} (u : Lp ℝ 2 μ) {θ : X → ℝ}
    (hθ : Measurable θ) (h01 : ∀ x, θ x ∈ Icc (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (χ : X →ᵇ ℝ) (L : ℝ≥0), LipschitzWith L χ ∧
      (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      (∫ x, (χ x * u x - θ x * u x)^2 ∂μ) ≤ ε := by
  let ρ (x : X) : ℝ≥0∞ := (‖u x‖₊ : ℝ≥0∞)^2
  let ν := μ.withDensity ρ
  have hρ : AEMeasurable ρ μ := (Lp.memLp u).aestronglyMeasurable.enorm.pow_const 2
  have hρfin : (∫⁻ x, ρ x ∂μ) ≠ ∞ := by
    rw [(Lp.memLp u).lintegral_nnnorm_sq_eq_norm_toLp_sq]
    exact ENNReal.ofReal_ne_top
  let : IsFiniteMeasure ν := isFiniteMeasure_withDensity hρfin
  obtain ⟨χ, L, hL, hχ01, he⟩ :=
    exists_lipschitz_unitInterval_integral_sq_error_le (ν := ν) hθ h01 hε
  refine ⟨χ, L, hL, hχ01, ?_⟩
  have hid := integral_withDensity_eq_integral_toReal_smul₀ hρ
    (Eventually.of_forall fun x => by dsimp only [ρ]; finiteness)
    (fun x => (χ x - θ x)^2)
  have hid' : (∫ x, (χ x - θ x)^2 ∂ν) =
      ∫ x, (χ x * u x - θ x * u x)^2 ∂μ := by
    refine hid.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
    simp only [ρ, ENNReal.toReal_pow, ENNReal.coe_toReal, coe_nnnorm,
      Real.norm_eq_abs, sq_abs, smul_eq_mul]
    ring
  exact hid' ▸ he

omit [MetricSpace X] [ProperSpace X] [Nonempty X] [BorelSpace X] in
/-- Bounded measurable weights act on the actual scalar L2 class. -/
theorem MemLp.unitInterval_mul {μ : Measure X} {θ f : X → ℝ}
    (hf : MemLp f 2 μ) (hθ : Measurable θ) (h01 : ∀ x, θ x ∈ Icc (0 : ℝ) 1) :
    MemLp (fun x => θ x * f x) 2 μ := by
  have htop : MemLp θ ∞ μ := memLp_top_of_bound hθ.aestronglyMeasurable 1
    (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (h01 x).1]; exact (h01 x).2)
  exact htop.mul (r := 2) hf

theorem exists_lipschitz_weight_mulL2_tendsto
    {μ : Measure X} (u : Lp ℝ 2 μ) {θ : X → ℝ}
    (hθ : Measurable θ) (h01 : ∀ x, θ x ∈ Icc (0 : ℝ) 1) :
    ∃ (χ : ℕ → X →ᵇ ℝ) (L : ℕ → ℝ≥0), (∀ n, LipschitzWith (L n) (χ n)) ∧
      (∀ n x, χ n x ∈ Icc (0 : ℝ) 1) ∧
      Tendsto (fun n => (χ n).mulL2 μ u) atTop
        (𝓝 (((Lp.memLp u).unitInterval_mul hθ h01).toLp (fun x => θ x * u x))) := by
  have hex (n : ℕ) := exists_lipschitz_weight_L2_approximation u hθ h01
    (show 0 < 1 / (n + 1 : ℝ) by positivity)
  choose χ L hL hχ01 herr using hex
  let v := ((Lp.memLp u).unitInterval_mul hθ h01).toLp (fun x => θ x * u x)
  have he (n : ℕ) : ‖(χ n).mulL2 μ u - v‖ ^ 2 =
      ∫ x, (χ n x * u x - θ x * u x)^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub ((χ n).mulL2 μ u) v,
      (χ n).coeFn_mulL2 μ u, ((Lp.memLp u).unitInterval_mul hθ h01).coeFn_toLp]
      with x hx hy hz
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, hx]
    simp only [Pi.sub_apply, hy, show v x = θ x * u x from hz]
  have hn : Tendsto (fun n => ‖(χ n).mulL2 μ u - v‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    apply squeeze_zero (fun n => sq_nonneg _) (fun n => (he n).le.trans (herr n))
      tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨χ, L, hL, hχ01, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _),
    Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hn

end MeasureTheory
