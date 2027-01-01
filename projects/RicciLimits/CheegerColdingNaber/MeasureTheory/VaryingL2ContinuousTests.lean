/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.VaryingL2NormConvergence

/-! Continuous scalar testing of genuine mean-square realization convergence. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace MeasureTheory

/-- Mean-square realization convergence passes every continuous ambient
scalar test to the same actual limit class. These are function pairings,
not pairings of gradients or a claim of limit harmonicity. -/
theorem tendsto_integral_mul_continuous_of_mean_square_realization
    {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)] (μs : ∀ i, ProbabilityMeasure (X i))
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : ∀ i, X i → Z) (he : ∀ i, AEMeasurable (e i) (μs i : Measure (X i)))
    (j : Y → Z) (hj : AEMeasurable j μ) (ν : ProbabilityMeasure Z)
    (hmap : μ.map j = (ν : Measure Z))
    (hν : Tendsto (fun i => (μs i).map (e i)) atTop (𝓝 ν))
    (F : ℕ → Z → ℝ) (hF : ∀ m, Continuous (F m))
    (a : ℕ → Lp ℝ 2 μ) (f : Lp ℝ 2 μ)
    (hFa : ∀ m, a m =ᵐ[μ] fun y => F m (j y)) (ha : Tendsto a atTop (𝓝 f))
    (u : ∀ i, Lp ℝ 2 (μs i : Measure (X i)))
    (herr : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ i in atTop,
      (∫⁻ x, ‖u i x - F m (e i x)‖ₑ ^ 2 ∂(μs i : Measure (X i))) ≤ ENNReal.ofReal ε)
    (H : Z → ℝ) (hH : Continuous H) :
    Tendsto (fun i => ∫ x, u i x * H (e i x) ∂(μs i : Measure (X i)))
      atTop (𝓝 (∫ y, f y * H (j y) ∂μ)) := by
  let HB : Z →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨H, hH⟩
  have hm (i : ℕ) : MemLp (fun x => H (e i x)) 2 (μs i : Measure (X i)) :=
    MemLp.of_bound (hH.measurable.comp_aemeasurable (he i)).aestronglyMeasurable
      ‖HB‖ (Eventually.of_forall fun x => HB.norm_coe_le_norm (e i x))
  have hlim : MemLp (fun y => H (j y)) 2 μ := by
    have hh : MemLp H 2 (μ.map j) := by
      rw [hmap]
      exact ContinuousMap.memLp _ ℝ ⟨H, hH⟩
    exact hh.comp_of_map hj
  let v (i : ℕ) : Lp ℝ 2 (μs i : Measure (X i)) := (hm i).toLp _
  let w : Lp ℝ 2 μ := hlim.toLp _
  have hv (i : ℕ) : v i =ᵐ[(μs i : Measure (X i))] fun x => H (e i x) :=
    (hm i).coeFn_toLp
  have hw : w =ᵐ[μ] fun y => H (j y) := hlim.coeFn_toLp
  have hvnorm : Tendsto (fun i => ‖v i‖) atTop (𝓝 ‖w‖) := by
    apply tendsto_norm_of_mean_square_realization μs μ e he j hj ν hmap hν
      (fun _ => H) (fun _ => hH) (fun _ => w) w (fun _ => hw) tendsto_const_nhds v
    intro ε _
    apply Eventually.of_forall
    intro m
    apply Eventually.of_forall
    intro i
    have hz : (∫⁻ x, ‖v i x - H (e i x)‖ₑ ^ 2 ∂(μs i : Measure (X i))) = 0 := by
      apply lintegral_eq_zero_of_ae_eq_zero
      filter_upwards [hv i] with x hx
      simp only [hx, sub_self, enorm_zero, zero_pow (by norm_num : 2 ≠ 0), Pi.zero_apply]
    rw [hz]
    exact bot_le
  have hunorm := tendsto_norm_of_mean_square_realization μs μ e he j hj ν hmap hν
    F hF a f hFa ha u herr
  have hsum : Tendsto (fun i => ‖u i + v i‖) atTop (𝓝 ‖f + w‖) := by
    refine tendsto_norm_of_mean_square_realization μs μ e he j hj ν hmap hν
      (fun m z => F m z + H z) (fun m => (hF m).add hH)
      (fun m => a m + w) (f + w) ?_ (ha.add_const w) (fun i => u i + v i) ?_
    · intro m
      filter_upwards [Lp.coeFn_add (a m) w, hFa m, hw] with y hy h1 h2
      simpa only [Pi.add_apply, h1, h2] using hy
    · intro ε hε
      filter_upwards [herr ε hε] with m hmerr
      filter_upwards [hmerr] with i hi
      convert hi using 1
      apply lintegral_congr_ae
      filter_upwards [Lp.coeFn_add (u i) (v i), hv i] with x hx h2
      rw [hx]
      simp only [Pi.add_apply, h2, add_sub_add_right_eq_sub]
  have hinner : Tendsto (fun i => inner ℝ (u i) (v i)) atTop (𝓝 (inner ℝ f w)) := by
    have hpoly := (((hsum.pow 2).sub (hunorm.pow 2)).sub (hvnorm.pow 2)).div_const 2
    simpa only [pow_two,
      ← real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]
      using hpoly
  have hi (i : ℕ) : inner ℝ (u i) (v i) =
      ∫ x, u i x * H (e i x) ∂(μs i : Measure (X i)) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv i] with x hx
    simp only [hx, RCLike.inner_apply, conj_trivial, mul_comm]
  have ht : inner ℝ f w = ∫ y, f y * H (j y) ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hw] with y hy
    simp only [hy, RCLike.inner_apply, conj_trivial, mul_comm]
  simpa only [hi, ht] using hinner
end MeasureTheory
