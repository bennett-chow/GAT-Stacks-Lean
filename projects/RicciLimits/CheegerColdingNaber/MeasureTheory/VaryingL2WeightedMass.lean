/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.VaryingL2Pairings
import CheegerColdingNaber.MeasureTheory.L2BoundedMultiplier

/-! Weighted scalar second moments on the actual varying realization. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace MeasureTheory

/-- Strong mean-square realization convergence passes scalar squared mass
against every continuous ambient weight, on the original source measures. -/
theorem tendsto_integral_sq_mul_continuous_of_mean_square_realization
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
    Tendsto (fun i => ∫ x, (u i x) ^ 2 * H (e i x) ∂(μs i : Measure (X i)))
      atTop (𝓝 (∫ y, (f y) ^ 2 * H (j y) ∂μ)) := by
  let HB : Z →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨H, hH⟩
  let C : ℝ := ‖HB‖
  have hC : 0 ≤ C := norm_nonneg _
  have hbound (z : Z) : |H z| ≤ C := by
    have ht : ‖H z‖ ≤ C := HB.norm_coe_le_norm z
    simpa only [Real.norm_eq_abs] using ht
  have hlimTop : MemLp (fun y => H (j y)) ⊤ μ :=
    memLp_top_of_bound (hH.measurable.comp_aemeasurable hj).aestronglyMeasurable C
      (Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using hbound (j y))
  have hsourceTop (i : ℕ) : MemLp (fun x => H (e i x)) ⊤ (μs i : Measure (X i)) :=
    memLp_top_of_bound (hH.measurable.comp_aemeasurable (he i)).aestronglyMeasurable C
      (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hbound (e i x))
  have hbm (m : ℕ) : MemLp (fun y => H (j y) * a m y) 2 μ :=
    hlimTop.fun_mul (Lp.memLp (a m))
  have hgm : MemLp (fun y => H (j y) * f y) 2 μ := hlimTop.fun_mul (Lp.memLp f)
  have hwm (i : ℕ) : MemLp (fun x => H (e i x) * u i x) 2 (μs i : Measure (X i)) :=
    (hsourceTop i).fun_mul (Lp.memLp (u i))
  let b (m : ℕ) := (hbm m).toLp _
  let g := hgm.toLp _
  let w (i : ℕ) := (hwm i).toLp _
  have hb : Tendsto b atTop (𝓝 g) :=
    Lp.tendsto_bounded_mul hC (fun _ => hlimTop.aestronglyMeasurable)
      (fun _ => Eventually.of_forall fun y => hbound (j y))
      (Eventually.of_forall fun _ => tendsto_const_nhds) ha b g
      (fun m => (hbm m).coeFn_toLp) hgm.coeFn_toLp
  have hGb (m : ℕ) : b m =ᵐ[μ] fun y => H (j y) * F m (j y) := by
    filter_upwards [(hbm m).coeFn_toLp, hFa m] with y hy hfy
    simpa only [hfy] using hy
  have hwerr : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ i in atTop,
      (∫⁻ x, ‖w i x - H (e i x) * F m (e i x)‖ₑ ^ 2 ∂(μs i : Measure (X i))) ≤
        ENNReal.ofReal ε := by
    intro ε hε
    let δ := ε / (C ^ 2 + 1)
    have hδ : 0 < δ := by dsimp only [δ]; positivity
    filter_upwards [herr δ hδ] with m hm
    filter_upwards [hm] with i hi
    have hpoint : ∀ᵐ x ∂(μs i : Measure (X i)),
        ‖w i x - H (e i x) * F m (e i x)‖ₑ ^ 2 ≤
          ENNReal.ofReal (C ^ 2) * ‖u i x - F m (e i x)‖ₑ ^ 2 := by
      filter_upwards [(hwm i).coeFn_toLp] with x hx
      change w i x = H (e i x) * u i x at hx
      rw [hx, ← mul_sub, enorm_mul, mul_pow]
      apply mul_le_mul' _ le_rfl
      rw [ENNReal.ofReal_pow hC]
      apply pow_le_pow_left' _ 2
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (by simpa only [Real.norm_eq_abs] using hbound (e i x))
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal (C ^ 2) * ‖u i x - F m (e i x)‖ₑ ^ 2
          ∂(μs i : Measure (X i)) := lintegral_mono_ae hpoint
      _ = ENNReal.ofReal (C ^ 2) * ∫⁻ x, ‖u i x - F m (e i x)‖ₑ ^ 2
          ∂(μs i : Measure (X i)) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (C ^ 2) * ENNReal.ofReal δ := mul_le_mul' le_rfl hi
      _ = ENNReal.ofReal (C ^ 2 * δ) := (ENNReal.ofReal_mul (sq_nonneg C)).symm
      _ ≤ ENNReal.ofReal ε := by
        apply ENNReal.ofReal_le_ofReal
        dsimp only [δ]
        have hd : 0 < C ^ 2 + 1 := by positivity
        rw [← mul_div_assoc, div_le_iff₀ hd]
        nlinarith
  have hp := tendsto_inner_of_mean_square_realization μs μ e he j hj ν hmap hν
    F hF a f hFa ha u herr (fun m z => H z * F m z) (fun m => hH.mul (hF m))
    b g hGb hb w hwerr
  have hi (i : ℕ) : inner ℝ (u i) (w i) =
      ∫ x, (u i x) ^ 2 * H (e i x) ∂(μs i : Measure (X i)) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hwm i).coeFn_toLp] with x hx
    change w i x = H (e i x) * u i x at hx
    rw [hx]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have ht : inner ℝ f g = ∫ y, (f y) ^ 2 * H (j y) ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hgm.coeFn_toLp] with y hy
    change g y = H (j y) * f y at hy
    rw [hy]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  simpa only [hi, ht] using hp
end MeasureTheory
