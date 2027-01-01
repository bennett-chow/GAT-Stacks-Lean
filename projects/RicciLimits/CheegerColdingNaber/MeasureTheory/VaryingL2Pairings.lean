/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.VaryingL2ContinuousTests
import Mathlib.Analysis.InnerProductSpace.Continuous

/-! Pairings of two actual mean-square realization limits. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace MeasureTheory

/-- Two genuine mean-square realization convergences pass their scalar L2
pairing to the actual limit pair, with no gradient-pairing hypothesis. -/
theorem tendsto_inner_of_mean_square_realization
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
    (G : ℕ → Z → ℝ) (hG : ∀ m, Continuous (G m))
    (b : ℕ → Lp ℝ 2 μ) (g : Lp ℝ 2 μ)
    (hGb : ∀ m, b m =ᵐ[μ] fun y => G m (j y)) (hb : Tendsto b atTop (𝓝 g))
    (v : ∀ i, Lp ℝ 2 (μs i : Measure (X i)))
    (herrv : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ i in atTop,
      (∫⁻ x, ‖v i x - G m (e i x)‖ₑ ^ 2 ∂(μs i : Measure (X i))) ≤ ENNReal.ofReal ε) :
    Tendsto (fun i => inner ℝ (u i) (v i)) atTop (𝓝 (inner ℝ f g)) := by
  let GB (m : ℕ) : Z →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨G m, hG m⟩
  have hm (m i : ℕ) : MemLp (fun x => G m (e i x)) 2 (μs i : Measure (X i)) :=
    MemLp.of_bound ((hG m).measurable.comp_aemeasurable (he i)).aestronglyMeasurable
      ‖GB m‖ (Eventually.of_forall fun x => (GB m).norm_coe_le_norm (e i x))
  let B (m i : ℕ) : Lp ℝ 2 (μs i : Measure (X i)) := (hm m i).toLp _
  have hB (m i : ℕ) : B m i =ᵐ[(μs i : Measure (X i))] fun x => G m (e i x) :=
    (hm m i).coeFn_toLp
  have hfixed (m : ℕ) : Tendsto (fun i => inner ℝ (u i) (B m i))
      atTop (𝓝 (inner ℝ f (b m))) := by
    have ht := tendsto_integral_mul_continuous_of_mean_square_realization
      μs μ e he j hj ν hmap hν F hF a f hFa ha u herr (G m) (hG m)
    have hs (i : ℕ) : inner ℝ (u i) (B m i) =
        ∫ x, u i x * G m (e i x) ∂(μs i : Measure (X i)) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hB m i] with x hx
      simp only [hx, RCLike.inner_apply, conj_trivial, mul_comm]
    have hl : inner ℝ f (b m) = ∫ y, f y * G m (j y) ∂μ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hGb m] with y hy
      simp only [hy, RCLike.inner_apply, conj_trivial, mul_comm]
    simpa only [hs, hl] using ht
  have hunorm := tendsto_norm_of_mean_square_realization μs μ e he j hj ν hmap hν
    F hF a f hFa ha u herr
  let M : ℝ := ‖f‖ + 1
  have hM : 0 < M := by dsimp only [M]; positivity
  have hbound : ∀ᶠ i in atTop, ‖u i‖ ≤ M :=
    (hunorm.eventually (gt_mem_nhds (by dsimp only [M]; linarith))).mono fun _ hi => hi.le
  apply Filter.tendsto_of_double_approximation hfixed
    ((tendsto_const_nhds (x := f)).inner hb)
  intro ε hε
  let δ : ℝ := ε / (2 * M)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hprod : M * δ = ε / 2 := by dsimp only [δ]; field_simp
  filter_upwards [herrv (δ ^ 2) (by positivity)] with m hmerr
  filter_upwards [hmerr, hbound] with i hi hbi
  have heq : ENNReal.ofReal (‖v i - B m i‖ ^ 2) =
      ∫⁻ x, ‖v i x - G m (e i x)‖ₑ ^ 2 ∂(μs i : Measure (X i)) := by
    rw [Lp.ofReal_norm_sub_sq_eq_lintegral]
    apply lintegral_congr_ae
    filter_upwards [hB m i] with x hx
    rw [hx]
  have hsq : ‖v i - B m i‖ ^ 2 ≤ δ ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (heq.trans_le hi)
  have hnorm : ‖v i - B m i‖ ≤ δ := by nlinarith [norm_nonneg (v i - B m i)]
  calc
    dist (inner ℝ (u i) (v i)) (inner ℝ (u i) (B m i)) =
        |inner ℝ (u i) (v i - B m i)| := by rw [Real.dist_eq, inner_sub_right]
    _ ≤ ‖u i‖ * ‖v i - B m i‖ := abs_real_inner_le_norm _ _
    _ ≤ M * δ := mul_le_mul hbi hnorm (norm_nonneg _) hM.le
    _ = ε / 2 := hprod
    _ < ε := by linarith
end MeasureTheory
