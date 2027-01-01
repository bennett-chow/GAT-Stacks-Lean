/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.SlowDiagonal
import CheegerColdingNaber.MeasureTheory.MeanSquareCompactness
import CheegerColdingNaber.MeasureTheory.L2Norm
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Diagonal energy recovery with explicit mean-square approximation on varying spaces. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace MeasureTheory

/-- Diagonalize actual uniform source recoveries of ambient continuous L2
approximants. Every source index is retained; double mean-square approximation
identifies the same limit class, and the upper energy bound passes to its limit. -/
theorem exists_diagonal_energy_recovery
    {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)] (μs : ∀ i, ProbabilityMeasure (X i))
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : ∀ i, X i → Z) (he : ∀ i, AEMeasurable (e i) (μs i : Measure (X i)))
    (j : Y → Z) (hj : AEMeasurable j μ) (ν : ProbabilityMeasure Z)
    (hmap : μ.map j = (ν : Measure Z))
    (hν : Tendsto (fun i => (μs i).map (e i)) atTop (𝓝 ν))
    (F : ℕ → Z → ℝ) (hF : ∀ n, Continuous (F n))
    (a : ℕ → Lp ℝ 2 μ) (f : Lp ℝ 2 μ)
    (hFa : ∀ n, a n =ᵐ[μ] fun y => F n (j y)) (ha : Tendsto a atTop (𝓝 f))
    (u : ℕ → ∀ i, X i → ℝ)
    (hu : ∀ n, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x, |u n i x - F n (e i x)| < ε)
    (energy : ℕ → ℕ → ℝ) (E : ℕ → ℝ) (E₀ : ℝ)
    (henergy : ∀ n, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, energy n i ≤ E n + ε)
    (hE : Tendsto E atTop (𝓝 E₀)) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, energy (k i) i ≤ E₀ + ε) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ i in atTop,
        (∫⁻ x, ‖u (k i) i x - F m (e i x)‖ₑ ^ 2 ∂(μs i : Measure (X i))) ≤
          ENNReal.ofReal ε := by
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp only [δ]; positivity
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let A (n m i : ℕ) := ∫ x, (F n (e i x) - F m (e i x)) ^ 2 ∂(μs i : Measure (X i))
  have hA (n m : ℕ) : Tendsto (A n m) atTop (𝓝 (‖a n - a m‖ ^ 2)) := by
    let H : Z →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
      ⟨fun z => (F n z - F m z) ^ 2, ((hF n).sub (hF m)).pow 2⟩
    have hsource (i : ℕ) : (∫ z, H z ∂((μs i).map (e i) : Measure Z)) = A n m i :=
      integral_map (he i) H.continuous.measurable.aestronglyMeasurable
    have htarget : (∫ z, H z ∂(ν : Measure Z)) = ‖a n - a m‖ ^ 2 := by
      rw [← hmap, integral_map hj H.continuous.measurable.aestronglyMeasurable,
        Lp.norm_sq_eq_integral_sq]
      apply integral_congr_ae
      filter_upwards [hFa n, hFa m, Lp.coeFn_sub (a n) (a m)] with x h1 h2 h3
      change (F n (j x) - F m (j x)) ^ 2 = (a n - a m) x ^ 2
      simp only [h3, Pi.sub_apply, h1, h2]
    simpa only [hsource, htarget] using
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν H
  let P (n i : ℕ) : Prop :=
    (∀ x, |u n i x - F n (e i x)| < δ n) ∧ energy n i ≤ E n + δ n ∧
      ∀ m ≤ n, A n m i ≤ ‖a n - a m‖ ^ 2 + δ n
  have hP (n : ℕ) : ∀ᶠ i in atTop, P n i := by
    have hp : ∀ᶠ i in atTop, ∀ m ∈ Finset.range (n + 1),
        A n m i ≤ ‖a n - a m‖ ^ 2 + δ n := by
      apply (eventually_all_finset (Finset.range (n + 1))).mpr
      intro m _
      exact ((hA n m).eventually (gt_mem_nhds (by linarith [hδ n]))).mono
        fun i hi => hi.le
    filter_upwards [hu n (δ n) (hδ n), henergy n (δ n) (hδ n), hp] with i h1 h2 h3
    exact ⟨h1, h2, fun m hm => h3 m (Finset.mem_range.mpr (by omega))⟩
  obtain ⟨k, hk, hgood⟩ := Filter.exists_slow_diagonal P hP
  refine ⟨k, hk, ?_, ?_⟩
  · intro ε hε
    have ht : Tendsto (fun i => E (k i) + δ (k i)) atTop (𝓝 E₀) := by
      simpa only [add_zero, Function.comp_def] using (hE.comp hk).add (hδlim.comp hk)
    filter_upwards [hgood, ht.eventually (gt_mem_nhds (by linarith : E₀ < E₀ + ε))] with i hi hj
    exact hi.2.1.trans hj.le
  · intro ε hε
    have hnear : ∀ᶠ m in atTop, ‖f - a m‖ ^ 2 < ε / 4 := by
      have ht := (((tendsto_const_nhds (x := f)).sub ha).norm).pow 2
      have ht0 : Tendsto (fun m => ‖f - a m‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
        simpa only [sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] using ht
      exact ht0.eventually (gt_mem_nhds (by positivity))
    filter_upwards [hnear] with m hm
    have hpairlim : Tendsto (fun i => ‖a (k i) - a m‖ ^ 2) atTop (𝓝 (‖f - a m‖ ^ 2)) :=
      (((ha.comp hk).sub_const (a m)).norm).pow 2
    have hsmall : Tendsto (fun i => δ (k i) + δ (k i) ^ 2) atTop (𝓝 (0 : ℝ)) := by
      simpa only [zero_pow (by norm_num : 2 ≠ 0), add_zero, Function.comp_def] using
        (hδlim.comp hk).add ((hδlim.comp hk).pow 2)
    filter_upwards [hgood, hk.eventually (eventually_ge_atTop m),
      hpairlim.eventually (gt_mem_nhds hm),
      hsmall.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 4))] with i hi hmi hpair hd
    let H : Z →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
      ⟨fun z => (F (k i) z - F m z) ^ 2, ((hF (k i)).sub (hF m)).pow 2⟩
    have hI : Integrable (fun x => (F (k i) (e i x) - F m (e i x)) ^ 2)
        (μs i : Measure (X i)) :=
      (H.integrable ((μs i).map (e i) : Measure Z)).comp_aemeasurable (he i)
    have hsq (t : ℝ) : ‖t‖ₑ ^ 2 = ENNReal.ofReal (t ^ 2) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
    have hrev (s t : ℝ) : ‖s - t‖ₑ = ‖t - s‖ₑ := by
      rw [show s - t = -(t - s) by ring, enorm_neg]
    have hp := lintegral_enorm_sub_sq_le_of_uniform_difference (μs i : Measure (X i))
      (fun x => F m (e i x)) (fun x => F (k i) (e i x)) (u (k i) i) (hδ (k i)).le
      (fun x => by simpa only [abs_sub_comm] using (hi.1 x).le)
    simp_rw [hrev (F m _) (u _ _ _), hrev (F m _) (F (k i) _)] at hp
    have heq : (∫⁻ x, ‖F (k i) (e i x) - F m (e i x)‖ₑ ^ 2
        ∂(μs i : Measure (X i))) = ENNReal.ofReal (A (k i) m i) := by
      simp_rw [hsq]
      exact (ofReal_integral_eq_lintegral_ofReal hI
        (Eventually.of_forall fun x => sq_nonneg _)).symm
    rw [heq] at hp
    apply hp.trans
    have hnonneg : 0 ≤ A (k i) m i := integral_nonneg fun x => sq_nonneg _
    have hreal : 2 * A (k i) m i + 2 * δ (k i) ^ 2 ≤ ε := by
      have hp := hi.2.2 m hmi
      nlinarith
    calc
      _ = ENNReal.ofReal (2 * A (k i) m i + 2 * δ (k i) ^ 2) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      _ ≤ _ := ENNReal.ofReal_le_ofReal hreal
end MeasureTheory
