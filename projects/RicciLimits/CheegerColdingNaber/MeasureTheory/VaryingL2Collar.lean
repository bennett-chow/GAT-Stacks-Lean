/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.VaryingL2WeightedMass
import CheegerColdingNaber.MeasureTheory.WeightedCollar

/-! Vanishing actual source mass on collars outside the limit support. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace MeasureTheory

/-- If the actual limit vanishes outside a fixed closed ball, strong
realization convergence forces scalar squared mass on every separated outer
source collar to vanish, retaining the original moving basepoints and maps. -/
theorem tendsto_collar_integral_sq_zero_of_mean_square_realization
    {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)] (μs : ∀ i, ProbabilityMeasure (X i))
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : ∀ i, X i → Z) (he : ∀ i, Measurable (e i))
    (j : Y → Z) (hj : AEMeasurable j μ) (ν : ProbabilityMeasure Z)
    (hmap : μ.map j = (ν : Measure Z))
    (hν : Tendsto (fun i => (μs i).map (e i)) atTop (𝓝 ν))
    (F : ℕ → Z → ℝ) (hF : ∀ m, Continuous (F m))
    (a : ℕ → Lp ℝ 2 μ) (f : Lp ℝ 2 μ)
    (hFa : ∀ m, a m =ᵐ[μ] fun y => F m (j y)) (ha : Tendsto a atTop (𝓝 f))
    (u : ∀ i, Lp ℝ 2 (μs i : Measure (X i)))
    (herr : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ i in atTop,
      (∫⁻ x, ‖u i x - F m (e i x)‖ₑ ^ 2 ∂(μs i : Measure (X i))) ≤ ENNReal.ofReal ε)
    (p : Z) (ps : ℕ → Z) (hp : Tendsto ps atTop (𝓝 p)) {r a₀ : ℝ} (hra : r < a₀)
    (hfzero : ∀ᵐ y ∂μ, r < dist p (j y) → f y = 0) :
    Tendsto (fun i => ∫ x in {x | a₀ ≤ dist (ps i) (e i x)}, (u i x) ^ 2
      ∂(μs i : Measure (X i))) atTop (𝓝 0) := by
  refine tendsto_collar_integral_zero_of_weighted_integral_limits
    (fun i => (μs i : Measure (X i))) μ e he j (fun i x => (u i x) ^ 2)
    (fun i => (Lp.memLp (u i)).integrable_sq)
    (fun i => Eventually.of_forall fun x => sq_nonneg (u i x))
    (fun y => (f y) ^ 2) ?_ p ps hp hra ?_
  · intro T
    simpa only [mul_comm] using
      tendsto_integral_sq_mul_continuous_of_mean_square_realization
        μs μ e (fun i => (he i).aemeasurable) j hj ν hmap hν F hF a f hFa ha u herr T T.continuous
  · filter_upwards [hfzero] with y hy
    intro hdist
    rw [hy hdist, zero_pow (by decide : 2 ≠ 0)]
end MeasureTheory
