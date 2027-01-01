/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.BarrierPath
import RicciFlow.Analysis.Elliptic.CorrectedMeans

/-! # Both traces from the discrete equation and the two barriers

The constants depend on a single fixed initial datum. The uniform
statement for an entire compact strip comes later, by contraction.
-/

open Set Real Filter
open scoped Topology

namespace MeasureTheory

variable {X T K : Type*} [TopologicalSpace X] [MeasurableSpace X] [TopologicalSpace K]
  {p : Filter T} {t : T → ℝ} {μ : Measure X} {n : ℕ}
  {q : X → K} {v : X → ℝ} {u : T → ℕ → X → ℝ}

/-- Fixed-input data for the trace. A is the slope of the affine
interpolation and W is the shifted static potential. The reference
volume ρ for the local averages can differ from the adapted volume. -/
def HasInitialBarriers (p : Filter T) (t : T → ℝ) (μ : Measure X) (n : ℕ)
    (q : X → K) (v : X → ℝ) (u : T → ℕ → X → ℝ) : Prop :=
  ∃ (ρ : Measure X) (A W : X → ℝ) (a M B D : ℝ),
    IsFiniteMeasure ρ ∧ ρ ≪ μ ∧ HasCorrectedMeans p q ρ u ∧
    (∃ f : K → ℝ, Continuous f ∧ v = f ∘ q) ∧
    0 < a ∧ 0 < B ∧ 0 ≤ D ∧ Measurable v ∧ Measurable A ∧
    (∀ x, |A x| ≤ B) ∧ (∀ x, v x ≤ W x) ∧ (∀ x, W x ≤ v x + B) ∧
    ∀ᶠ s in p, ∀ i, HasBarrierPath μ n a M D (t s) A W v (u s i)

/-- Uniformity in both the grid and the spatial point follows by
the continuous clock below and the excursion argument above. -/
theorem HasInitialBarriers.trace [OpensMeasurableSpace X] [CompactSpace K]
    [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (data : HasInitialBarriers p t μ n q v u) (ht : Tendsto t p (𝓝 0))
    (pos : ∀ᶠ s in p, 0 ≤ t s) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ s in p, ∀ i x, |u s i x - v x| ≤ ε := by
  obtain ⟨ρ, A, W, a, M, B, D, fin, ac, localMeans, init, ha, hb, hd, mv, ma, slope, low, high,
    paths⟩ := data
  let C := B - 2 * log a
  have cost (x : X) : A x ≤ C + 2 * log a := by
    unfold C
    rw [sub_add_cancel]
    exact (abs_le.mp (slope x)).2
  have cmp := paths.mono fun s h i => (h i).sandwich ha ma cost low
  have bounded : ∀ᶠ s in p, ∀ i, Measurable (u s i) ∧ ∀ x, u s i x - v x ≤ B + D := by
    filter_upwards [cmp, ht.eventually (gt_mem_nhds zero_lt_one)] with s hs near
    intro i
    refine ⟨(hs i).1, fun x => ?_⟩
    have small := mul_le_of_le_one_right hd near.le
    linarith [(hs i).2.2 x, high x]
  have upper := (localMeans.trace_means init).upper ac ht (paths.mono fun _ h i => (h i).timed)
    mv (add_pos_of_pos_of_nonneg hb hd) bounded he
  have lim : Tendsto (fun s => t s * B - lowerClock n C (t s)) p (𝓝 0) := by
    simpa [lowerClock_zero, Function.comp_def] using
      (ht.mul_const B).sub (((continuous_lowerClock n C).tendsto 0).comp ht)
  filter_upwards [upper, cmp, pos, lim.eventually (gt_mem_nhds he)] with s up hs hp room
  intro i x
  have left := mul_le_mul_of_nonneg_left (abs_le.mp (slope x)).1 hp
  change t s * B - lowerClock n C (t s) < ε at room
  exact abs_le.mpr ⟨by linarith [(hs i).2.1 x], by linarith [up i x]⟩

end MeasureTheory
