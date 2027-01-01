/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.MeasureTheory.Measure.Portmanteau
import HarmonicMaps.MeasureTheory.ContinuousTestOrder
import HarmonicMaps.MeasureTheory.BallIntegral

/-!
# Continuity sets and moving balls for weak limits of finite measures

The probability-measure result extends to finite
measures by convergent masses and normalization; the zero-mass limit is treated
separately. No positive lower mass is imposed on the input sequence.
-/

open Filter Set
open scoped Topology NNReal
namespace MeasureTheory.FiniteMeasure
variable {E J : Type*} [MeasurableSpace E] [TopologicalSpace E]
  [OpensMeasurableSpace E] [HasOuterApproxClosed E]
  {l : Filter J} {μs : J → FiniteMeasure E} {μ : FiniteMeasure E}

/-- Weakly convergent finite measures converge on every continuity set of the
limit, including when the limiting total mass is zero. -/
theorem tendsto_apply_of_null_frontier (hμ : Tendsto μs l (𝓝 μ))
    {S : Set E} (hS : μ (frontier S) = 0) :
    Tendsto (fun i => μs i S) l (𝓝 (μ S)) := by
  classical
  cases isEmpty_or_nonempty E with
  | inl hE =>
    have hz (ν : FiniteMeasure E) : ν = 0 := Subtype.ext (Subsingleton.elim _ _)
    simpa only [hz, coeFn_zero, Pi.zero_apply] using
      (tendsto_const_nhds : Tendsto (fun _ : J => (0 : ℝ≥0)) l (𝓝 0))
  | inr hE =>
    by_cases hz : μ = 0
    · subst μ
      have hm : Tendsto (fun i => (μs i).mass) l (𝓝 0) := by
        simpa only [zero_mass] using hμ.mass
      change Tendsto (fun i => μs i S) l (𝓝 0)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm
        (fun _ => zero_le) (fun i => (μs i).apply_le_mass S)
    · have hs : μ.normalize (frontier S) = 0 := by
        rw [normalize_eq_of_nonzero _ hz, hS, mul_zero]
      have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto
        (tendsto_normalize_of_tendsto hμ hz) hs
      simpa only [← self_eq_mass_mul_normalize] using hμ.mass.mul ht

/-- The same continuity-set limit in the usual real-valued mass convention. -/
theorem tendsto_measureReal_of_null_frontier (hμ : Tendsto μs l (𝓝 μ))
    {S : Set E} (hS : (μ : Measure E) (frontier S) = 0) :
    Tendsto (fun i => (μs i : Measure E).real S) l
      (𝓝 ((μ : Measure E).real S)) := by
  have hs : μ (frontier S) = 0 := by
    simp only [coeFn_def, hS, ENNReal.toNNReal_zero]
  exact (NNReal.continuous_coe.tendsto _).comp (tendsto_apply_of_null_frontier hμ hs)

end MeasureTheory.FiniteMeasure

namespace MeasureTheory.FiniteMeasure
variable {X J : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] [NormalSpace X] {l : Filter J} [l.NeBot]
  {μs νs : J → FiniteMeasure X} {μ ν : FiniteMeasure X}

/-- Order is preserved under weak convergence of regular finite measures.
The conclusion compares the actual limiting measures, including their atoms. -/
theorem le_of_tendsto_of_le
    [Measure.InnerRegularCompactLTTop (ν : Measure X)]
    [Measure.InnerRegularCompactLTTop (μ : Measure X)] [Measure.OuterRegular (μ : Measure X)]
    (hν : Tendsto νs l (𝓝 ν)) (hμ : Tendsto μs l (𝓝 μ))
    (hle : ∀ i, (νs i : Measure X) ≤ (μs i : Measure X)) :
    (ν : Measure X) ≤ (μ : Measure X) := by
  apply Measure.le_of_integral_boundedContinuousFunction_le
  intro f hf
  exact le_of_tendsto_of_tendsto
    (tendsto_iff_forall_integral_tendsto.mp hν f)
    (tendsto_iff_forall_integral_tendsto.mp hμ f)
    (Eventually.of_forall fun i =>
      integral_mono_measure (hle i) (Eventually.of_forall hf) (f.integrable _))

end MeasureTheory.FiniteMeasure

open Filter Set Metric
open scoped Topology

namespace MeasureTheory.FiniteMeasure

variable {E J : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
  [OpensMeasurableSpace E] {l : Filter J} {μs : J → FiniteMeasure E}
  {μ : FiniteMeasure E} {centers : J → E} {a : E}
  {radii : J → ℝ} {r : ℝ}

/-- Weak convergence of finite measures gives convergence of the masses of
moving open balls whenever their centers and radii converge and the limiting
sphere is null. The index filter is arbitrary. -/
theorem tendsto_measureReal_ball_of_null_sphere
    (hμ : Tendsto μs l (𝓝 μ)) (ha : Tendsto centers l (𝓝 a))
    (hr : Tendsto radii l (𝓝 r))
    (hnull : (μ : Measure E) (sphere a r) = 0) :
    Tendsto (fun i => (μs i : Measure E).real (ball (centers i) (radii i))) l
      (𝓝 ((μ : Measure E).real (ball a r))) := by
  have hmass : ContinuousAt (fun s : ℝ => (μ : Measure E).real (ball a s)) r := by
    simpa only [setIntegral_one_eq_measureReal] using
      (integrable_const (μ := (μ : Measure E)) (1 : ℝ)).continuousAt_integral_ball a hnull
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro b hb
    obtain ⟨ε, hε, hεball⟩ := Metric.mem_nhds_iff.mp (hmass.eventually_const_lt hb)
    obtain ⟨s, hs, hsnull⟩ := exists_null_frontier_thickening
      (μ : Measure E) ({a} : Set E) (show r - ε < r by linarith)
    have hsnear : s ∈ ball r ε := by
      rw [mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hs.2)]
      linarith [hs.1]
    have hbs : b < (μ : Measure E).real (ball a s) := hεball hsnear
    have hfront : (μ : Measure E) (frontier (ball a s)) = 0 := by
      simpa only [thickening_singleton] using hsnull
    have hfixed := tendsto_measureReal_of_null_frontier hμ hfront
    have hgap : Tendsto (fun i => dist a (centers i) + s) l (𝓝 s) := by
      simpa only [dist_self, zero_add] using
        ((tendsto_const_nhds : Tendsto (fun _ : J => a) l (𝓝 a)).dist ha).add_const s
    have hinside : ∀ᶠ i in l, ball a s ⊆ ball (centers i) (radii i) := by
      filter_upwards [hgap.eventually_lt hr hs.2] with i hi
      intro x hx
      change dist x (centers i) < radii i
      calc
        dist x (centers i) ≤ dist x a + dist a (centers i) := dist_triangle _ _ _
        _ < s + dist a (centers i) := by linarith [mem_ball.mp hx]
        _ = dist a (centers i) + s := add_comm _ _
        _ < radii i := hi
    filter_upwards [hfixed.eventually_const_lt hbs, hinside] with i hi hsub
    exact hi.trans_le (measureReal_mono hsub)
  · intro b hb
    obtain ⟨ε, hε, hεball⟩ := Metric.mem_nhds_iff.mp (hmass.eventually_lt_const hb)
    obtain ⟨t, ht, htnull⟩ := exists_null_frontier_thickening
      (μ : Measure E) ({a} : Set E) (show r < r + ε by linarith)
    have htnear : t ∈ ball r ε := by
      rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
      linarith [ht.2]
    have htb : (μ : Measure E).real (ball a t) < b := hεball htnear
    have hfront : (μ : Measure E) (frontier (ball a t)) = 0 := by
      simpa only [thickening_singleton] using htnull
    have hfixed := tendsto_measureReal_of_null_frontier hμ hfront
    have hgap : Tendsto (fun i => radii i + dist (centers i) a) l (𝓝 r) := by
      simpa only [dist_self, add_zero] using
        hr.add (ha.dist (tendsto_const_nhds : Tendsto (fun _ : J => a) l (𝓝 a)))
    have houtside : ∀ᶠ i in l, ball (centers i) (radii i) ⊆ ball a t := by
      filter_upwards [hgap.eventually_lt_const ht.1] with i hi
      intro x hx
      change dist x a < t
      calc
        dist x a ≤ dist x (centers i) + dist (centers i) a := dist_triangle _ _ _
        _ < radii i + dist (centers i) a := by linarith [mem_ball.mp hx]
        _ < t := hi
    filter_upwards [hfixed.eventually_lt_const htb, houtside] with i hi hsub
    exact (measureReal_mono hsub).trans_lt hi

end MeasureTheory.FiniteMeasure
