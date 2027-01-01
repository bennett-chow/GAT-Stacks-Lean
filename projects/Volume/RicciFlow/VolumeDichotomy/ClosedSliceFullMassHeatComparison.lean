/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSliceDistanceFromHeatTests
import RicciFlow.Bamler.MetricFlow.Pair
import RicciFlow.Bamler.MetricFlow.ForwardHeat
import RicciFlow.MeasureTheory.Measure.SupportOpenPositive

/-! # Extending two-pole heat comparisons off a full-mass slice atlas

The original observable may be discontinuous at the singular boundary.
At positive time its heat evolution is continuous on the entire later slice.
Full support of the distinguished conjugate measure then extends the
two-pole estimate, even when the exceptional set depends on the first pole.
-/

noncomputable section
open Set Filter MeasureTheory Bamler
open scoped Topology NNReal
namespace RicciFlow.VolumeDichotomy
universe u

/-- A bound proved for almost every pair of later poles gives the identical
Lipschitz constant on the entire slice of the given metric flow pair. -/
theorem closedSlice_lipschitz_heat_of_ae_pole_pairs
    {I : Set ℝ} (Q : MetricFlowPair.{u} I) (s t : Q.times) (hst : s < t)
    (f : Q.flow.Slice s → ℝ) (hf : Measurable f) (B : ℝ) (bound : ∀ z, |f z| ≤ B)
    (L : ℝ≥0)
    (pair : let u := fun a => ∫ z, f z ∂Q.flow.kernel s t hst.le a
      let μ := (Q.conjugate.probability t : Measure (Q.flow.Slice t))
      ∀ᵐ a ∂μ, ∀ᵐ b ∂μ, |u a - u b| ≤ L * dist a b) :
    LipschitzWith L (fun a => ∫ z, f z ∂Q.flow.kernel s t hst.le a) := by
  let u (a : Q.flow.Slice t) := ∫ z, f z ∂Q.flow.kernel s t hst.le a
  let μ := (Q.conjugate.probability t : Measure (Q.flow.Slice t))
  let : μ.IsOpenPosMeasure := (Measure.isOpenPosMeasure_iff_support_eq_univ _).mpr (Q.fullSupport t)
  have cont : Continuous u := Q.flow.continuous_heat_of_bounded s t hst f hf B bound
  have right (a : Q.flow.Slice t) (ha : ∀ᵐ b ∂μ, |u a - u b| ≤ L * dist a b) :
      ∀ b, |u a - u b| ≤ L * dist a b := by
    have closed : IsClosed {b | |u a - u b| ≤ L * dist a b} :=
      isClosed_le (continuous_const.sub cont).abs
        (continuous_const.mul (continuous_const.dist continuous_id))
    intro b
    exact closed.closure_subset (μ.dense_of_ae ha b)
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [Real.dist_eq]
  have almost : ∀ᵐ a ∂μ, |u a - u b| ≤ L * dist a b := pair.mono fun a ha => right a ha b
  have closed : IsClosed {a | |u a - u b| ≤ L * dist a b} :=
    isClosed_le (cont.sub continuous_const).abs
      (continuous_const.mul (continuous_id.dist continuous_const))
  exact closed.closure_subset (μ.dense_of_ae almost a)

/-- Future two-point approximation only needs pairwise comparison on
full-measure later slices. Both earlier trace points may be exceptional. -/
theorem closedSlice_distance_bound_of_ae_later_pole_pairs
    {I : Set ℝ} (Q : MetricFlowPair.{u} I) {H : ℝ≥0} (conc : Q.flow.IsHConcentrated H)
    (s T : Q.times) (hsT : s < T) (future : Q.flow.IsFutureContinuousAt s)
    (t : ℕ → Q.times) (lower : ∀ n, s < t n) (upper : ∀ n, t n ≤ T)
    (time : Tendsto (fun n => (t n : ℝ)) atTop (𝓝 (s : ℝ))) (w : Q.flow.Slice T)
    (f : Q.flow.Slice s → ℝ) (hf : Measurable f) (B : ℝ) (bound : ∀ z, |f z| ≤ B)
    (x y : Q.flow.Slice s) (hx : x ∈ Q.flow.sliceSupport s) (hy : y ∈ Q.flow.sliceSupport s)
    (cx : ContinuousAt f x) (cy : ContinuousAt f y)
    (later : ∀ᶠ n in atTop,
      let u := fun a => ∫ z, f z ∂Q.flow.kernel s (t n) (lower n).le a
      let μ := (Q.conjugate.probability (t n) : Measure (Q.flow.Slice (t n)))
      ∀ᵐ a ∂μ, ∀ᵐ b ∂μ, |u a - u b| ≤ dist a b) : |f x - f y| ≤ dist x y := by
  apply closedSlice_distance_bound_of_later_heat_tests Q.flow conc s T hsT future t
    (fun n => (lower n).le) upper time w f hf B bound x y hx hy cx cy
  filter_upwards [later] with n hn a b
  have lip := closedSlice_lipschitz_heat_of_ae_pole_pairs Q s (t n) (lower n) f hf B bound 1
    (by simpa only [NNReal.coe_one, one_mul] using hn)
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using lip.dist_le_mul a b

end RicciFlow.VolumeDichotomy
