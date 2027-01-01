/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.MetricFlow.TwoPointApproximation
import RicciFlow.MeasureTheory.WassersteinOne.PrimalTopology

/-! # Recovering a slice distance estimate from later kernel comparisons

Bamler III, arXiv v2, proof of Theorem 15.28(c), after equation
`eq_intuintu_dXX`. The extension of a bounded regular-slice test across
the singular set need only be continuous at the two points being compared.
-/
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure Bamler
open scoped Topology NNReal BoundedContinuousFunction
universe u
namespace RicciFlow.VolumeDichotomy

/-- A bounded Borel observation has the correct trace at a Dirac limit when
it is continuous at the atom. The measures may see discontinuities elsewhere. -/
theorem closedSlice_integral_tendsto_at_point_mass
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {ι : Type*} {l : Filter ι} (μ : ι → ProbabilityMeasure X) (x : X)
    (weak : Tendsto μ l (𝓝 (Measure.dirac x).toProbabilityMeasure))
    (f : X → ℝ) (hf : Measurable f) (B : ℝ) (bound : ∀ y, |f y| ≤ B)
    (cont : ContinuousAt f x) :
    Tendsto (fun i => ∫ y, f y ∂(μ i : Measure X)) l (𝓝 (f x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  obtain ⟨r,hr,near⟩ := Metric.continuousAt_iff.mp cont (ε/2) (half_pos pos)
  let χ : X →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y => min 1 (dist y x / r)) (by fun_prop) 1 (fun y => by
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min (by norm_num) (div_nonneg dist_nonneg hr.le))]
      exact min_le_left _ _)
  have Bpos := (abs_nonneg (f x)).trans (bound x)
  have compare (y : X) : |f y - f x| ≤ ε/2 + (2*B) * χ y := by
    by_cases hy : dist y x < r
    · have small := near hy
      rw [Real.dist_eq] at small
      have hχ : 0 ≤ χ y := le_min (by norm_num) (div_nonneg dist_nonneg hr.le)
      exact small.le.trans (le_add_of_nonneg_right (mul_nonneg (by linarith) hχ))
    · have hχ : χ y = 1 := min_eq_left ((le_div_iff₀ hr).2 (by simpa using le_of_not_gt hy))
      rw [hχ,mul_one]
      calc
        |f y - f x| ≤ |f y| + |f x| := abs_sub _ _
        _ ≤ ε / 2 + 2 * B := by linarith [bound x,bound y]
  have vanishes : Tendsto (fun i => ∫ y, χ y ∂(μ i : Measure X)) l (𝓝 0) := by
    have lim := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp weak χ
    change Tendsto _ _ (𝓝 (∫ y, χ y ∂Measure.dirac x)) at lim
    simpa [χ] using lim
  have err : Tendsto (fun i => ε/2 + (2*B) * ∫ y, χ y ∂(μ i : Measure X)) l (𝓝 (ε/2)) := by
    simpa using (vanishes.const_mul (2*B)).const_add (ε/2)
  filter_upwards [err.eventually (Iio_mem_nhds (half_lt_self pos))] with i hi
  have fint : Integrable f (μ i : Measure X) :=
    (integrable_const B).mono' hf.aestronglyMeasurable
      (.of_forall fun y => (Real.norm_eq_abs _).trans_le (bound y))
  have χint := χ.integrable (μ := (μ i : Measure X))
  rw [Real.dist_eq]
  calc
    |(∫ y, f y ∂(μ i : Measure X)) - f x| =
        |∫ y, f y - f x ∂(μ i : Measure X)| := by simp [integral_sub fint (integrable_const _)]
    _ ≤ ∫ y, |f y - f x| ∂(μ i : Measure X) := abs_integral_le_integral_abs
    _ ≤ ∫ y, ε/2 + (2*B) * χ y ∂(μ i : Measure X) :=
      integral_mono (fint.sub (integrable_const _)).abs
        ((integrable_const _).add (χint.const_mul _)) compare
    _ = ε/2 + (2*B) * ∫ y, χ y ∂(μ i : Measure X) := by
      rw [integral_add (integrable_const _) (χint.const_mul _),integral_const_mul]
      simp
    _ < ε := hi

/-- At a future-continuous slice, an ambient distance bound for the evolved
observations at a sequence of later times passes back to every pair of supported
points at which the original observation is continuous. -/
theorem closedSlice_distance_bound_of_later_heat_tests
    {I : Set ℝ} (F : MetricFlow.{u} I) {H : ℝ≥0} (conc : F.IsHConcentrated H)
    (s T : I) (hsT : s < T) (future : F.IsFutureContinuousAt s)
    (t : ℕ → I) (lower : ∀ n, s ≤ t n) (upper : ∀ n, t n ≤ T)
    (time : Tendsto (fun n => (t n : ℝ)) atTop (𝓝 (s : ℝ))) (w : F.Slice T)
    (f : F.Slice s → ℝ) (meas : Measurable f) (B : ℝ) (bound : ∀ y, |f y| ≤ B)
    (x y : F.Slice s) (hx : x ∈ F.sliceSupport s) (hy : y ∈ F.sliceSupport s)
    (cx : ContinuousAt f x) (cy : ContinuousAt f y)
    (later : ∀ᶠ n in atTop, ∀ a b : F.Slice (t n),
      |(∫ z, f z ∂F.kernel s (t n) (lower n) a) - ∫ z, f z ∂F.kernel s (t n) (lower n) b| ≤
        dist a b) : |f x - f y| ≤ dist x y := by
  obtain ⟨a,b,ha,hb,hd⟩ := F.exists_two_point_approximations_of_futureContinuous_of_terminal
    conc s T hsT future t lower upper time w x y hx hy
  have ax := closedSlice_integral_tendsto_at_point_mass (fun n => F.kernelProbability s (t n)
    (lower n) (a n)) x (tendsto_of_wassersteinOnePrimal_tendsto_zero ha) f meas B bound cx
  have by' := closedSlice_integral_tendsto_at_point_mass (fun n => F.kernelProbability s (t n)
    (lower n) (b n)) y (tendsto_of_wassersteinOnePrimal_tendsto_zero hb) f meas B bound cy
  exact le_of_tendsto_of_tendsto (ax.sub by').abs hd (later.mono fun n hn => hn (a n) (b n))

end RicciFlow.VolumeDichotomy
