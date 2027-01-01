/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Moving bounded tests at a concentrating probability measure

Weak convergence to a Dirac mass allows the test function to vary when it is
uniformly bounded and converges jointly at the concentration point. No compactness
of the ambient space or uniform convergence of the tests on that space is needed.
-/

set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Topology ENNReal

namespace MeasureTheory.ProbabilityMeasure

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A bounded moving real test converges in expectation when the probabilities
converge weakly to a Dirac mass and the tests converge jointly at that point. -/
theorem tendsto_integral_of_tendsto_dirac {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure X} {p : X} {F : ι → X → ℝ} {c B : ℝ}
    (hμ : Tendsto μs l (𝓝 (diracProba p)))
    (hmeas : ∀ i, AEStronglyMeasurable (F i) (μs i : Measure X))
    (hbound : ∀ᶠ i in l, ∀ x, ‖F i x‖ ≤ B)
    (hlocal : Tendsto (fun q : ι × X => F q.1 q.2) (l ×ˢ 𝓝 p) (𝓝 c)) :
    Tendsto (fun i => ∫ x, F i x ∂(μs i : Measure X)) l (𝓝 c) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hnear := Metric.tendsto_nhds.mp hlocal (ε / 2) (by positivity)
  obtain ⟨A, hA, U, hU, hAU⟩ := Filter.mem_prod_iff.mp hnear
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
  have hpball : p ∈ Metric.ball p r := Metric.mem_ball_self hr
  have hpfront : p ∉ frontier (Metric.ball p r) := by
    apply (mem_interior_iff_notMem_frontier hpball).mp
    simpa only [Metric.isOpen_ball.interior_eq] using hpball
  have hnull : (diracProba p : Measure X) (frontier (Metric.ball p r)ᶜ) = 0 := by
    simp [frontier_compl, diracProba, hpfront]
  have htail : Tendsto (fun i => (μs i : Measure X).real (Metric.ball p r)ᶜ)
      l (𝓝 0) := by
    have h := tendsto_measure_of_null_frontier_of_tendsto' hμ hnull
    have hz : (diracProba p : Measure X) (Metric.ball p r)ᶜ = 0 := by
      simp [diracProba, hpball]
    rw [hz] at h
    simpa only [Measure.real, ENNReal.toReal_zero, Function.comp_def] using
      (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp h
  let D : ℝ := |B| + |c| + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hsmall : ∀ᶠ i in l,
      (μs i : Measure X).real (Metric.ball p r)ᶜ < (ε / 2) / D :=
    (tendsto_order.mp htail).2 _ (by positivity)
  filter_upwards [hA, hbound, hsmall] with i hi hib hitail
  have hFi : Integrable (F i) (μs i : Measure X) :=
    (integrable_const B).mono' (hmeas i) (Eventually.of_forall hib)
  have hdiff : Integrable (fun x => F i x - c) (μs i : Measure X) :=
    hFi.sub (integrable_const c)
  have hin : ‖∫ x in Metric.ball p r, F i x - c ∂(μs i : Measure X)‖ ≤ ε / 2 := by
    apply (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) ?_).trans
      (mul_le_of_le_one_right (by positivity) measureReal_le_one)
    intro x hx
    have h : dist (F i x) c < ε / 2 :=
      hAU (show (i, x) ∈ A ×ˢ U from ⟨hi, hrU hx⟩)
    exact le_of_lt (by simpa only [Real.dist_eq, Real.norm_eq_abs] using h)
  have hout : ‖∫ x in (Metric.ball p r)ᶜ, F i x - c ∂(μs i : Measure X)‖ ≤
      D * (μs i : Measure X).real (Metric.ball p r)ᶜ := by
    apply norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
    intro x _
    calc
      ‖F i x - c‖ ≤ ‖F i x‖ + ‖c‖ := norm_sub_le _ _
      _ ≤ D := by
        have hb := (hib x).trans (le_abs_self B)
        dsimp [D]
        change |F i x| ≤ |B| at hb
        linarith
  have hsplit : (∫ x, F i x ∂(μs i : Measure X)) - c =
      (∫ x in Metric.ball p r, F i x - c ∂(μs i : Measure X)) +
      ∫ x in (Metric.ball p r)ᶜ, F i x - c ∂(μs i : Measure X) := by
    rw [integral_add_compl Metric.isOpen_ball.measurableSet hdiff,
      integral_sub hFi (integrable_const c)]
    simp only [integral_const, probReal_univ, one_smul]
  rw [dist_eq_norm, hsplit]
  have htailSmall : D * (μs i : Measure X).real (Metric.ball p r)ᶜ < ε / 2 := by
    simpa only [mul_comm] using (lt_div_iff₀ hD).mp hitail
  exact (norm_add_le _ _).trans_lt (by linarith)

end MeasureTheory.ProbabilityMeasure
