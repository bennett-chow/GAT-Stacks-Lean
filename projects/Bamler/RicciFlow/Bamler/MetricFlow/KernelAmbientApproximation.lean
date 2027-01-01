/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SupportApproximation
import RicciFlow.Bamler.MetricFlow.BackwardCouplingRectangles
import RicciFlow.MeasureTheory.Measure.CouplingRectangle
import RicciFlow.MeasureTheory.GromovWassersteinOne.CommonEmbedding
/-! # Points close in both backward transport and a fixed ambient
The source ball has radius r/4 and the target ambient ball radius r. This
strict separation repairs the ball-mass step in journal Claim 4.14.1.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- A sufficiently heavy small ball and concentration control the kernel-to-Dirac distance. -/
theorem wassersteinOnePrimal_kernel_dirac_lt_of_ball_mass
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (s t : I) (hst : s ≤ t) (y : F.Slice t) (x : F.Slice s)
    {r : ℝ} (hr : 0 < r) {b : ℝ≥0∞}
    (hmass : b ≤ F.kernel s t hst y (Metric.closedBall x (r / 4)))
    (hsmall : ENNReal.ofReal ((H : ℝ) * ((t : ℝ) - s)) <
      b * ENNReal.ofReal (r / 4) ^ 2)
    (hroot : Real.sqrt ((H : ℝ) * ((t : ℝ) - s)) < r / 2) :
    wassersteinOnePrimal (F.kernelProbability s t hst y)
      (Measure.dirac x).toProbabilityMeasure < ENNReal.ofReal r := by
  obtain ⟨z, hz⟩ := F.exists_isHCenter hF s t hst y
  have hdist : dist z x ≤ r / 4 + r / 4 :=
    dist_le_add_of_metricVariance_and_mass (F.kernel s t hst y)
      (by positivity) hz hsmall hmass
  calc
    wassersteinOnePrimal (F.kernelProbability s t hst y) (Measure.dirac x).toProbabilityMeasure
      ≤ wassersteinOnePrimal (F.kernelProbability s t hst y)
          (Measure.dirac z).toProbabilityMeasure +
        wassersteinOnePrimal (Measure.dirac z).toProbabilityMeasure
          (Measure.dirac x).toProbabilityMeasure :=
      wassersteinOnePrimal_triangle _ _ _
    _ ≤ ENNReal.ofReal (Real.sqrt ((H : ℝ) * ((t : ℝ) - s))) + edist z x := by
      rw [wassersteinOnePrimal_comm (F.kernelProbability s t hst y),
        wassersteinOnePrimal_eq_wassersteinOne (Measure.dirac z).toProbabilityMeasure
          (Measure.dirac x).toProbabilityMeasure, wassersteinOne_dirac_dirac]
      exact add_le_add (F.wassersteinOnePrimal_le_of_isHCenter s t hst hz) le_rfl
    _ < ENNReal.ofReal r := by
      rw [edist_dist, ← ENNReal.ofReal_add (Real.sqrt_nonneg _) dist_nonneg]
      apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
        (add_nonneg (Real.sqrt_nonneg _) dist_nonneg)).mpr
      linarith

/-- Small canonical cost and concentration produce a point close in both metrics. -/
theorem ConjugateHeatFlow.exists_kernel_and_ambient_close
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (μ : F.ConjugateHeatFlow) (s t : I) (hst : s ≤ t)
    (e : Metric.CommonEmbedding (F.Slice s) (F.Slice t))
    (x : F.Slice s) {r : ℝ} (hr : 0 < r)
    (hmass : 0 < (μ.probability s : Measure (F.Slice s)) (Metric.closedBall x (r / 4)))
    (hcost : (∫⁻ p, edist (e.left p.1) (e.right p.2) ∂μ.backwardCoupling F s t hst) <
      ((μ.probability s : Measure (F.Slice s)) (Metric.closedBall x (r / 4)) / 2) *
        ENNReal.ofReal (r / 2))
    (hsmall : ENNReal.ofReal ((H : ℝ) * ((t : ℝ) - s)) <
      ((μ.probability s : Measure (F.Slice s)) (Metric.closedBall x (r / 4)) / 2) *
        ENNReal.ofReal (r / 4) ^ 2)
    (hroot : Real.sqrt ((H : ℝ) * ((t : ℝ) - s)) < r / 2) :
    ∃ y : F.Slice t,
      wassersteinOnePrimal (F.kernelProbability s t hst y)
        (Measure.dirac x).toProbabilityMeasure < ENNReal.ofReal r ∧
      dist (e.left x) (e.right y) < r := by
  let A := Metric.closedBall x (r / 4)
  let B := e.right ⁻¹' Metric.ball (e.left x) r
  let c := (μ.probability s : Measure (F.Slice s)) A
  have hA : MeasurableSet A := Metric.isClosed_closedBall.measurableSet
  have hB : MeasurableSet B :=
    Metric.isOpen_ball.measurableSet.preimage e.isometry_right.continuous.measurable
  have hsep : ∀ p ∈ A ×ˢ Bᶜ,
      ENNReal.ofReal (r / 2) ≤ edist (e.left p.1) (e.right p.2) := by
    intro p hp
    have hdA : dist p.1 x ≤ r / 4 := hp.1
    have hdB : r ≤ dist (e.left x) (e.right p.2) := by
      have h : ¬ dist (e.right p.2) (e.left x) < r := hp.2
      simpa only [dist_comm] using le_of_not_gt h
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    have htri := dist_triangle (e.left x) (e.left p.1) (e.right p.2)
    rw [e.isometry_left.dist_eq] at htri
    rw [dist_comm x p.1] at htri
    linarith
  have hbound := (μ.backwardCoupling_isCoupling F s t hst).measure_le_rectangle_add_cost
    hA hB (show AEMeasurable (fun p => edist (e.left p.1) (e.right p.2))
      (μ.backwardCoupling F s t hst) from
      (e.isometry_left.continuous.measurable.comp measurable_fst).edist
        (e.isometry_right.continuous.measurable.comp measurable_snd) |>.aemeasurable)
    (show ENNReal.ofReal (r / 2) ≠ 0 by positivity) ENNReal.ofReal_ne_top hsep
  have hdiv := (ENNReal.div_lt_iff (Or.inl (show ENNReal.ofReal (r / 2) ≠ 0 by positivity))
    (Or.inl ENNReal.ofReal_ne_top)).mpr hcost
  have hgood : c / 2 ≤ μ.backwardCoupling F s t hst (A ×ˢ B) := by
    by_contra h
    have hlt := ENNReal.add_lt_add (lt_of_not_ge h) hdiv
    rw [ENNReal.add_halves] at hlt
    exact (not_lt_of_ge hbound) hlt
  obtain ⟨y, hyB, hym⟩ := μ.exists_mem_of_backwardCoupling_mass F s t hst hA hB
    (show 0 < c / 2 by exact ENNReal.div_pos (ne_of_gt hmass) (by norm_num)) hgood
  refine ⟨y, F.wassersteinOnePrimal_kernel_dirac_lt_of_ball_mass hF s t hst y x
    hr hym hsmall hroot, ?_⟩
  simpa only [B, mem_preimage, Metric.mem_ball, dist_comm] using hyB

/-- Vanishing canonical cost gives eventual simultaneous tolerance witnesses at support points. -/
theorem ConjugateHeatFlow.eventually_exists_kernel_and_ambient_close
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (μ : F.ConjugateHeatFlow) {α : Type*} (l : Filter α)
    (s : I) (t : α → I) (hst : ∀ i, s ≤ t i)
    (ht : Tendsto (fun i => (t i : ℝ)) l (𝓝 (s : ℝ)))
    (e : ∀ i, Metric.CommonEmbedding (F.Slice s) (F.Slice (t i)))
    (hc : Tendsto (fun i => ∫⁻ p, edist ((e i).left p.1) ((e i).right p.2)
      ∂μ.backwardCoupling F s (t i) (hst i)) l (𝓝 0))
    (x : F.Slice s) (hx : x ∈ (μ.probability s : Measure (F.Slice s)).support)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ i in l, ∃ y : F.Slice (t i),
      wassersteinOnePrimal (F.kernelProbability s (t i) (hst i) y)
        (Measure.dirac x).toProbabilityMeasure < ENNReal.ofReal r ∧
      dist ((e i).left x) ((e i).right y) < r := by
  let c := (μ.probability s : Measure (F.Slice s)) (Metric.closedBall x (r / 4))
  have hmass : 0 < c := (Measure.mem_support_iff_forall x).mp hx _
    (Metric.closedBall_mem_nhds x (by positivity))
  have hhalf : 0 < c / 2 := ENNReal.div_pos (ne_of_gt hmass) (by norm_num)
  have hdt := ht.sub (tendsto_const_nhds (x := (s : ℝ)))
  have hv : Tendsto (fun i => ENNReal.ofReal ((H : ℝ) * ((t i : ℝ) - s))) l (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (hdt.const_mul (H : ℝ))
  have hroot : Tendsto (fun i => Real.sqrt ((H : ℝ) * ((t i : ℝ) - s))) l (𝓝 0) := by
    simpa using (hdt.const_mul (H : ℝ)).sqrt
  have hcost := hc.eventually_lt_const
    (show (0 : ℝ≥0∞) < (c / 2) * ENNReal.ofReal (r / 2) by positivity)
  have hsmall := hv.eventually_lt_const
    (show (0 : ℝ≥0∞) < (c / 2) * ENNReal.ofReal (r / 4) ^ 2 by positivity)
  have hrho := hroot.eventually_lt_const (show (0 : ℝ) < r / 2 by positivity)
  filter_upwards [hcost, hsmall, hrho] with i hi hvi hri
  exact μ.exists_kernel_and_ambient_close F hF s (t i) (hst i) (e i) x hr hmass hi hvi hri

/-- Select one actual sequence whose kernel-to-Dirac and ambient distances both vanish. -/
theorem ConjugateHeatFlow.exists_tendsto_kernel_and_ambient
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (μ : F.ConjugateHeatFlow) (s : I) (t : ℕ → I) (hst : ∀ n, s ≤ t n)
    (ht : Tendsto (fun n => (t n : ℝ)) atTop (𝓝 (s : ℝ)))
    (e : ∀ n, Metric.CommonEmbedding (F.Slice s) (F.Slice (t n)))
    (hc : Tendsto (fun n => ∫⁻ p, edist ((e n).left p.1) ((e n).right p.2)
      ∂μ.backwardCoupling F s (t n) (hst n)) atTop (𝓝 0))
    (x : F.Slice s) (hx : x ∈ (μ.probability s : Measure (F.Slice s)).support) :
    ∃ y : ∀ n, F.Slice (t n),
      Tendsto (fun n => wassersteinOnePrimal
        (F.kernelProbability s (t n) (hst n) (y n))
        (Measure.dirac x).toProbabilityMeasure) atTop (𝓝 0) ∧
      Tendsto (fun n => dist ((e n).left x) ((e n).right (y n))) atTop (𝓝 0) := by
  let c : ∀ n, F.Slice (t n) → ℝ≥0∞ := fun n y =>
    wassersteinOnePrimal (F.kernelProbability s (t n) (hst n) y)
      (Measure.dirac x).toProbabilityMeasure +
    edist ((e n).left x) ((e n).right y)
  obtain ⟨y, hy⟩ := ENNReal.exists_tendsto_zero_of_eventually_exists c
    (fun n => by
      obtain ⟨y⟩ := nonempty_of_isProbabilityMeasure (μ.probability (t n) : Measure (F.Slice (t n)))
      exact ⟨y, ENNReal.add_ne_top.mpr
        ⟨F.wassersteinOnePrimal_kernel_dirac_ne_top hF s (t n) (hst n) y x, edist_ne_top _ _⟩⟩)
    (fun r hr => by
      filter_upwards [μ.eventually_exists_kernel_and_ambient_close F hF atTop s t hst ht
        e hc x hx (show 0 < r / 2 by positivity)] with n hn
      obtain ⟨y, hw, hd⟩ := hn
      refine ⟨y, ?_⟩
      change _ + _ < _
      have hed : edist ((e n).left x) ((e n).right y) < ENNReal.ofReal (r / 2) := by
        rw [edist_dist]
        exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg |>.mpr hd
      have hh := ENNReal.add_lt_add hw hed
      simpa only [← ENNReal.ofReal_add (by positivity : 0 ≤ r / 2)
        (by positivity : 0 ≤ r / 2), add_halves] using hh)
  have hw : Tendsto (fun n => wassersteinOnePrimal
      (F.kernelProbability s (t n) (hst n) (y n))
      (Measure.dirac x).toProbabilityMeasure) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hy
      (fun _ => bot_le) (fun _ => le_self_add)
  have he : Tendsto (fun n => edist ((e n).left x) ((e n).right (y n))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hy
      (fun _ => bot_le) (fun _ => le_add_self)
  refine ⟨y, hw, ?_⟩
  have hd := ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞) |>.comp he
  simpa only [Function.comp_def, ENNReal.toReal_zero, ← dist_edist] using hd
end Bamler.MetricFlow
