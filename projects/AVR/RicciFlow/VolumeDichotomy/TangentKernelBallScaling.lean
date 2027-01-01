/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.TangentStandardFamily

/-! Exact native kernel transport from based parabolic rescalings to the
original flow. The comparison center is an actual scaled support point, and
a radius r in the new metric is exactly radius r/c in the old full slice. -/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy
private local instance {I : Set ℝ} (F : MetricFlow.{u} I) (t : I) :
    BorelSpace (F.Slice t) := F.borelSpace t

/-- Actual native scaled probabilities assign precisely the original mass to
the inverse-scaled ball, including arbitrary original centers. -/
theorem scaled_probability_ball_mass
    {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : ProbabilityMeasure X) (c : ℝ≥0) [NeZero c] (x : ScaledMetric c X) (r : ℝ) :
    ((μ.map (ScaledMetric.mk : X → ScaledMetric c X)) :
      Measure (ScaledMetric c X)).real (Metric.ball x r) =
      (μ : Measure X).real (Metric.ball x.val (r / (c : ℝ))) := by
  have hc : 0 < (c : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (NeZero.ne c))
  change (Measure.map ScaledMetric.mk (μ : Measure X)).real (Metric.ball x r) = _
  rw [Measure.real, Measure.map_apply ScaledMetric.measurable_mk
    Metric.isOpen_ball.measurableSet]
  congr 2
  ext y
  change dist (ScaledMetric.mk y : ScaledMetric c X) x < r ↔ dist y x.val < r / (c : ℝ)
  rw [ScaledMetric.dist_def]
  simpa only [mul_comm] using (lt_div_iff₀ hc).symm

/-- The exact native affine old clock with its original actual support time. -/
def rescaledPointedOldTime {I : Set ℝ} (G : MetricFlow.{u} I) (b : I) (z : G.Slice b)
    (c : ℝ≥0) [NeZero c] (s : (G.rescaledPointedPair b z c).times) :
    (G.pointedPastPair b z).times :=
  parabolicPreTime (s : parabolicTimes (G.pointedPastPair b z).times c (-((c : ℝ)^2*b)))

/-- Forgetting the native scale and intrinsic support gives exactly the
original backward kernel, at the actual affine old time. -/
theorem rescaledPointedPair_map_probability
    {I : Set ℝ} (G : MetricFlow.{u} I) (b : I) (z : G.Slice b)
    (c : ℝ≥0) [NeZero c] (s : (G.rescaledPointedPair b z c).times) :
    (((G.rescaledPointedPair b z c).conjugate.probability s :
      Measure ((G.rescaledPointedPair b z c).flow.Slice s))).map
        (fun y => y.val.val) =
      G.kernel ⟨rescaledPointedOldTime G b z c s, (rescaledPointedOldTime G b z c s).property.1⟩ b
        (rescaledPointedOldTime G b z c s).property.2.le z := by
  have hm : ((G.rescaledPointedPair b z c).conjugate.probability s :
      Measure ((G.rescaledPointedPair b z c).flow.Slice s)) =
      Measure.map ScaledMetric.mk
        ((G.pointedPastPair b z).conjugate.probability (rescaledPointedOldTime G b z c s) :
          Measure ((G.pointedPastPair b z).flow.Slice (rescaledPointedOldTime G b z c s))) := by
    exact congrArg ProbabilityMeasure.toMeasure
      (MetricFlowPair.parabolicRescale_probability (G.pointedPastPair b z) c
        (-((c : ℝ)^2 * b)) s)
  have hforget : Measurable
      (fun y : (G.rescaledPointedPair b z c).flow.Slice s => y.val.val) :=
    (continuous_subtype_val.comp ScaledMetric.continuous_val).measurable
  have hmk : Measurable (ScaledMetric.mk :
      (G.pointedPastPair b z).flow.Slice (rescaledPointedOldTime G b z c s) →
        (G.rescaledPointedPair b z c).flow.Slice s) := by
    have : BorelSpace ((G.pointedPastPair b z).flow.Slice
        (rescaledPointedOldTime G b z c s)) := (G.pointedPastPair b z).flow.borelSpace _
    exact ScaledMetric.measurable_mk
      (X := (G.pointedPastPair b z).flow.Slice (rescaledPointedOldTime G b z c s)) (c := c)
  have hmaps : Measure.map
      (fun y : (G.rescaledPointedPair b z c).flow.Slice s => y.val.val)
      (Measure.map ScaledMetric.mk
        ((G.pointedPastPair b z).conjugate.probability (rescaledPointedOldTime G b z c s) :
          Measure ((G.pointedPastPair b z).flow.Slice (rescaledPointedOldTime G b z c s)))) =
      Measure.map Subtype.val
        ((G.pointedPastPair b z).conjugate.probability (rescaledPointedOldTime G b z c s) :
          Measure ((G.pointedPastPair b z).flow.Slice (rescaledPointedOldTime G b z c s))) :=
    Measure.map_map hforget hmk
  exact (congrArg (Measure.map
    (fun y : (G.rescaledPointedPair b z c).flow.Slice s => y.val.val)) hm).trans
      (hmaps.trans (G.map_pointedPastPair_probability b z (rescaledPointedOldTime G b z c s)))

/-- An actual normalized source ball carries exactly the mass of the old
full-slice kernel ball at the inverse-scaled radius. No probability estimate
or comparison measure is supplied as a premise. -/
theorem rescaledPointedPair_ball_mass
    {I : Set ℝ} (G : MetricFlow.{u} I) (b : I) (z : G.Slice b)
    (c : ℝ≥0) [NeZero c] (s : (G.rescaledPointedPair b z c).times)
    (x : (G.rescaledPointedPair b z c).flow.Slice s) (r : ℝ) :
    (((G.rescaledPointedPair b z c).conjugate.probability s :
      Measure ((G.rescaledPointedPair b z c).flow.Slice s))).real (Metric.ball x r) =
      (G.kernel ⟨rescaledPointedOldTime G b z c s, (rescaledPointedOldTime G b z c s).property.1⟩ b
        (rescaledPointedOldTime G b z c s).property.2.le z).real
          (Metric.ball x.val.val (r / (c : ℝ))) := by
  have hc : 0 < (c : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (NeZero.ne c))
  let μ := ((G.rescaledPointedPair b z c).conjugate.probability s :
    Measure ((G.rescaledPointedPair b z c).flow.Slice s))
  let π := fun y : (G.rescaledPointedPair b z c).flow.Slice s => y.val.val
  have hπ : Measurable π :=
    (continuous_subtype_val.comp ScaledMetric.continuous_val).measurable
  have hpre : π ⁻¹' Metric.ball x.val.val (r/(c : ℝ)) = Metric.ball x r := by
    ext y
    change dist y.val.val x.val.val < r/(c : ℝ) ↔
      (c : ℝ)*dist y.val.val x.val.val < r
    simpa only [mul_comm] using
      (lt_div_iff₀ hc : dist y.val.val x.val.val < r/(c : ℝ) ↔
        dist y.val.val x.val.val*(c : ℝ) < r)
  have hmeasure : Measure.map π μ (Metric.ball x.val.val (r/(c : ℝ))) = μ (Metric.ball x r) :=
    (Measure.map_apply hπ Metric.isOpen_ball.measurableSet).trans (congrArg μ hpre)
  exact (congrArg ENNReal.toReal hmeasure).symm.trans
    (congrArg (fun ν => ν.real (Metric.ball x.val.val (r/(c : ℝ))))
      (rescaledPointedPair_map_probability G b z c s))

end RicciFlow.VolumeDichotomy
