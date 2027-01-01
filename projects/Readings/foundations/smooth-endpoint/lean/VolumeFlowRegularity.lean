/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.MetricComparison
import DifferentialGeometry.Analysis.Integration.Measure.Pullback
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.UniformEquivalence
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Algebra
import DifferentialGeometry.Geometry.Metric.DerivativeScaleENorm
import DifferentialGeometry.Analysis.Parabolic.Energy.Continuity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.VolumeDensity
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Equations.VolumeDensity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Scalar.JointRegularity
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.ProjIcc
import DifferentialGeometry.Analysis.Integration.Measure.Family.CompactSupportContinuity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.Compact
import DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.WithinSmoothness
import DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.ChartBridge
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensityFamily
import DifferentialGeometry.Analysis.Integration.L2.Parametric.FiberInnerSmoothness
import DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.WithinSmoothnessScalar
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.Parameter
import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness

section

/-! # Matching a smooth metric to a prescribed volume -/

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.VolumeNormalization
open Set MeasureTheory DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped _root_.Manifold ContDiff ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Total Riemannian volume, as a real number. -/
def volume (g : SmoothRiemannianMetric I M) : ℝ :=
  (riemannianVolumeMeasure I M g).real univ

/-- The spatially averaged scalar curvature of the metric. -/
def averageScalar (g : SmoothRiemannianMetric I M) : ℝ :=
  (∫ x, metricScalarAt g x ∂riemannianVolumeMeasure I M g) / volume g

/-- The constant multiplying the metric to prescribe its total volume. -/
def factor (V₀ : ℝ) (g : SmoothRiemannianMetric I M) : ℝ :=
  (V₀ / volume g) ^ (2 / (Module.finrank ℝ E : ℝ))

theorem volume_pos [Nonempty M] (g : SmoothRiemannianMetric I M) : 0 < volume g := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  exact measureReal_univ_pos

theorem factor_pos [Nonempty M] {V₀ : ℝ} (hV : 0 < V₀) (g : SmoothRiemannianMetric I M) :
    0 < factor V₀ g :=
  Real.rpow_pos_of_pos (div_pos hV (volume_pos g)) _

/-- The homothetic metric with the prescribed total volume in positive dimension. -/
def metric [Nonempty M] (V₀ : ℝ) (hV : 0 < V₀) (g : SmoothRiemannianMetric I M) :
    SmoothRiemannianMetric I M :=
  scaleMetric (factor V₀ g) (factor_pos hV g) g

theorem volume_scale (g : SmoothRiemannianMetric I M) {c : ℝ} (hc : 0 < c) :
    volume (scaleMetric c hc g) = (Real.sqrt c) ^ Module.finrank ℝ E * volume g := by
  simp only [volume, Measure.real, volume_scale_apply c hc g, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

/-- Prescribing the volume by a single constant gives that exact volume. -/
theorem volume_metric [Nonempty M] (hdim : 0 < Module.finrank ℝ E)
    {V₀ : ℝ} (hV : 0 < V₀) (g : SmoothRiemannianMetric I M) : volume (metric V₀ hV g) = V₀ := by
  let n : ℝ := Module.finrank ℝ E
  have hn : n ≠ 0 := (Nat.cast_pos.mpr hdim).ne'
  have hq : 0 < V₀ / volume g := div_pos hV (volume_pos g)
  rw [metric, volume_scale, factor, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul hq.le, ← Real.rpow_mul hq.le]
  rw [show 2 / n * (1 / 2) * n = 1 by field_simp, Real.rpow_one]
  exact div_mul_cancel₀ _ (volume_pos g).ne'
-- End of volume_metric

/-- The volume factors in an average cancel, leaving the inverse metric scale. -/
theorem averageScalar_scale (g : SmoothRiemannianMetric I M) {c : ℝ} (hc : 0 < c) :
    averageScalar (scaleMetric c hc g) = c⁻¹ * averageScalar g := by
  let d := Module.finrank ℝ E
  have hf : (Real.sqrt c) ^ d ≠ 0 := (pow_pos (Real.sqrt_pos.mpr hc) _).ne'
  simp only [averageScalar, metricScalarAt_scaleMetric, volume_scale, volume_scaleMetric,
    integral_smul_measure, ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    smul_eq_mul, integral_const_mul]
  field_simp [hf, d]
-- End of averageScalar_scale

end DifferentialGeometry.PDE.RicciFlow.VolumeNormalization

end

end

section

/-! # Volumes in a compact metric limit and the round three-sphere -/

noncomputable section
set_option autoImplicit false

namespace RicciFlow.RoundLimitVolume

open MeasureTheory Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A uniform upper bound between two metric quadratic forms bounds the
Riemannian volume of the same set in the two metrics. -/
theorem volume_le_of_metric_bound (g h : SmoothRiemannianMetric I M) {q : ℝ} (hq : 0 < q)
    (hbound : ∀ (x : M) (v : TangentSpace I x), h.inner x v v ≤ q * g.inner x v v)
    (B : Set M) :
    (riemannianVolumeMeasure I M h).real B ≤
      Real.sqrt (q ^ Module.finrank ℝ E) * (riemannianVolumeMeasure I M g).real B := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have h := volumeMeasure_le g h hq hbound B
  rw [Measure.smul_apply, smul_eq_mul] at h
  have htop : ENNReal.ofReal (Real.sqrt (q ^ Module.finrank ℝ E)) * μ B ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ B)
  have hr := ENNReal.toReal_mono htop h
  simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] using hr
-- End of volume_le_of_metric_bound

/-- Uniform upper and lower metric comparisons approaching equality imply
convergence of actual Riemannian volumes on any fixed set of a compact manifold. -/
theorem volume_tendsto_of_metric_bounds {P : Type*} {l : Filter P}
    (g : SmoothRiemannianMetric I M) (h : P → SmoothRiemannianMetric I M)
    (q : P → ℝ) (hq : Tendsto q l (𝓝 1)) (hqpos : ∀ᶠ i in l, 0 < q i)
    (hbounds : ∀ᶠ i in l, ∀ (x : M) (v : TangentSpace I x),
      (h i).inner x v v ≤ q i * g.inner x v v ∧
      g.inner x v v ≤ q i * (h i).inner x v v) (B : Set M) :
    Tendsto (fun i => (riemannianVolumeMeasure I M (h i)).real B) l
      (𝓝 ((riemannianVolumeMeasure I M g).real B)) := by
  let V := (riemannianVolumeMeasure I M g).real B
  let c := fun i => Real.sqrt (q i ^ Module.finrank ℝ E)
  have hc : Tendsto c l (𝓝 1) := by
    simpa only [one_pow, Real.sqrt_one, c] using (hq.pow (Module.finrank ℝ E)).sqrt
  have hupper : Tendsto (fun i => c i * V) l (𝓝 V) := by
    simpa only [one_mul] using hc.mul_const V
  have hlower : Tendsto (fun i => V / c i) l (𝓝 V) := by
    have h : Tendsto (fun i => V / c i) l (𝓝 (V / 1)) :=
      Tendsto.div tendsto_const_nhds hc one_ne_zero
    simpa only [div_one] using h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper
  · filter_upwards [hqpos, hbounds] with i hi hb
    apply (div_le_iff₀ (Real.sqrt_pos.2 (pow_pos hi _))).2
    rw [mul_comm]
    exact volume_le_of_metric_bound (h i) g hi (fun x v => (hb x v).2) B
  · filter_upwards [hqpos, hbounds] with i hi hb
    exact volume_le_of_metric_bound g (h i) hi (fun x v => (hb x v).1) B
-- End of volume_tendsto_of_metric_bounds

/-- In dimension three, scaling the metric by a positive number multiplies real
Riemannian volume by the cube of its square root. -/
theorem real_volume_scale_three (hdim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) {c : ℝ} (hc : 0 < c) (B : Set M) :
    (riemannianVolumeMeasure I M (scaleMetric c hc g)).real B =
      (Real.sqrt c) ^ 3 * (riemannianVolumeMeasure I M g).real B := by
  simp only [Measure.real, volume_scale_apply c hc g, hdim, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
-- End of real_volume_scale_three

section ComparisonMaps

variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [I.Boundaryless]

private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- Once the comparison maps are diffeomorphisms, uniform convergence as
quadratic forms identifies the rescaled total volumes on the original
three-manifold with the total Riemannian volume of the limit. -/
theorem rescaled_total_volume_of_comparison_maps {P : Type*} {l : Filter P}
    (hdim : Module.finrank ℝ E = 3) (g : P → SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric I N) (Q : P → ℝ) (hQ : ∀ i, 0 < Q i)
    (Φ : P → N ≃ₘ⟮I, I⟯ M) (q : P → ℝ) (hq : Tendsto q l (𝓝 1))
    (hqpos : ∀ᶠ i in l, 0 < q i)
    (hbounds : ∀ᶠ i in l, ∀ (x : N) (v : TangentSpace I x),
      let k := Diffeomorph.pullbackMetric (scaleMetric (Q i) (hQ i) (g i)) (Φ i)
      k.inner x v v ≤ q i * h.inner x v v ∧ h.inner x v v ≤ q i * k.inner x v v) :
    Tendsto (fun i => Real.sqrt (Q i) ^ 3 * (riemannianVolumeMeasure I M (g i)).real univ) l
      (𝓝 ((riemannianVolumeMeasure I N h).real univ)) := by
  let k := fun i => Diffeomorph.pullbackMetric (scaleMetric (Q i) (hQ i) (g i)) (Φ i)
  have hlimit := volume_tendsto_of_metric_bounds h k q hq hqpos hbounds univ
  apply hlimit.congr fun i => ?_
  change (riemannianVolumeMeasure I N (Diffeomorph.pullbackMetric _ (Φ i))).real univ = _
  rw [← real_volume_scale_three hdim (g i) (hQ i) univ]
  simp only [Measure.real, riemannianVolumeMeasure_pullback,
    Measure.map_apply (Φ i).symm.continuous.measurable MeasurableSet.univ, preimage_univ]
-- End of rescaled_total_volume_of_comparison_maps

end ComparisonMaps

/-- The radial integral arising from the area of concentric two-spheres on
the round three-sphere in colatitude coordinates. -/
theorem round_three_radial_integral (a : ℝ) :
    (∫ θ in (0 : ℝ)..Real.pi, (4 * Real.pi * a ^ 3) * Real.sin θ ^ 2) =
      2 * Real.pi ^ 2 * a ^ 3 := by
  rw [intervalIntegral.integral_const_mul, integral_sin_sq]
  simp only [Real.sin_zero, Real.sin_pi]
  ring
-- End of round_three_radial_integral

end RicciFlow.RoundLimitVolume

end

end

section

/-! # Changing a smooth limiting family to a prescribed volume

Scaling a metric multiplies volume by a power of the scale. A relative
quadratic-form error therefore controls its volume scale with the same order
of error. The scale is constant in space, so higher spatial derivatives obey
the same fixed-gauge decay estimates after normalization.
-/

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.VolumeNormalization

open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Integral.Measure
open scoped _root_.Topology _root_.Manifold ContDiff Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M]

/-- A constant preliminary change of scale is cancelled exactly by matching
to a prescribed volume in any positive dimension. -/
theorem factor_scaleMetric (hdim : 0 < Module.finrank ℝ E) {V : ℝ} (hV : 0 < V)
    (g : SmoothRiemannianMetric I M) {c : ℝ} (hc : 0 < c) :
    factor V (scaleMetric c hc g) = c⁻¹ * factor V g := by
  let n := Module.finrank ℝ E
  have hn : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hdim).ne'
  have hpow : ((Real.sqrt c) ^ n) ^ (2 / (n : ℝ)) = c := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.sqrt_nonneg _),
      show (n : ℝ) * (2 / n) = 2 by field_simp, Real.rpow_two, Real.sq_sqrt hc.le]
  have heq : V / ((Real.sqrt c) ^ n * volume g) = (V / volume g) / (Real.sqrt c) ^ n := by
    ring
  rw [factor, volume_scale, heq, Real.div_rpow (div_pos hV (volume_pos g)).le
    (pow_nonneg (Real.sqrt_nonneg _) n), hpow]
  dsimp only [factor, n]
  ring

/-- Matching a prescribed volume removes an arbitrary positive homothety. -/
theorem metric_scaleMetric (hdim : 0 < Module.finrank ℝ E) {V : ℝ} (hV : 0 < V)
    (g : SmoothRiemannianMetric I M) {c : ℝ} (hc : 0 < c) :
    metric V hV (scaleMetric c hc g) = metric V hV g := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  simp only [metric, scaleMetric_inner, factor_scaleMetric hdim hV g hc]
  field_simp

/-- A larger quadratic form has greater volume and needs a smaller
multiplicative factor to reach a given volume. -/
theorem factor_antitone_of_metric_le (hdim : 0 < Module.finrank ℝ E) {V : ℝ} (hV : 0 < V)
    {g h : SmoothRiemannianMetric I M}
    (hle : ∀ (x : M) (v : TangentSpace I x), g.inner x v v ≤ h.inner x v v) :
    factor V h ≤ factor V g := by
  have hvol : volume g ≤ volume h := by
    have hv := _root_.RicciFlow.RoundLimitVolume.volume_le_of_metric_bound h g zero_lt_one
      (fun x v => by simpa only [one_mul] using hle x v) univ
    change volume g ≤ Real.sqrt (1 ^ Module.finrank ℝ E) * volume h at hv
    simpa only [one_pow, Real.sqrt_one, one_mul] using hv
  apply Real.rpow_le_rpow (div_pos hV (volume_pos h)).le _ (by positivity)
  exact div_le_div_of_nonneg_left hV.le (volume_pos g) hvol

/-- The relative error in the volume factor is at most twice the relative
quadratic-form error once the latter is at most one half. -/
theorem abs_factor_sub_le (hdim : 0 < Module.finrank ℝ E) {V : ℝ} (hV : 0 < V)
    {g h : SmoothRiemannianMetric I M} {δ : ℝ} (hδ : 0 ≤ δ) (hsmall : δ ≤ 1 / 2)
    (he : ∀ (x : M) (v : TangentSpace I x),
      |g.inner x v v - h.inner x v v| ≤ δ * h.inner x v v) :
    |factor V g - factor V h| ≤ 2 * factor V h * δ := by
  have hp : 0 < 1 - δ := by linarith
  have hq : 0 < 1 + δ := by linarith
  have hLo : ∀ x v, (scaleMetric (1 - δ) hp h).inner x v v ≤ g.inner x v v := by
    intro x v
    rw [scaleMetric_inner]
    linarith only [(abs_le.mp (he x v)).1]
  have hHi : ∀ x v, g.inner x v v ≤ (scaleMetric (1 + δ) hq h).inner x v v := by
    intro x v
    rw [scaleMetric_inner]
    linarith only [(abs_le.mp (he x v)).2]
  have hg := factor_antitone_of_metric_le hdim hV hLo
  have hf := factor_antitone_of_metric_le hdim hV hHi
  rw [factor_scaleMetric hdim hV h hp, ← div_eq_inv_mul] at hg
  rw [factor_scaleMetric hdim hV h hq, ← div_eq_inv_mul] at hf
  have hh := (factor_pos hV h).le
  rw [abs_le]
  constructor
  · have hfg := (div_le_iff₀ hq).mp hf
    by_cases hgh : factor V h ≤ factor V g
    · nlinarith only [hgh, mul_nonneg hh hδ]
    · nlinarith only [hfg, mul_le_mul_of_nonneg_right (le_of_not_ge hgh) hδ,
        mul_nonneg hh hδ]
  · have hg' := (le_div_iff₀ hp).mp hg
    by_cases hgh : factor V h ≤ factor V g
    · nlinarith only [hg', mul_le_mul_of_nonneg_right hsmall (sub_nonneg.mpr hgh)]
    · nlinarith only [le_of_not_ge hgh, mul_nonneg hh hδ]


-- End of abs_factor_sub_le

/-- The volume factor is continuous on the whole carrier, including the
initial time. Continuity of the metric coefficients suffices at an endpoint. -/
theorem continuousOn_factor_of_metricFamilySmoothOn
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M} (hg : MetricFamilySmoothOn D g)
    {V : ℝ} (hV : 0 < V) :
    ContinuousOn (fun t => factor V (g t)) D.carrier := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  have hc : ContinuousOn (fun s => volume (g s)) D.carrier := by
    have h := continuousOn_integral_riemannianVolumeMeasure_of_compact_support
      g hg.chartGramMatrix_continuousOn_carrier (fun _ _ => (1 : ℝ)) continuousOn_const
      isCompact_univ (fun _ _ _ hx => (hx (mem_univ _)).elim)
    simpa only [volume, integral_const, smul_eq_mul, mul_one] using h
  intro t ht
  exact (continuousWithinAt_const.div (hc t ht) (volume_pos _).ne').rpow_const
    (Or.inl (div_pos hV (volume_pos _)).ne')

/-- Matching a metric to its own volume fixes the metric. -/
theorem metric_own_volume (g : SmoothRiemannianMetric I M) :
    metric (volume g) (volume_pos g) g = g := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  simp only [metric, scaleMetric_inner, factor, div_self (volume_pos g).ne', Real.one_rpow, one_mul]

variable [CompleteSpace E]

/-- A uniform order-zero error in any fixed metric gives the same rate of
error for the volume factor. The parameter may approach infinity, a finite
singular time, or any other filter. -/
theorem exists_factor_error_of_metric_error {P : Type*} {l : Filter P}
    (hdim : 0 < Module.finrank ℝ E) {V : ℝ} (hV : 0 < V)
    (g : P → SmoothRiemannianMetric I M) (L ref : SmoothRiemannianMetric I M)
    {e : P → ℝ} (he : Tendsto e l (𝓝 0)) (hn : ∀ᶠ s in l, 0 ≤ e s)
    {A : ℝ} (hA : 0 ≤ A) (h : ∀ᶠ s in l, ∀ x, metricDerivNorm 0 (g s) L ref x ≤ A * e s) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ s in l, |factor V (g s) - factor V L| ≤ B * e s := by
  obtain ⟨C, hC⟩ := equivOn_compact isCompact_univ L ref
  let n : ℝ := Module.finrank ℝ E
  let d := n * A * C
  have hC0 : 0 ≤ C := zero_le_one.trans hC.1
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hd : 0 ≤ d := mul_nonneg (mul_nonneg hn0 hA) hC0
  have hde : Tendsto (fun s => d * e s) l (𝓝 0) := by simpa only [mul_zero] using he.const_mul d
  refine ⟨2 * factor V L * d, mul_nonneg (mul_nonneg (by norm_num) (factor_pos hV L).le) hd, ?_⟩
  filter_upwards [h, hn, hde.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))]
    with s hs hns hds
  have hrel (x : M) (u : TangentSpace I x) :
      |(g s).inner x u u - L.inner x u u| ≤ (d * e s) * L.inner x u u := by
    have hcomp := (hC.2 x (mem_univ x) u).2
    have href : 0 ≤ ref.inner x u u := metric_inner_self_nonneg ref x u
    have hdiff := metricQuadFormDiff_le_metricDerivNorm (g s) L ref x u
    change |(g s).inner x u u - L.inner x u u| ≤ n * metricDerivNorm 0 (g s) L ref x *
      ref.inner x u u at hdiff
    calc _ ≤ n * metricDerivNorm 0 (g s) L ref x * ref.inner x u u := hdiff
         _ ≤ (n * (A * e s)) * (C * L.inner x u u) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hs x) hn0) hcomp href
                (mul_nonneg hn0 (mul_nonneg hA hns))
         _ = _ := by dsimp only [d]; ring
  exact (abs_factor_sub_le hdim hV (mul_nonneg hd hns) hds.le hrel).trans_eq (by ring)

/-- The normalized metric converges with the same rate at order m whenever
the order-zero error decays at least as fast. All derivatives and norms are in
one fixed reference connection and metric. -/
theorem exists_normalized_error_of_metric_errors {P : Type*} {l : Filter P}
    (hdim : 0 < Module.finrank ℝ E) {V : ℝ} (hV : 0 < V)
    (g : P → SmoothRiemannianMetric I M) (L ref : SmoothRiemannianMetric I M)
    {e f : P → ℝ} (he : Tendsto e l (𝓝 0)) (hn : ∀ᶠ s in l, 0 ≤ e s)
    (hef : ∀ᶠ s in l, e s ≤ f s) {A : ℝ} (hA : 0 ≤ A)
    (h0 : ∀ᶠ s in l, ∀ x, metricDerivNorm 0 (g s) L ref x ≤ A * e s)
    (m : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hm : ∀ᶠ s in l, ∀ x, metricDerivNorm m (g s) L ref x ≤ B * f s) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ᶠ s in l, ∀ x,
      metricDerivNorm m (metric V hV (g s)) (metric V hV L) ref x ≤ Q * f s := by
  obtain ⟨C, hC, hcf⟩ := exists_factor_error_of_metric_error hdim hV g L ref he hn hA h0
  obtain ⟨J, hJ⟩ := metricCovDerivNorm_bddOn isCompact_univ m L ref
  have hz : Tendsto (fun s => C * e s) l (𝓝 0) := by simpa only [mul_zero] using he.const_mul C
  have hc := factor_pos hV L
  let Q := (factor V L + 1) * B + C * max J 0
  refine ⟨Q, add_nonneg (mul_nonneg (by linarith only [hc]) hB)
    (mul_nonneg hC (le_max_right _ _)), ?_⟩
  filter_upwards [hn, hef, hm, hcf, hz.eventually (gt_mem_nhds zero_lt_one)]
    with s hns hfe hms hcs hs
  intro x
  have hscale : factor V (g s) ≤ factor V L + 1 := by linarith only [(abs_le.mp hcs).2, hs]
  have htriangle := metricDerivNorm_triangle m (metric V hV (g s))
    (scaleMetric (factor V (g s)) (factor_pos hV _) L) (metric V hV L) ref x
  rw [metric, metricDerivNorm_scaleMetric_both_left, metric,
    metricDerivNorm_scaleMetric_same_metric] at htriangle
  have hJ' := (hJ x (mem_univ x)).trans (le_max_left J 0)
  have hd : 0 ≤ metricDerivNorm m (g s) L ref x := Real.sqrt_nonneg _
  have hl : 0 ≤ metricCovDerivNorm m L ref x := Real.sqrt_nonneg _
  calc _ ≤ factor V (g s) * metricDerivNorm m (g s) L ref x +
              |factor V (g s) - factor V L| * metricCovDerivNorm m L ref x := htriangle
       _ ≤ (factor V L + 1) * (B * f s) + (C * f s) * max J 0 :=
            add_le_add (mul_le_mul hscale (hms x) hd (by linarith only [hc]))
              (mul_le_mul (hcs.trans (mul_le_mul_of_nonneg_left hfe hC)) hJ' hl
                (mul_nonneg hC (hns.trans hfe)))
       _ = _ := by dsimp only [Q]; ring

-- End of exists_normalized_error_of_metric_errors

end DifferentialGeometry.PDE.RicciFlow.VolumeNormalization

end

end

section

/-!
# Actual Ricci-flow volume density and compact first variation

The fixed-reference density evolves by the scalar curvature of the actual
Levi-Civita metric. Compact integration uses the genuine Riemannian measure.
The metric PDE adapter needs regularity only on an open time neighborhood;
the structured solution corollary derives that regularity from `IsSolutionOn`.
All derivatives occur at regular, interior times. No orientation is needed.

The final corollary applies to the Riemannian measure of the entire compact
manifold for any boundaryless model, including a product model.
-/

noncomputable section
open Bundle Set
open scoped _root_.Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor.Coordinates MeasureTheory

namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : RealTimeInterval}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual fixed-reference volume density of an actual Ricci-flow solution. -/
theorem hasDerivAt_riemannianVolumeDensity_of_isSolutionOn [SigmaCompactSpace M]
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (q : SmoothRiemannianMetric I M) {t : ℝ} (ht : t ∈ D.regular) (x : M) :
    HasDerivAt (fun s => riemannianVolumeDensity q (S.base.metric s) x)
      (-S.scalar t x * riemannianVolumeDensity q (S.base.metric t) x) t := by
  have hx : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) x
  have hd := hasDerivAt_chartDensity_of_isSolutionOn S hS ht x hx
  have heq (s : ℝ) : riemannianVolumeDensity q (S.base.metric s) x =
      chartDensity (S.base.metric s) x x / chartDensity q x x :=
    riemannianVolumeDensity_apply_of_mem_chart_source q (S.base.metric s) x
      (mem_chart_source H x)
  simp only [heq]
  exact (hd.div_const (chartDensity q x x)).congr_deriv (by ring)

-- End of hasDerivAt_riemannianVolumeDensity_of_isSolutionOn

/-- Actual local Ricci metric PDE supplies the scalar term in compact first variation. -/
theorem hasDerivAt_riemannianIntegral_of_ricciFlow [I.Boundaryless] [CompactSpace M]
    {g : ℝ → SmoothRiemannianMetric I M} {f : ℝ → M → ℝ} {U : Set ℝ} {t : ℝ}
    (hU : IsOpen U) (ht : t ∈ U)
    (hg : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (g p.1) α p.2 i j)
        (U ×ˢ (trivializationAt E (TangentSpace I) α).baseSet))
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => f p.1 p.2) (U ×ˢ univ))
    (hpde : ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun s => (g s).inner x v w) (-2 * ricciTensor (g t) x v w) t) :
    HasDerivAt (fun s => ∫ x, f s x ∂riemannianVolumeMeasure I M (g s))
      (∫ x, deriv (fun s => f s x) t - metricScalarAt (g t) x * f t x
        ∂riemannianVolumeMeasure I M (g t)) t := by
  have h := first_var_joint hU ht hg hf
  apply h.congr_deriv
  apply integral_congr_ae
  filter_upwards with x
  rw [traceTimeDerivMetric_eq_neg_two_scalar_of_ricciFlow g hpde x]
  ring

/-- The structured actual solution supplies both metric regularity and the PDE. -/
theorem hasDerivAt_riemannianIntegral_of_isSolutionOn [I.Boundaryless] [CompactSpace M]
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {f : ℝ → M → ℝ} {U : Set ℝ} {t : ℝ}
    (hU : IsOpen U) (hUD : U ⊆ D.regular) (ht : t ∈ U)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => f p.1 p.2) (U ×ˢ univ)) :
    HasDerivAt (fun s => ∫ x, f s x ∂riemannianVolumeMeasure I M (S.base.metric s))
      (∫ x, deriv (fun s => f s x) t - S.scalar t x * f t x
        ∂riemannianVolumeMeasure I M (S.base.metric t)) t := by
  apply hasDerivAt_riemannianIntegral_of_ricciFlow hU ht
    (fun α i j => MetricFamilySmoothOn.chartGramMatrix_contDiffOn
      (G := S.family) hS.smoothMetric hUD α i j) hf
  intro x v w
  simpa only [SolutionOn.ricciAt, SolutionFamily.ricciAt,
    metricRicciAt_apply_eq_ricciTensor, SolutionOn.family_metric] using
    metricDerivAt S hS ⟨t, hUD ht⟩ x v w

-- End of hasDerivAt_riemannianIntegral_of_isSolutionOn

/-- The actual total Riemannian volume has derivative minus the integral of
scalar curvature. This applies to arbitrary real finite-dimensional models. -/
theorem hasDerivAt_real_volume_of_ricci_flow [I.Boundaryless] [CompactSpace M]
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S) {t : ℝ} (ht : t ∈ D.regular) :
    HasDerivAt (fun s => (riemannianVolumeMeasure I M (S.base.metric s)).real univ)
      (-(∫ x, S.scalar t x ∂riemannianVolumeMeasure I M (S.base.metric t))) t := by
  have h := hasDerivAt_riemannianIntegral_of_isSolutionOn S hS D.regular_isOpen Subset.rfl ht
    (f := fun _ _ => (1 : ℝ)) contMDiffOn_const
  simpa only [deriv_const, zero_sub, mul_one, integral_neg, integral_const,
    Measure.restrict_univ, smul_eq_mul, Measure.real_def] using h
-- End of hasDerivAt_real_volume_of_ricci_flow

end DifferentialGeometry.PDE.RicciFlow

end

end

section

/-! # Smoothness of integrals and the volume-normalized clock -/

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.VolumeNormalization

open Set MeasureTheory DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] {D : RealTimeInterval}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Integrating a jointly smooth scalar against the evolving Riemannian
measure of a closed Ricci flow gives a smooth function of every regular
time. The derivative integrates ∂ₜf − Rf, itself a jointly smooth scalar. -/
theorem contDiffOn_riemannianIntegral (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {f : ℝ → M → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => f p.1 p.2)
      (D.regular ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun t => ∫ x, f t x ∂riemannianVolumeMeasure I M (S.base.metric t))
      D.regular := by
  let measureAt (t : ℝ) := riemannianVolumeMeasure I M (S.base.metric t)
  let evolution (F : ℝ → M → ℝ) (t : ℝ) (x : M) := deriv (fun r => F r x) t - S.scalar t x * F t x
  have hstep {F : ℝ → M → ℝ}
      (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => F p.1 p.2)
        (D.regular ×ˢ univ)) :
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => evolution F p.1 p.2)
        (D.regular ×ˢ univ) := by
    apply ContMDiffOn.sub _ ((scalar_joint S hS).mul hF)
    intro p hp
    have hlocal := hF.contMDiffAt ((D.regular_isOpen.prod isOpen_univ).mem_nhds hp)
    exact (timeDeriv_smoothAt hlocal (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).contMDiffWithinAt
  have hd {F : ℝ → M → ℝ}
      (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => F p.1 p.2)
        (D.regular ×ˢ univ)) (t : ℝ) (ht : t ∈ D.regular) :
      HasDerivAt (fun r => ∫ x, F r x ∂measureAt r) (∫ x, evolution F t x ∂measureAt t) t :=
    hasDerivAt_riemannianIntegral_of_isSolutionOn S hS D.regular_isOpen Subset.rfl ht hF
  apply contDiffOn_infty.mpr
  intro k
  induction k generalizing f with
  | zero =>
    exact contDiffOn_zero.mpr (fun t ht => (hd hf t ht).continuousAt.continuousWithinAt)
  | succ k ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen D.regular_isOpen]
    refine ⟨fun t ht => (hd hf t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact (ih (hstep hf)).congr fun t ht => (hd hf t ht).deriv
-- End of contDiffOn_riemannianIntegral

/-- The actual volume and its prescribed-volume multiplier are smooth
throughout the regular time interval. -/
theorem contDiffOn_volume (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S) :
    ContDiffOn ℝ ∞ (fun t => volume (S.base.metric t)) D.regular := by
  have h := contDiffOn_riemannianIntegral S hS (f := fun _ _ => (1 : ℝ)) contMDiffOn_const
  simpa only [volume, integral_const, smul_eq_mul, mul_one] using h
-- End of contDiffOn_volume

variable [Nonempty M]
/-- Smoothness of the positive volume multiplier in ordinary time. -/
theorem contDiffOn_factor (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {V₀ : ℝ} (hV : 0 < V₀) :
    ContDiffOn ℝ ∞ (fun t => factor V₀ (S.base.metric t)) D.regular := by
  have h : ContDiffOn ℝ ∞ (fun t => V₀ / volume (S.base.metric t)) D.regular :=
    contDiffOn_const.div (contDiffOn_volume S hS) (fun t _ => (volume_pos _).ne')
  exact h.rpow_const_of_ne fun t _ => (div_pos hV (volume_pos _)).ne'
-- End of contDiffOn_factor

/-- A time change satisfying t′ = b(t) is smooth wherever b is smooth.
The first derivative gives continuity, and each further derivative follows
by composing b with the preceding differentiability order of t. -/
theorem contDiffOn_of_hasDerivAt_comp {U V : Set ℝ} (hU : IsOpen U)
    {t b : ℝ → ℝ} (hb : ContDiffOn ℝ ∞ b V)
    (hm : MapsTo t U V) (hd : ∀ s ∈ U, HasDerivAt t (b (t s)) s) :
    ContDiffOn ℝ ∞ t U := by
  apply contDiffOn_infty.mpr
  intro k
  induction k with
  | zero => exact contDiffOn_zero.mpr fun s hs => (hd s hs).continuousAt.continuousWithinAt
  | succ k ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen hU]
    refine ⟨fun s hs => (hd s hs).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact ((hb.of_le (by simp : (k : ℕ∞ω) ≤ ∞)).comp ih hm).congr fun s hs => (hd s hs).deriv
-- End of contDiffOn_of_hasDerivAt_comp

/-- Joint smoothness of the normalized metric on a clock whose observation
time has the reciprocal volume factor as derivative. Continuity of the actual
tensor extends to the entire carrier, including its initial time. -/
theorem metricFamilySmoothOn_normalized (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {V₀ : ℝ} (hV : 0 < V₀) {J : RealTimeInterval} {t : ℝ → ℝ}
    (ht : Continuous t) (hm : MapsTo t J.carrier D.carrier)
    (hr : MapsTo t J.regular D.regular)
    (hd : ∀ τ ∈ J.regular, HasDerivAt t (factor V₀ (S.base.metric (t τ)))⁻¹ τ) :
    MetricFamilySmoothOn J (fun τ => metric V₀ hV (S.base.metric (t τ))) := by
  let a (s : ℝ) := factor V₀ (S.base.metric s)
  have ha : ContDiffOn ℝ ∞ a D.regular := contDiffOn_factor S hS hV
  have hf := contDiffOn_of_hasDerivAt_comp J.regular_isOpen
    (ha.inv (fun s _ => (factor_pos hV (S.base.metric s)).ne')) hr hd
  have hb := ha.comp hf hr
  have hc : ContinuousOn (fun τ => a (t τ)) J.carrier :=
    (continuousOn_factor_of_metricFamilySmoothOn hS.smoothMetric hV).comp ht.continuousOn hm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x v w
    exact hb.mul ((hS.smoothMetric.coeff x v w).comp hf hr)
  · intro x v w
    exact hc.mul ((hS.smoothMetric.coeff_cont x v w).comp ht.continuousOn hm)
  · have htime := tensor0SFamilyContinuousOnSet.comp_time hS.smoothMetric.metricTensor_cont ht hm
    have hparam : Continuous (fun p : {τ : ℝ // τ ∈ J.carrier} × M => a (t p.1)) :=
      hc.domRestrict.comp continuous_fst
    have h := tensor0SFamilyContinuousOnSet.smul (f := fun τ _ => a (t τ)) hparam htime
    have heq (s : ℝ) (x : M) : metricTensorField (metric V₀ hV (S.base.metric s)) x =
        a s • metricTensorField (S.base.metric s) x := by
      ext v
      simp only [metric, metricTensorField_apply, scaleMetric_inner, Tensor0SSpace.smul_apply,
        smul_eq_mul, a]
    simpa only [heq] using! h
  · intro Idx _ frame U hframe i j
    have hfst : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Prod.fst : ℝ × M → ℝ)
        (J.regular ×ˢ U) := contMDiff_fst.contMDiffOn
    have hfstMap : MapsTo (Prod.fst : ℝ × M → ℝ) (J.regular ×ˢ U) J.regular := fun _ h => h.1
    have htime := hf.contMDiffOn.comp hfst hfstMap
    have hscale := hb.contMDiffOn.comp hfst hfstMap
    have htmap : MapsTo (fun p : ℝ × M => (t p.1, p.2)) (J.regular ×ˢ U) (D.regular ×ˢ U) :=
      fun _ h => ⟨hr h.1, h.2⟩
    have hpair := (hS.smoothMetric.frameCompSmooth frame hframe i j).comp
      (htime.prodMk contMDiff_snd.contMDiffOn) htmap
    exact hscale.mul hpair
-- End of metricFamilySmoothOn_normalized

end DifferentialGeometry.PDE.RicciFlow.VolumeNormalization

end

end

section

/-! # The time obtained by integrating the volume scale

A continuous positive speed with a positive limit on the initial half-line
gives an unbounded, strictly increasing accumulated clock. Its inverse takes
every normalized time back to a unique logarithmic time and has the reciprocal
derivative. Extending the speed by its initial value to the negative half-line
lets us use an ordinary order isomorphism of the real line, including a
two-sided derivative for its extension at zero.
-/

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.VolumeNormalization

open Set Filter MeasureTheory
open scoped _root_.Topology Interval

/-- Normalized time elapsed since any chosen zero of logarithmic time. -/
def clock (c : ℝ → ℝ) (s : ℝ) : ℝ := ∫ r in 0..s, c r

/-- A positive limiting speed bounds the actual speed below on the whole
initial half-line if it is continuous and positive there. -/
theorem exists_clock_speed_lower_bound {c : ℝ → ℝ} {k : ℝ}
    (hc : ContinuousOn c (Ici 0)) (hp : ∀ s ≥ 0, 0 < c s)
    (hk : 0 < k) (hc' : Tendsto c atTop (𝓝 k)) :
    ∃ b : ℝ, 0 < b ∧ ∀ s ≥ 0, b ≤ c s := by
  obtain ⟨s, hs⟩ := eventually_atTop.mp (hc'.eventually (lt_mem_nhds (by linarith : k / 2 < k)))
  let S := max 0 s
  have hS : 0 ≤ S := le_max_left _ _
  obtain ⟨y, hy, hy'⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hS)
    (hc.mono (Icc_subset_Ici_self : Icc 0 S ⊆ Ici 0))
  refine ⟨min (c y) (k / 2), lt_min (hp y hy.1) (half_pos hk), fun r hr => ?_⟩
  by_cases h : r ≤ S
  · exact (min_le_left _ _).trans (hy' ⟨hr, h⟩)
  · exact (min_le_right _ _).trans (hs r ((le_max_right 0 s).trans (le_of_not_ge h))).le

/-- The time change and its inverse. The order isomorphism agrees on all
nonnegative inputs with the integral of the original, unextended speed. -/
theorem exists_clock_orderIso {c : ℝ → ℝ} {k : ℝ}
    (hc : ContinuousOn c (Ici 0)) (hp : ∀ s ≥ 0, 0 < c s)
    (hk : 0 < k) (hc' : Tendsto c atTop (𝓝 k)) :
    ∃ θ : ℝ ≃o ℝ, θ 0 = 0 ∧ (∀ s ≥ 0, θ s = clock c s) ∧
      (∀ s ≥ 0, HasDerivAt θ (c s) s) ∧
      (∀ τ ≥ 0, HasDerivAt θ.symm (c (θ.symm τ))⁻¹ τ) ∧
      Tendsto θ atTop atTop ∧ Tendsto θ.symm atTop atTop := by
  classical
  let v (s : ℝ) := c (max s 0)
  let F (s : ℝ) := ∫ r in 0..s, v r
  have hv : Continuous v := hc.comp_continuous (continuous_id.max continuous_const)
    (fun s => le_max_right s 0)
  have hd (s : ℝ) : HasDerivAt F (v s) s :=
    intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable 0 s)
      hv.stronglyMeasurable.stronglyMeasurableAtFilter hv.continuousAt
  obtain ⟨b, hb, hbnd⟩ := exists_clock_speed_lower_bound hc hp hk hc'
  have hm : StrictMono F := strictMono_of_deriv_pos fun s => by
    rw [(hd s).deriv]
    exact hp _ (le_max_right s 0)
  have hlow : Monotone (fun s => F s - b * s) := by
    apply monotone_of_deriv_nonneg
    · exact fun s => ((hd s).sub ((hasDerivAt_id s).const_mul b)).differentiableAt
    · intro s
      have he : HasDerivAt (fun r => F r - b * r) (v s - b) s := by
        simpa only [Pi.sub_def, id_eq, mul_one] using (hd s).sub ((hasDerivAt_id s).const_mul b)
      rw [he.deriv]
      simpa using sub_nonneg.mpr (hbnd _ (le_max_right s 0))
  have hF0 : F 0 = 0 := by simp [F]
  have hsurj : Function.Surjective F := by
    intro τ
    let R := (|τ| + 1) / b
    have hR : 0 ≤ R := div_nonneg (by positivity) hb.le
    have hbR : b * R = |τ| + 1 := by dsimp only [R]; field_simp
    have h1 := hlow (neg_nonpos.mpr hR)
    have h2 := hlow hR
    change F (-R) - b * (-R) ≤ F 0 - b * 0 at h1
    change F 0 - b * 0 ≤ F R - b * R at h2
    rw [hF0, mul_zero, sub_zero, mul_neg, hbR] at h1
    rw [hF0, mul_zero, sub_zero, hbR] at h2
    exact intermediate_value_univ₂ (continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt)
      (continuous_const (y := τ)) (by linarith only [h1, neg_abs_le τ])
      (by linarith only [h2, le_abs_self τ])
  let θ := hm.orderIsoOfSurjective F hsurj
  have hθ0 : θ 0 = 0 := hF0
  have hθd (s : ℝ) (hs : 0 ≤ s) : HasDerivAt θ (c s) s := by
    change HasDerivAt F (c s) s
    simpa only [v, max_eq_left hs] using hd s
  refine ⟨θ, hθ0, ?_, hθd, ?_, θ.tendsto_atTop, θ.symm.tendsto_atTop⟩
  · intro s hs
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hs] at hr
    exact congrArg c (max_eq_left hr.1)
  · intro τ hτ
    have hs : 0 ≤ θ.symm τ := θ.le_iff_le.mp (by simpa only [hθ0, θ.apply_symm_apply] using hτ)
    exact HasDerivAt.of_local_left_inverse θ.symm.continuous.continuousAt
      (hθd _ hs) (hp _ hs).ne' (.of_forall θ.apply_symm_apply)


-- End of exists_clock_orderIso

/-- Finite positive limiting scale also bounds elapsed normalized time above
by a fixed multiple of elapsed logarithmic time. An exponential error in the
latter clock is therefore exponential in the former. -/
theorem exists_clock_linear_upper {c : ℝ → ℝ} {k : ℝ}
    (hc : ContinuousOn c (Ici 0)) (hk : 0 < k) (hc' : Tendsto c atTop (𝓝 k)) :
    ∃ A : ℝ, 0 < A ∧ ∀ s ≥ 0, clock c s ≤ A * s := by
  obtain ⟨s, hs⟩ := eventually_atTop.mp (hc'.eventually (gt_mem_nhds
    (show k < k + 1 by linarith)))
  let S := max 0 s
  have hS : 0 ≤ S := le_max_left _ _
  obtain ⟨y, _, hy⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hS)
    (hc.mono (Icc_subset_Ici_self : Icc 0 S ⊆ Ici 0))
  let A := max (c y) (k + 1)
  have hA : 0 < A := (by linarith only [hk] : 0 < k + 1).trans_le (le_max_right _ _)
  have hb (r : ℝ) (hr : 0 ≤ r) : c r ≤ A := by
    by_cases h : r ≤ S
    · exact (hy ⟨hr, h⟩).trans (le_max_left _ _)
    · exact (hs r ((le_max_right 0 s).trans (le_of_not_ge h))).le.trans (le_max_right _ _)
  refine ⟨A, hA, fun r hr => ?_⟩
  have hci : IntervalIntegrable c MeasureTheory.volume 0 r :=
    (hc.mono (by rw [uIcc_of_le hr]; exact Icc_subset_Ici_self)).intervalIntegrable
  have hi := intervalIntegral.integral_mono_on hr hci (intervalIntegrable_const (c := A))
    (fun z hz => hb z hz.1)
  simpa only [clock, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm r A] using hi

end DifferentialGeometry.PDE.RicciFlow.VolumeNormalization

end

end

section

/-! # Recovering ordinary Ricci flow from its volume normalization -/

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.VolumeNormalization

open Set Filter MeasureTheory DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff _root_.Topology Interval

/-- On each compact window starting from zero, the positive integrating factor
b = exp(−∫r) gives an actual strictly increasing clock with speed b and an
inverse with derivative 1/b. Here r includes the dimension factor 2/n.
All assertions involving r or the resulting geometry are on the given window. -/
theorem exists_reverse_clock_on_window {B : ℝ} (hB : 0 < B) {r : ℝ → ℝ}
    (hr : ContinuousOn r (Icc 0 B)) :
    ∃ b : ℝ → ℝ, (∀ τ, 0 < b τ) ∧ b 0 = 1 ∧
      (∀ τ ∈ Icc 0 B, b τ = Real.exp (-(∫ v in 0..τ, r v))) ∧
      (∀ τ ∈ Icc 0 B, HasDerivAt b (-r τ * b τ) τ) ∧
      ∃ s : ℝ ≃o ℝ, s 0 = 0 ∧
        (∀ τ ∈ Icc 0 B, s τ = clock b τ) ∧
        (∀ τ ∈ Icc 0 B, HasDerivAt s (b τ) τ) ∧
        (∀ u ∈ Icc 0 (s B), HasDerivAt s.symm (b (s.symm u))⁻¹ u) := by
  let q (τ : ℝ) := r (max 0 (min B τ))
  have hq : Continuous q := hr.comp_continuous (continuous_const.max
    (continuous_const.min continuous_id)) (fun τ => ⟨le_max_left _ _,
      max_le hB.le (min_le_left B τ)⟩)
  have he (τ : ℝ) (hτ : τ ∈ Icc 0 B) : q τ = r τ := by
    simp only [q, min_eq_right hτ.2, max_eq_right hτ.1]
  let b (τ : ℝ) := Real.exp (-(clock q τ))
  have hb (τ : ℝ) : 0 < b τ := Real.exp_pos _
  have hd (τ : ℝ) : HasDerivAt b (-q τ * b τ) τ := by
    have hi : HasDerivAt (clock q) (q τ) τ :=
      intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable 0 τ)
        hq.stronglyMeasurable.stronglyMeasurableAtFilter hq.continuousAt
    simpa only [b, Pi.neg_apply, mul_comm] using hi.neg.exp
  have hbcont : Continuous b := continuous_iff_continuousAt.mpr fun τ => (hd τ).continuousAt
  let β (τ : ℝ) := b (min τ B)
  have hβ : Continuous β := hbcont.comp (continuous_id.min continuous_const)
  have hl : Tendsto β atTop (𝓝 (b B)) := tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ge_atTop B] with τ hτ
    simp only [β, min_eq_right hτ])
  obtain ⟨s, h0, hval, hspeed, hinv, _, _⟩ :=
    exists_clock_orderIso hβ.continuousOn (fun τ _ => hb _) (hb B) hl
  refine ⟨b, hb, by simp [b, clock], ?_, ?_, s, h0, ?_, ?_, ?_⟩
  · intro τ hτ
    apply congrArg (fun I : ℝ => Real.exp (-I))
    apply intervalIntegral.integral_congr
    intro w hw
    exact he w ⟨(uIcc_of_le hτ.1 ▸ hw).1, (uIcc_of_le hτ.1 ▸ hw).2.trans hτ.2⟩
  · intro τ hτ
    simpa only [he τ hτ] using hd τ
  · intro τ hτ
    rw [hval _ hτ.1]
    apply intervalIntegral.integral_congr
    intro w hw
    exact congrArg b (min_eq_left ((uIcc_of_le hτ.1 ▸ hw).2.trans hτ.2))
  · intro τ hτ
    simpa only [β, min_eq_left hτ.2] using hspeed τ hτ.1
  · intro u hu
    have hi : s.symm u ≤ B := s.le_iff_le.mp (by simpa only [s.apply_symm_apply] using hu.2)
    simpa only [β, min_eq_left hi] using hinv u hu.1
-- End of exists_reverse_clock_on_window

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]

/-- Cancellation of the mean-scalar term. The derivative of the scaled
metric on the inverse clock is the ordinary Ricci equation. -/
theorem reversed_metric_hasDerivWithinAt {J U : Set ℝ}
    {g : ℝ → SmoothRiemannianMetric I M} {t u : ℝ}
    {b θ : ℝ → ℝ} (hb : ∀ t, 0 < b t) (hθt : θ u = t) (hm : MapsTo θ U J)
    (hθ : HasDerivWithinAt θ (b t)⁻¹ U u)
    (hdt : HasDerivWithinAt b (-(2 / (Module.finrank ℝ E : ℝ)) * averageScalar (g t) * b t) J t)
    (hflow : ∀ (x : M) (v w : TangentSpace I x), HasDerivWithinAt (fun s => (g s).inner x v w)
      (-2 * metricRicciAt (g t) x (vec2 v w) +
        (2 / (Module.finrank ℝ E : ℝ)) * averageScalar (g t) * (g t).inner x v w) J t)
    (x : M) (v w : TangentSpace I x) :
    let h (s : ℝ) := scaleMetric (b (θ s)) (hb _) (g (θ s))
    HasDerivWithinAt (fun s => (h s).inner x v w) (-2 * metricRicciAt (h u) x (vec2 v w)) U u := by
  dsimp only
  simp only [scaleMetric_inner, metricRicciAt_scaleMetric]
  have hd := (hdt.mul (hflow x v w))
  rw [← hθt] at hd
  apply (hd.comp u hθ hm).congr_deriv
  change
    (-(2 / (Module.finrank ℝ E : ℝ)) * averageScalar (g (θ u)) * b (θ u) * (g (θ u)).inner x v w +
      b (θ u) * (-2 * metricRicciAt (g (θ u)) x (vec2 v w) +
        2 / (Module.finrank ℝ E : ℝ) * averageScalar (g (θ u)) * (g (θ u)).inner x v w)) *
      (b t)⁻¹ = -2 * metricRicciAt (g (θ u)) x (vec2 v w)
  rw [hθt]
  field_simp [(hb t).ne']
  ring
-- End of reversed_metric_hasDerivWithinAt

/-- Cancellation of the mean-scalar term. The derivative of the scaled
metric on the inverse clock is the ordinary Ricci equation. -/
theorem reversed_metric_hasDerivAt {g : ℝ → SmoothRiemannianMetric I M} {t u : ℝ}
    {b θ : ℝ → ℝ} (hb : ∀ t, 0 < b t) (hθt : θ u = t)
    (hθ : HasDerivAt θ (b t)⁻¹ u)
    (hdt : HasDerivAt b (-(2 / (Module.finrank ℝ E : ℝ)) * averageScalar (g t) * b t) t)
    (hflow : ∀ (x : M) (v w : TangentSpace I x), HasDerivAt (fun s => (g s).inner x v w)
      (-2 * metricRicciAt (g t) x (vec2 v w) +
        (2 / (Module.finrank ℝ E : ℝ)) * averageScalar (g t) * (g t).inner x v w) t)
    (x : M) (v w : TangentSpace I x) :
    let h (s : ℝ) := scaleMetric (b (θ s)) (hb _) (g (θ s))
    HasDerivAt (fun s => (h s).inner x v w) (-2 * metricRicciAt (h u) x (vec2 v w)) u := by
  have h := reversed_metric_hasDerivWithinAt (J := univ) (U := univ) hb hθt (mapsTo_univ _ _)
    hθ.hasDerivWithinAt hdt.hasDerivWithinAt (fun p a b => (hflow p a b).hasDerivWithinAt) x v w
  exact hasDerivWithinAt_univ.mp h
-- End of reversed_metric_hasDerivAt

variable [Nonempty M]

/-- Every volume-normalized solution on a compact window has an actual
ordinary-time representative. Normalizing each of its slices back to the
given volume recovers the original metric and the inverse clock speed. -/
theorem exists_reversed_flow_on_window (g : ℝ → SmoothRiemannianMetric I M)
    (hdim : 0 < Module.finrank ℝ E) {B : ℝ} (hB : 0 < B)
    (hmean : ContinuousOn (fun τ => averageScalar (g τ)) (Icc 0 B))
    (hvol : ∀ τ ∈ Icc 0 B, volume (g τ) = volume (g 0))
    (hpde : ∀ τ ∈ Ioo 0 B, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w)
        (-2 * metricRicciAt (g τ) x (vec2 v w) +
          (2 / (Module.finrank ℝ E : ℝ)) * averageScalar (g τ) * (g τ).inner x v w) τ) :
    let V := volume (g 0)
    let hV : 0 < V := volume_pos _
    ∃ (b : ℝ → ℝ) (hb : ∀ τ, 0 < b τ) (s : ℝ ≃o ℝ), b 0 = 1 ∧ s 0 = 0 ∧
      (∀ τ ∈ Icc 0 B, s τ = clock b τ) ∧
      (∀ τ ∈ Icc 0 B, HasDerivAt s (b τ) τ) ∧
      let G (u : ℝ) := scaleMetric (b (s.symm u)) (hb _) (g (s.symm u))
      G 0 = g 0 ∧
      (∀ u ∈ Ioo 0 (s B), ∀ (x : M) (v w : TangentSpace I x),
        HasDerivAt (fun q => (G q).inner x v w) (-2 * metricRicciAt (G u) x (vec2 v w)) u) ∧
      (∀ u ∈ Icc 0 (s B), metric V hV (G u) = g (s.symm u)) ∧
      ∀ u ∈ Icc 0 (s B), HasDerivAt s.symm (factor V (G u)) u := by
  let V := volume (g 0)
  let r (τ : ℝ) := 2 / (Module.finrank ℝ E : ℝ) * averageScalar (g τ)
  have hr : ContinuousOn r (Icc 0 B) := continuousOn_const.mul hmean
  obtain ⟨b, hb, hb0, _, hb', s, hs0, hclock, hs, hinv⟩ := exists_reverse_clock_on_window hB hr
  have hi0 : s.symm 0 = 0 := (congrArg s.symm hs0.symm).trans (s.symm_apply_apply 0)
  have hmem (u : ℝ) (hu : u ∈ Icc 0 (s B)) : s.symm u ∈ Icc 0 B :=
    ⟨s.le_iff_le.mp (by simpa only [hs0, s.apply_symm_apply] using hu.1),
      s.le_iff_le.mp (by simpa only [s.apply_symm_apply] using hu.2)⟩
  let G (u : ℝ) := scaleMetric (b (s.symm u)) (hb _) (g (s.symm u))
  refine ⟨b, hb, s, hb0, hs0, hclock, hs, ?_, ?_, ?_, ?_⟩
  · apply SmoothRiemannianMetric.ext_inner
    intro x v w
    simp only [hi0, hb0, scaleMetric_inner, one_mul]
  · intro u hu x v w
    have hτ : s.symm u ∈ Ioo 0 B :=
      ⟨s.lt_iff_lt.mp (by simpa only [s.apply_symm_apply, hs0] using hu.1),
        s.lt_iff_lt.mp (by simpa only [s.apply_symm_apply] using hu.2)⟩
    apply reversed_metric_hasDerivAt (g := g) hb rfl (hinv u ⟨hu.1.le, hu.2.le⟩) _
      (hpde _ hτ) x v w
    simpa only [r, neg_mul] using hb' _ ⟨hτ.1.le, hτ.2.le⟩
  · intro u hu
    rw [metric_scaleMetric hdim (volume_pos (g 0))]
    have he := hvol _ (hmem u hu)
    simp only [← he, metric_own_volume]
  · intro u hu
    rw [factor_scaleMetric hdim (volume_pos (g 0))]
    have he := hvol _ (hmem u hu)
    simpa only [← he, factor, div_self (volume_pos _).ne', Real.one_rpow, mul_one] using hinv u hu
-- End of exists_reversed_flow_on_window

end DifferentialGeometry.PDE.RicciFlow.VolumeNormalization

end

end

section

/-! # Volume preservation for any solution of the normalized equation -/

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.VolumeNormalization

open Bundle Set MeasureTheory DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The trace of −2 Ric + k g is −2 R + k n. The identity uses the true
time derivative of all the coefficients, at a single time and point. -/
theorem traceTimeDerivMetric_of_ricci_add_metric (g : ℝ → SmoothRiemannianMetric I M) {t k : ℝ}
    (x : M) (hd : ∀ (v w : TangentSpace I x), HasDerivAt (fun s => (g s).inner x v w)
      (-2 * metricRicciAt (g t) x (vec2 v w) + k * (g t).inner x v w) t) :
    traceTimeDerivMetric (I := I) g t x =
      -2 * metricScalarAt (g t) x + k * (Module.finrank ℝ E : ℝ) := by
  classical
  let A := chartGramMatrix (g t) x x
  let e (i : Fin (Module.finrank ℝ E)) := chartBasisVecFiber (I := I) x i x
  let P := Matrix.of fun i j => ricciTensor (g t) x (e i) (e j)
  have hx : (extChartAt I x).symm (extChartAt I x x) = x :=
    (extChartAt I x).left_inv (mem_extChartAt_source x)
  have hscalar := metricScalar_chartTrace_eq (g t) x
    (self_mem_chartLeviCivitaGoodSet (I := I) (α := x))
  simp only [chartInvGramOnE_def, hx, chartInvGramMatrix] at hscalar
  have hP : (A⁻¹ * P).trace = metricScalarAt (g t) x := by
    rw [Matrix.trace_mul_comm, hscalar]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, P, Matrix.of_apply, A, e]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have hh := (chartGramMatrix_isHermitian (I := I) (g t) x x).inv
    have hij : A⁻¹ j i = A⁻¹ i j := by simpa only [star_trivial] using hh.apply i j
    rw [← hij]
    ring
  have hD : (Matrix.of fun i j => deriv (fun s => chartGramMatrix (g s) x x i j) t) =
      (-2 : ℝ) • P + k • A := by
    ext i j
    simpa only [chartGramMatrix_apply, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, P, A, e, metricRicciAt_apply_eq_ricciTensor] using (hd (e i) (e j)).deriv
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr (chartGramMatrix_det_pos (g t) x
    (mem_baseSet_trivializationAt E (TangentSpace I) x)).ne'
  rw [traceTimeDerivMetric_eq, hD]
  change (A⁻¹ * ((-2 : ℝ) • P + k • A)).trace = _
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
    A.nonsing_inv_mul hu, hP, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
-- End of traceTimeDerivMetric_of_ricci_add_metric

variable [CompactSpace M] [Nonempty M]

/-- For the volume-normalized equation the total volume derivative is
zero. Pointwise the derivative density is the mean scalar curvature minus
the scalar curvature, whose integral vanishes by the definition of mean. -/
theorem volume_hasDerivAt_zero_of_normalized {D : RealTimeInterval}
    (g : ℝ → SmoothRiemannianMetric I M) (hg : MetricFamilySmoothOn D g)
    (hdim : 0 < Module.finrank ℝ E) {t : ℝ} (ht : t ∈ D.regular)
    (hd : ∀ (x : M) (v w : TangentSpace I x), HasDerivAt (fun s => (g s).inner x v w)
      (-2 * metricRicciAt (g t) x (vec2 v w) +
        (2 / (Module.finrank ℝ E : ℝ)) * averageScalar (g t) * (g t).inner x v w) t) :
    HasDerivAt (fun s => volume (g s)) 0 t := by
  let μ := riemannianVolumeMeasure I M (g t)
  let _ : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  let r := averageScalar (g t)
  have hn : (Module.finrank ℝ E : ℝ) ≠ 0 := (Nat.cast_pos.mpr hdim).ne'
  have htrace (x : M) : traceTimeDerivMetric (I := I) g t x = 2 * (r - metricScalarAt (g t) x) := by
    rw [traceTimeDerivMetric_of_ricci_add_metric g x (hd x)]
    dsimp only [r]
    field_simp [hn]
    ring
  have h := first_var_joint (g_fam := g) D.regular_isOpen ht
    (fun α i j => chartGramMatrix_joint_contMDiffOn g D.regular
      (fun p hp => (hg.metricCLMSmoothAt (D.regular_isOpen.mem_nhds hp.1)).contMDiffWithinAt)
      α i j)
    (f := fun _ _ => (1 : ℝ)) contMDiffOn_const
  have hi : Integrable (metricScalarAt (g t)) μ :=
    (metricScalar_smooth (g t)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he (x : M) : (deriv (fun _ : ℝ => (1 : ℝ)) t +
      1 / 2 * traceTimeDerivMetric (I := I) g t x * (1 : ℝ)) = r - metricScalarAt (g t) x := by
    rw [deriv_const, htrace]
    ring
  have hz : (∫ x, r - metricScalarAt (g t) x ∂μ) = 0 := by
    rw [integral_sub (integrable_const _) hi, integral_const, smul_eq_mul]
    change volume (g t) * ((∫ x, metricScalarAt (g t) x ∂μ) / volume (g t)) - _ = 0
    field_simp [(volume_pos (g t)).ne']
    ring
  have h' : HasDerivAt (fun s => volume (g s))
      (∫ x, deriv (fun _ : ℝ => (1 : ℝ)) t +
        1 / 2 * traceTimeDerivMetric (I := I) g t x * 1 ∂μ) t := by
    simpa only [volume, integral_const, smul_eq_mul, mul_one, riemannianMeasureFamily, μ] using h
  exact h'.congr_deriv ((integral_congr_ae (Filter.Eventually.of_forall he)).trans hz)
-- End of volume_hasDerivAt_zero_of_normalized

/-- Conservation on a closed time window needs the normalized equation only
at its interior times. Joint continuity of the metric on the carrier includes
the two endpoints in the conserved-volume conclusion. -/
theorem volume_eq_initial_of_normalized {D : RealTimeInterval}
    (g : ℝ → SmoothRiemannianMetric I M) (hg : MetricFamilySmoothOn D g)
    (hdim : 0 < Module.finrank ℝ E) {B : ℝ}
    (hcar : Icc 0 B ⊆ D.carrier) (hreg : Ioo 0 B ⊆ D.regular)
    (hd : ∀ t ∈ Ioo 0 B, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun s => (g s).inner x v w)
        (-2 * metricRicciAt (g t) x (vec2 v w) +
          (2 / (Module.finrank ℝ E : ℝ)) * averageScalar (g t) * (g t).inner x v w) t) :
    ∀ t ∈ Icc 0 B, volume (g t) = volume (g 0) := by
  have hc : ContinuousOn (fun t => volume (g t)) D.carrier := by
    have h := continuousOn_integral_riemannianVolumeMeasure_of_compact_support
      g hg.chartGramMatrix_continuousOn_carrier (fun _ _ => (1 : ℝ)) continuousOn_const
      isCompact_univ (fun _ _ _ hx => (hx (mem_univ _)).elim)
    simpa only [volume, integral_const, smul_eq_mul, mul_one] using h
  intro t ht
  rcases ht.1.eq_or_lt with hz | hp
  · rw [← hz]
  have hf (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt (fun q => volume (g q)) 0 s := by
    have hsb : s ∈ Ioo 0 B := ⟨hs.1, hs.2.trans_le ht.2⟩
    exact volume_hasDerivAt_zero_of_normalized g hg hdim (hreg hsb) (hd s hsb)
  obtain ⟨x, _, he⟩ := exists_hasDerivAt_eq_slope (fun s => volume (g s)) (fun _ => 0) hp
    (hc.mono (fun q hq => hcar ⟨hq.1, hq.2.trans ht.2⟩)) hf
  rw [sub_zero] at he
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right hp.ne')
-- End of volume_eq_initial_of_normalized

end DifferentialGeometry.PDE.RicciFlow.VolumeNormalization

end

end

section

/-! # Classical uniqueness for the volume-normalized Ricci equation -/

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.VolumeNormalization

open Bundle Set Filter DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [Nonempty M]

/-- The inner product as a section over time and space, including the initial
time in a closed parameter set. -/
def JointMetricSmoothOn (J : Set ℝ) (g : ℝ → SmoothRiemannianMetric I M) : Prop :=
  ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ)

/-- A classical normalized flow on a closed time window, with the actual
right time derivative at zero in its equation and smooth coefficients up to
that initial boundary. The preserved volume is a consequence. -/
structure IsClassicalNormalizedOn (g : ℝ → SmoothRiemannianMetric I M) (B : ℝ) : Prop where
  smooth : JointMetricSmoothOn (Icc 0 B) g
  equation : ∀ t ∈ Icc 0 B, ∀ (x : M) (v w : TangentSpace I x),
    HasDerivWithinAt (fun s => (g s).inner x v w)
      (-2 * metricRicciAt (g t) x (vec2 v w) +
        (2 / (Module.finrank ℝ E : ℝ)) * averageScalar (g t) * (g t).inner x v w) (Icc 0 B) t

variable {g : ℝ → SmoothRiemannianMetric I M} {B : ℝ}

/-- Computing the normalization term on a single coordinate direction
gives smoothness of the actual mean scalar up to the initial time. -/
theorem IsClassicalNormalizedOn.contDiffOn_average (h : IsClassicalNormalizedOn g B)
    (hB : 0 < B) (hn : 0 < Module.finrank ℝ E) :
    ContDiffOn ℝ ∞ (fun s => averageScalar (g s)) (Icc 0 B) := by
  classical
  let x : M := Classical.choice inferInstance
  let i : Fin (Module.finrank ℝ E) := ⟨0, hn⟩
  let v := chartBasisVecFiber (I := I) x i x
  let F (s : ℝ) := (g s).inner x v v
  let R (s : ℝ) := metricRicciAt (g s) x (vec2 v v)
  let d : ℝ := Module.finrank ℝ E
  have hd : d ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hbase := mem_baseSet_trivializationAt E (TangentSpace I) x
  have hm : ContDiffOn ℝ ∞ F (Icc 0 B) := by
    have hG := chartGramMatrix_joint_contMDiffOn g (Icc 0 B) h.smooth x i i
    have harg : ContMDiffOn 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) ∞ (fun t : ℝ => (t, x)) (Icc 0 B) :=
      contMDiffOn_id.prodMk contMDiffOn_const
    exact (hG.comp harg fun t ht => ⟨ht, hbase⟩).contDiffOn
  have hf (s : ℝ) : 0 < F s :=
    (chartGramMatrix_posDef (g s) x hbase).diag_pos
  have hgram := chartGramFamilySmoothWithinOn_of_contMDiffOn g (J := Icc 0 B) x
    (chartGramMatrix_joint_contMDiffOn g (Icc 0 B) h.smooth x)
  have hR : ContDiffOn ℝ ∞ R (Icc 0 B) := by
    have he (t : ℝ) : R t = chartRicciTensor (I := I) (g t) x i i (extChartAt I x x) := by
      change metricRicciAt (g t) x (vec2 v v) = _
      rw [metricRicciAt_apply_eq_ricciTensor]
      exact ricciTensor_chartBasisVec_alpha_eq (I := I) (g t) x i i
        (self_mem_chartLeviCivitaGoodSet (I := I) (α := x))
    have hh : ContDiffOn ℝ ∞ (fun t => chartRicciTensor (I := I) (g t) x i i (extChartAt I x x))
        (Icc 0 B) := by
      intro s hs
      have hrc := chartRicciTensor_comp_extChartAt_contMDiffWithinAt (I := I) g x hgram i i hs
        (mem_chart_source H x)
      have harg : ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) ∞ (fun t : ℝ => (t, x))
          (Icc 0 B) s := contMDiffWithinAt_id.prodMk contMDiffWithinAt_const
      have hmap : MapsTo (fun t : ℝ => (t, x)) (Icc 0 B) (Icc 0 B ×ˢ (chartAt H x).source) :=
        fun _ ht => ⟨ht, mem_chart_source H x⟩
      exact (hrc.comp s harg hmap).contDiffWithinAt
    exact hh.congr fun t _ => he t
  have hF' := hm.derivWithin (uniqueDiffOn_Icc hB) (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)
  have hq : ContDiffOn ℝ ∞ (fun s => (d / 2) * (derivWithin F (Icc 0 B) s + 2 * R s) / F s)
      (Icc 0 B) := (contDiffOn_const.mul (hF'.add (contDiffOn_const.mul hR))).div hm
    (fun s _ => (hf s).ne')
  apply hq.congr
  intro s hs
  have ht := (h.equation s hs x v v).derivWithin (uniqueDiffOn_Icc hB s hs)
  change derivWithin F (Icc 0 B) s = -2 * R s + 2 / d * averageScalar (g s) * F s at ht
  rw [ht]
  field_simp [hd, (hf s).ne']
  ring
-- End of IsClassicalNormalizedOn.contDiffOn_average

/-- The normalized equation and the classical initial condition give
constant total volume on the entire closed window. -/
theorem IsClassicalNormalizedOn.volume_eq (h : IsClassicalNormalizedOn g B)
    (hB : 0 < B) (hn : 0 < Module.finrank ℝ E) :
    ∀ t ∈ Icc 0 B, volume (g t) = volume (g 0) := by
  let D := RealTimeInterval.closed 0 B hB.le
  have hg := metricFamilySmoothOn_of_contMDiffOn D g h.smooth
  apply volume_eq_initial_of_normalized g hg hn Subset.rfl Subset.rfl
  intro t ht x v w
  exact (h.equation t ⟨ht.1.le, ht.2.le⟩ x v w).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
-- End of IsClassicalNormalizedOn.volume_eq

/-- An integrating factor solving b′ = −r b is smooth up to the endpoints
whenever the coefficient is. The equation determines each next derivative. -/
private theorem smooth_integrating_factor {b r : ℝ → ℝ} (hB : 0 < B)
    (hr : ContDiffOn ℝ ∞ r (Icc 0 B))
    (hd : ∀ τ ∈ Icc 0 B, HasDerivAt b (-r τ * b τ) τ) :
    ContDiffOn ℝ ∞ b (Icc 0 B) := by
  apply contDiffOn_infty.mpr
  intro k
  induction k with
  | zero => exact contDiffOn_zero.mpr fun s hs => (hd s hs).continuousAt.continuousWithinAt
  | succ k ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hB)]
    refine ⟨fun s hs => (hd s hs).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact (((hr.of_le (by simp : (k : ℕ∞ω) ≤ ∞)).neg).mul ih).congr fun s hs =>
      (hd s hs).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hB s hs)

/-- The reciprocal-speed ODE likewise bootstraps all derivatives of the
inverse clock within its true ordinary-time interval. -/
private theorem smooth_inverse_time {C : ℝ} (hC : 0 < C) {t b : ℝ → ℝ}
    (hb : ContDiffOn ℝ ∞ b (Icc 0 B)) (hp : ∀ s, 0 < b s)
    (hm : MapsTo t (Icc 0 C) (Icc 0 B))
    (hd : ∀ s ∈ Icc 0 C, HasDerivAt t (b (t s))⁻¹ s) :
    ContDiffOn ℝ ∞ t (Icc 0 C) := by
  apply contDiffOn_infty.mpr
  intro k
  induction k with
  | zero => exact contDiffOn_zero.mpr fun s hs => (hd s hs).continuousAt.continuousWithinAt
  | succ k ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hC)]
    refine ⟨fun s hs => (hd s hs).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact (((hb.of_le (by simp : (k : ℕ∞ω) ≤ ∞)).comp ih hm).inv (fun u _ => (hp _).ne')).congr
      fun s hs => (hd s hs).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hC s hs)

omit [I.Boundaryless] [T2Space M] [CompactSpace M] [Nonempty M] in
private theorem smooth_scaled_metric {U J : Set ℝ} (g : ℝ → SmoothRiemannianMetric I M)
    (hg : JointMetricSmoothOn J g) {t c : ℝ → ℝ} (hp : ∀ s, 0 < c s)
    (hc : ContDiffOn ℝ ∞ c U) (ht : ContDiffOn ℝ ∞ t U) (hm : MapsTo t U J) :
    JointMetricSmoothOn U (fun u => scaleMetric (c u) (hp u) (g (t u))) := by
  unfold JointMetricSmoothOn
  apply metricCLMSection_jointContMDiffOn_of_chartGram_on
    (fun u => scaleMetric (c u) (hp u) (g (t u))) U
  intro x i j
  let W := (trivializationAt E (TangentSpace I) x).baseSet
  have hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Prod.fst : ℝ × M → ℝ) (U ×ˢ W) :=
    contMDiff_fst.contMDiffOn
  have hfmap : MapsTo (Prod.fst : ℝ × M → ℝ) (U ×ˢ W) U := fun _ h => h.1
  have hscale := hc.contMDiffOn.comp hf hfmap
  have htime := ht.contMDiffOn.comp hf hfmap
  have hmap : MapsTo (fun p : ℝ × M => (t p.1, p.2)) (U ×ˢ W) (J ×ˢ W) :=
    fun _ h => ⟨hm h.1, h.2⟩
  have hGram := (chartGramMatrix_joint_contMDiffOn g J hg x i j).comp
    (htime.prodMk contMDiff_snd.contMDiffOn) hmap
  simpa only [chartGramMatrix_apply, scaleMetric_inner] using! hscale.mul hGram

/-- The reversed classical metric has the full up-to-initial smoothness
and the right-hand ordinary Ricci equation needed for forward uniqueness. -/
theorem IsClassicalNormalizedOn.exists_ordinary_representative (h : IsClassicalNormalizedOn g B)
    (hB : 0 < B) (hn : 0 < Module.finrank ℝ E) :
    let V := volume (g 0)
    let hV : 0 < V := volume_pos _
    ∃ (s : ℝ ≃o ℝ) (G : ℝ → SmoothRiemannianMetric I M), s 0 = 0 ∧ G 0 = g 0 ∧
      JointMetricSmoothOn (Icc 0 (s B)) G ∧
      (∀ u ∈ Ico 0 (s B), ∀ (x : M) (v w : TangentSpace I x),
        HasDerivWithinAt (fun q => (G q).inner x v w)
          (-2 * metricRicciAt (G u) x (vec2 v w)) (Ici 0) u) ∧
      (∀ u ∈ Icc 0 (s B), metric V hV (G u) = g (s.symm u)) ∧
      ∀ u ∈ Icc 0 (s B), HasDerivAt s.symm (factor V (G u)) u := by
  let V := volume (g 0)
  let r (τ : ℝ) := 2 / (Module.finrank ℝ E : ℝ) * averageScalar (g τ)
  have hr : ContDiffOn ℝ ∞ r (Icc 0 B) := contDiffOn_const.mul (h.contDiffOn_average hB hn)
  obtain ⟨b, hb, hb0, _, hb', s, hs0, _, _, hinv⟩ :=
    exists_reverse_clock_on_window hB hr.continuousOn
  have hi0 : s.symm 0 = 0 := (congrArg s.symm hs0.symm).trans (s.symm_apply_apply 0)
  have hC : 0 < s B := hs0 ▸ s.strictMono hB
  have hm : MapsTo s.symm (Icc 0 (s B)) (Icc 0 B) := fun u hu =>
    ⟨s.le_iff_le.mp (by simpa only [hs0, s.apply_symm_apply] using hu.1),
      s.le_iff_le.mp (by simpa only [s.apply_symm_apply] using hu.2)⟩
  have hbs := smooth_integrating_factor hB hr hb'
  have ht := smooth_inverse_time hC hbs hb hm hinv
  let G (u : ℝ) := scaleMetric (b (s.symm u)) (hb _) (g (s.symm u))
  refine ⟨s, G, hs0, ?_, smooth_scaled_metric g h.smooth (fun u => hb (s.symm u))
    (hbs.comp ht hm) ht hm, ?_, ?_, ?_⟩
  · apply SmoothRiemannianMetric.ext_inner
    intro x v w
    simp only [G, hi0, hb0, scaleMetric_inner, one_mul]
  · intro u hu x v w
    have hc : u ∈ Icc 0 (s B) := ⟨hu.1, hu.2.le⟩
    have he : HasDerivWithinAt (fun q => (G q).inner x v w) (-2 * metricRicciAt (G u) x (vec2 v w))
        (Icc 0 (s B)) u := by
      apply reversed_metric_hasDerivWithinAt (g := g) hb rfl hm (hinv _ hc).hasDerivWithinAt _
        (h.equation _ (hm hc)) x v w
      simpa only [r, neg_mul] using (hb' _ (hm hc)).hasDerivWithinAt (s := Icc 0 B)
    apply he.mono_of_mem_nhdsWithin
    exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hu.2))
  · intro u hu
    change metric V _ (scaleMetric _ _ _) = _
    rw [metric_scaleMetric hn (volume_pos (g 0))]
    have hv := h.volume_eq hB hn _ (hm hu)
    simp only [← hv, metric_own_volume]
  · intro u hu
    change HasDerivAt _ (factor V (scaleMetric _ _ _)) u
    rw [factor_scaleMetric hn (volume_pos (g 0))]
    have hv := h.volume_eq hB hn _ (hm hu)
    simpa only [V, ← hv, factor, div_self (volume_pos _).ne', Real.one_rpow, mul_one] using
      hinv u hu
-- End of IsClassicalNormalizedOn.exists_ordinary_representative

/-- On the overlap of two ordinary-time windows, equality of the recovered
metrics gives equality of their inverse clocks: their derivatives are the
same volume multiplier and both start at zero. The shorter ordinary window
therefore ends at the same normalized time as the longer one. -/
private theorem clocks_agree_on_common_window (s₁ s₂ : ℝ ≃o ℝ) (hB : 0 < B)
    (h₁ : s₁ 0 = 0) (h₂ : s₂ 0 = 0)
    (hd : ∀ u ∈ Ioo 0 (min (s₁ B) (s₂ B)),
      HasDerivAt (fun u => s₁.symm u - s₂.symm u) 0 u) :
    s₁ B = s₂ B ∧ EqOn (⇑s₁.symm) (⇑s₂.symm) (Icc 0 (s₁ B)) := by
  let U := min (s₁ B) (s₂ B)
  have hp : 0 < U := lt_min (h₁ ▸ s₁.strictMono hB) (h₂ ▸ s₂.strictMono hB)
  have h10 : s₁.symm 0 = 0 := (congrArg s₁.symm h₁.symm).trans (s₁.symm_apply_apply 0)
  have h20 : s₂.symm 0 = 0 := (congrArg s₂.symm h₂.symm).trans (s₂.symm_apply_apply 0)
  have hi : EqOn (⇑s₁.symm) (⇑s₂.symm) (Icc 0 U) := by
    intro u hu
    rcases hu.1.eq_or_lt with hz | hpos
    · rw [← hz, h10, h20]
    obtain ⟨_, _, he⟩ := exists_hasDerivAt_eq_slope (fun x => s₁.symm x - s₂.symm x)
      (fun _ => 0) hpos (s₁.symm.continuous.sub s₂.symm.continuous).continuousOn
      (fun x hx => hd x ⟨hx.1, hx.2.trans_le hu.2⟩)
    simp only [h10, h20, sub_zero, sub_self] at he
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right hpos.ne')
  have he := hi (right_mem_Icc.mpr hp.le)
  have hB' : s₁ B = s₂ B := by
    rcases le_total (s₁ B) (s₂ B) with h | h
    · simp only [U, min_eq_left h, s₁.symm_apply_apply] at he
      simpa only [s₂.apply_symm_apply] using (congrArg s₂ he).symm
    · simp only [U, min_eq_right h, s₂.symm_apply_apply] at he
      simpa only [s₁.apply_symm_apply] using (congrArg s₁ he).symm
  exact ⟨hB', by simpa only [U, ← hB', min_self] using hi⟩
-- End of clocks_agree_on_common_window

/-- Any two classical volume-normalized Ricci flows on the same closed
manifold from the same initial metric agree on the whole window. Only the
actual normalized equations, smoothness up to the starting slice, and the
ordinary forward uniqueness theorem are used; no prescribed equality of
volumes, clocks, or reverse flows is assumed. -/
theorem normalized_flow_forward_unique {g₁ g₂ : ℝ → SmoothRiemannianMetric I M}
    (hB : 0 < B) (hn : 0 < Module.finrank ℝ E)
    (h₁ : IsClassicalNormalizedOn g₁ B) (h₂ : IsClassicalNormalizedOn g₂ B)
    (hinit : g₁ 0 = g₂ 0) : EqOn g₁ g₂ (Icc 0 B) := by
  obtain ⟨s₁, G₁, hs₁, hG₁, hsm₁, hpde₁, hm₁, hd₁⟩ :=
    h₁.exists_ordinary_representative hB hn
  obtain ⟨s₂, G₂, hs₂, hG₂, hsm₂, hpde₂, hm₂, hd₂⟩ :=
    h₂.exists_ordinary_representative hB hn
  let U := min (s₁ B) (s₂ B)
  have hU : 0 < U := lt_min (hs₁ ▸ s₁.strictMono hB) (hs₂ ▸ s₂.strictMono hB)
  have sub₁ : Icc 0 U ⊆ Icc 0 (s₁ B) := Icc_subset_Icc_right (min_le_left _ _)
  have sub₂ : Icc 0 U ⊆ Icc 0 (s₂ B) := Icc_subset_Icc_right (min_le_right _ _)
  have his₁ : Ico 0 U ⊆ Ico 0 (s₁ B) := Ico_subset_Ico_right (min_le_left _ _)
  have his₂ : Ico 0 U ⊆ Ico 0 (s₂ B) := Ico_subset_Ico_right (min_le_right _ _)
  have hg : EqOn G₁ G₂ (Ico 0 U) := by
    apply ricci_flow_forward_unique_of_joint_contMDiffOn G₁ G₂ hU
    · exact hsm₁.mono (Set.prod_mono (Ico_subset_Icc_self.trans sub₁) Subset.rfl)
    · exact hsm₂.mono (Set.prod_mono (Ico_subset_Icc_self.trans sub₂) Subset.rfl)
    · intro u hu x v w
      simpa only [metricRicciAt_apply_eq_ricciTensor] using hpde₁ u (his₁ hu) x v w
    · intro u hu x v w
      simpa only [metricRicciAt_apply_eq_ricciTensor] using hpde₂ u (his₂ hu) x v w
    · exact hG₁.trans (hinit.trans hG₂.symm)
  have hclosed (u : ℝ) (hu : u ∈ Icc 0 U) : G₁ u = G₂ u := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    let D := RealTimeInterval.closed 0 U hU.le
    have h₁' := metricFamilySmoothOn_of_contMDiffOn D G₁ (hsm₁.mono (Set.prod_mono sub₁ Subset.rfl))
    have h₂' := metricFamilySmoothOn_of_contMDiffOn D G₂ (hsm₂.mono (Set.prod_mono sub₂ Subset.rfl))
    have he : EqOn (fun r => (G₁ r).inner x v w) (fun r => (G₂ r).inner x v w) (Ico 0 U) :=
      fun r hr => congrArg (fun a : SmoothRiemannianMetric I M => a.inner x v w) (hg hr)
    exact he.of_subset_closure (h₁'.coeff_cont x v w) (h₂'.coeff_cont x v w) Ico_subset_Icc_self
      (by change Icc 0 U ⊆ closure (Ico 0 U); rw [closure_Ico hU.ne]) hu
  have hvol : volume (g₁ 0) = volume (g₂ 0) := congrArg volume hinit
  obtain ⟨hend, hi⟩ := clocks_agree_on_common_window s₁ s₂ hB hs₁ hs₂ (by
    intro u hu
    have hm : u ∈ Icc 0 U := ⟨hu.1.le, hu.2.le⟩
    have hh := (hd₁ u (sub₁ hm)).sub (hd₂ u (sub₂ hm))
    simpa only [hclosed u hm, hvol, sub_self, Pi.sub_def] using! hh)
  intro τ hτ
  let u := s₁ τ
  have hu : u ∈ Icc 0 (s₁ B) := ⟨hs₁ ▸ s₁.monotone hτ.1, s₁.monotone hτ.2⟩
  have hu' : u ∈ Icc 0 U := by simpa only [U, ← hend, min_self] using hu
  have hτ₁ : s₁.symm u = τ := s₁.symm_apply_apply τ
  have hτ₂ : s₂.symm u = τ := (hi hu).symm.trans hτ₁
  calc g₁ τ = metric (volume (g₁ 0)) (volume_pos _) (G₁ u) := hτ₁ ▸ (hm₁ u hu).symm
       _ = metric (volume (g₂ 0)) (volume_pos _) (G₂ u) := by
         apply SmoothRiemannianMetric.ext_inner
         intro x v w
         simp only [metric, scaleMetric_inner, hvol, hclosed u hu']
       _ = g₂ τ := hτ₂ ▸ hm₂ u (sub₂ hu')
-- End of normalized_flow_forward_unique

end DifferentialGeometry.PDE.RicciFlow.VolumeNormalization

end

end

section

/-! # Volume and mean scalar at the initial boundary of a smooth metric family -/

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.VolumeNormalization

open Bundle Set MeasureTheory Filter DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] in
/-- The ratio of the moving and fixed volume forms is smooth even within
the time boundary, since both coordinate densities are positive. -/
theorem JointMetricSmoothOn.density {J : Set ℝ} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : JointMetricSmoothOn J g) (q : SmoothRiemannianMetric I M) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => riemannianVolumeDensity q (g z.1) z.2) (J ×ˢ univ) := by
  intro p hp
  let a := p.2
  let e := trivializationAt E (TangentSpace I) a
  have hx : p.2 ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) a
  have hG := chartGramMatrix_joint_contMDiffOn g J hg a
  have hn := chartDensity_family_contMDiffOn g a hG
  have hd := (chartDensity_contMDiffOn (I := I) q a).comp
    (contMDiffOn_snd (I := 𝓘(ℝ, ℝ)) (s := J ×ˢ e.baseSet)) (fun _ h => h.2)
  have hh := hn.div₀ hd fun z hz => (chartDensity_pos q a hz.2).ne'
  have hW : Set.prod (univ : Set ℝ) e.baseSet ∈ 𝓝 p :=
    (isOpen_univ.prod e.open_baseSet).mem_nhds ⟨mem_univ _, hx⟩
  apply (contMDiffWithinAt_inter hW).mp
  apply (hh p ⟨hp.1, hx⟩).mono (fun z hz => ⟨hz.1.1, hz.2.2⟩) |>.congr_of_mem
  · exact fun z hz => riemannianVolumeDensity_apply_of_mem_chart_source q (g z.1) a hz.2.2
  · exact ⟨hp, mem_of_mem_nhds hW⟩
-- End of JointMetricSmoothOn.density

omit [CompactSpace M] in
/-- The coordinate formula for scalar curvature is smooth in the metric
and its spatial two-jet, also at an endpoint of the time set. -/
theorem JointMetricSmoothOn.scalar {J : Set ℝ} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : JointMetricSmoothOn J g) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => metricScalarAt (g z.1) z.2) (J ×ˢ univ) := by
  intro p hp
  let e := extChartAt I p.2
  have hsrc := mem_extChartAt_source (I := I) p.2
  have hW : Set.prod (univ : Set ℝ) e.source ∈ 𝓝 p :=
    (isOpen_univ.prod (isOpen_extChartAt_source (I := I) p.2)).mem_nhds ⟨mem_univ _, hsrc⟩
  apply (contMDiffWithinAt_inter hW).mp
  let U := J ×ˢ (univ : Set M) ∩ ((univ : Set ℝ) ×ˢ e.source)
  have harg : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
      (fun z : ℝ × M => (z.1, e z.2)) U p :=
    contMDiffWithinAt_fst.prodMk (contMDiffAt_extChartAt.comp p contMDiffAt_snd).contMDiffWithinAt
  have htarget : interior e.target = e.target := (isOpen_extChartAt_target (I := I) p.2).interior_eq
  have hmap : MapsTo (fun z : ℝ × M => (z.1, e z.2)) U (J ×ˢ interior e.target) :=
    fun _ h => ⟨h.1.1, htarget.symm ▸ e.map_source h.2.2⟩
  have hc := (chartScalar_contDiffOn_of_contMDiffOn g hg p.2).contMDiffOn
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hc
  have hh := (hc _ (hmap ⟨hp, mem_of_mem_nhds hW⟩)).comp p harg hmap
  exact hh.congr_of_mem (fun z hz => congrArg (metricScalarAt (g z.1)) (e.left_inv hz.2.2).symm)
    ⟨hp, mem_of_mem_nhds hW⟩
-- End of JointMetricSmoothOn.scalar

omit [I.Boundaryless] in
/-- Integrating against the moving volume preserves all time derivatives
up to either endpoint of the compact interval. -/
theorem JointMetricSmoothOn.integral {B : ℝ} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : JointMetricSmoothOn (Icc 0 B) g) {f : ℝ → M → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => f z.1 z.2) (Icc 0 B ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun s => ∫ x, f s x ∂riemannianVolumeMeasure I M (g s)) (Icc 0 B) := by
  let q := g 0
  let μ := riemannianVolumeMeasure I M q
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  have h := (hg.density q).mul hf
  have hswap : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod I) ∞
      (fun z : M × ℝ => (z.2, z.1)) (univ ×ˢ Icc 0 B) :=
    contMDiffOn_snd.prodMk contMDiffOn_fst
  apply (contDiffOn_integral_of_jointContMDiffOn_Icc μ
    (fun x s => riemannianVolumeDensity q (g s) x * f s x)
    (h.comp hswap (fun _ h => ⟨h.2, h.1⟩))).congr
  intro s _
  simpa only [smul_eq_mul] using
    integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul q (g s) (f s)
-- End of JointMetricSmoothOn.integral

omit [I.Boundaryless] in
/-- The actual Riemannian volume, including the initial time. -/
theorem JointMetricSmoothOn.volume {B : ℝ} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : JointMetricSmoothOn (Icc 0 B) g) :
    ContDiffOn ℝ ∞ (fun s => VolumeNormalization.volume (g s)) (Icc 0 B) := by
  simpa only [VolumeNormalization.volume, integral_const, smul_eq_mul, mul_one] using
    hg.integral (f := fun _ _ => (1 : ℝ)) contMDiffOn_const
-- End of JointMetricSmoothOn.volume

/-- The actual mean scalar curvature, including the initial time. -/
theorem JointMetricSmoothOn.averageScalar [Nonempty M] {B : ℝ} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : JointMetricSmoothOn (Icc 0 B) g) :
    ContDiffOn ℝ ∞ (fun s => VolumeNormalization.averageScalar (g s)) (Icc 0 B) :=
  (hg.integral hg.scalar).div hg.volume fun s _ => (volume_pos (g s)).ne'
-- End of JointMetricSmoothOn.averageScalar

end DifferentialGeometry.PDE.RicciFlow.VolumeNormalization

end

end

section

/-! # The volume-normalized Ricci equation on a fixed pair of vectors -/

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.VolumeNormalization
open Set MeasureTheory DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [Nonempty M] {D : RealTimeInterval}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Differentiating the volume factor along ordinary Ricci flow gives
a′ = (2/n) a times the spatial average of the original scalar curvature. -/
theorem factor_hasDerivAt (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {V₀ s : ℝ} (hV : 0 < V₀) (hs : s ∈ D.regular) :
    HasDerivAt (fun r => factor V₀ (S.base.metric r))
      ((2 / (Module.finrank ℝ E : ℝ)) * factor V₀ (S.base.metric s) *
        averageScalar (S.base.metric s)) s := by
  let V (r : ℝ) := volume (S.base.metric r)
  let avg := averageScalar (S.base.metric s)
  let e : ℝ := 2 / (Module.finrank ℝ E : ℝ)
  have hv : 0 < V s := volume_pos _
  have hvol : HasDerivAt V (-avg * V s) s := by
    have h := hasDerivAt_real_volume_of_ricci_flow S hS hs
    apply h.congr_deriv
    dsimp only [avg, averageScalar, V]
    change -(∫ x, S.scalar s x ∂_) = -((∫ x, S.scalar s x ∂_) / volume _) * volume _
    rw [neg_mul, div_mul_cancel₀ _ hv.ne']
  have hq : HasDerivAt (fun r => V₀ / V r) ((V₀ / V s) * avg) s := by
    apply ((hasDerivAt_const s V₀).div hvol hv.ne').congr_deriv
    field_simp [hv.ne']
    ring
  have hpos : 0 < V₀ / V s := div_pos hV hv
  have hpow := hq.rpow_const (p := e) (Or.inl hpos.ne')
  apply hpow.congr_deriv
  change V₀ / V s * avg * e * (V₀ / V s) ^ (e - 1) = e * (V₀ / V s) ^ e * avg
  rw [Real.rpow_sub hpos, Real.rpow_one]
  field_simp [hpos.ne']
-- End of factor_hasDerivAt

/-- In normalized time the metric has constant prescribed volume and
its velocity is −2 Ric + (2/n) times its own mean scalar curvature times
the metric. The inverse clock is evaluated at any regular observation. -/
theorem normalized_metric_hasDerivAt (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {V₀ s τ : ℝ} (hV : 0 < V₀) (hs : s ∈ D.regular)
    {θ : ℝ → ℝ} (hθs : θ τ = s)
    (hθ : HasDerivAt θ (factor V₀ (S.base.metric s))⁻¹ τ) (x : M) (v w : TangentSpace I x) :
    let g := metric V₀ hV (S.base.metric s)
    HasDerivAt (fun r => (metric V₀ hV (S.base.metric (θ r))).inner x v w)
      (-2 * metricRicciAt g x (vec2 v w) +
        (2 / (Module.finrank ℝ E : ℝ)) * averageScalar g * g.inner x v w) τ := by
  let g := S.base.metric s
  let a := factor V₀ g
  have ha : 0 < a := factor_pos hV g
  have hf := factor_hasDerivAt S hS hV hs
  have hg : HasDerivAt (fun r => (S.base.metric r).inner x v w)
      (-2 * metricRicciAt g x (vec2 v w)) s :=
    (hS.equation ⟨s, hs⟩ x v w).hasDerivAt (D.regular_mem_nhds hs)
  have hder : HasDerivAt (fun r => factor V₀ (S.base.metric r) * (S.base.metric r).inner x v w)
      ((2 / (Module.finrank ℝ E : ℝ)) * a * averageScalar g * g.inner x v w +
        a * (-2 * metricRicciAt g x (vec2 v w))) (θ τ) := by
    rw [hθs]
    exact hf.mul hg
  refine (hder.comp τ hθ).congr_deriv ?_
  simp only [metric, metricRicciAt_scaleMetric, averageScalar_scale, scaleMetric_inner]
  change ((2 / (Module.finrank ℝ E : ℝ)) * a * averageScalar g * g.inner x v w +
    a * (-2 * metricRicciAt g x (vec2 v w))) * a⁻¹ =
    -2 * metricRicciAt g x (vec2 v w) +
      (2 / (Module.finrank ℝ E : ℝ)) * (a⁻¹ * averageScalar g) * (a * g.inner x v w)
  field_simp [ha.ne']
  ring
-- End of normalized_metric_hasDerivAt

end DifferentialGeometry.PDE.RicciFlow.VolumeNormalization

end

end

section

/-! # Volume normalization of classical ordinary Ricci flow through its initial time -/

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.VolumeNormalization

open Bundle Set Filter DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor.Coordinates
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [Nonempty M]

/-- A scalar clock solving a smooth autonomous ODE is smooth within any
time set with unique derivatives. In particular the result includes the two
endpoints of a nondegenerate closed interval. -/
theorem contDiffOn_of_hasDerivWithinAt_comp {U J : Set ℝ} (hU : UniqueDiffOn ℝ U)
    {t b : ℝ → ℝ} (hb : ContDiffOn ℝ ∞ b J) (hm : MapsTo t U J)
    (hd : ∀ s ∈ U, HasDerivWithinAt t (b (t s)) U s) : ContDiffOn ℝ ∞ t U := by
  apply contDiffOn_infty.mpr
  intro k
  induction k with
  | zero => exact contDiffOn_zero.mpr fun s hs => (hd s hs).continuousWithinAt
  | succ k ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin hU]
    refine ⟨fun s hs => (hd s hs).differentiableWithinAt, by simp, ?_⟩
    exact ((hb.of_le (by simp : (k : ℕ∞ω) ≤ ∞)).comp ih hm).congr
      fun s hs => (hd s hs).derivWithin (hU s hs)
-- End of contDiffOn_of_hasDerivWithinAt_comp

omit [CompleteSpace E] [I.Boundaryless] in
/-- The multiplier defining the prescribed volume is smooth up to the
initial time as a function of the actual Riemannian volume. -/
theorem JointMetricSmoothOn.factor {A V : ℝ} (hV : 0 < V) {g : ℝ → SmoothRiemannianMetric I M}
    (hg : JointMetricSmoothOn (Icc 0 A) g) :
    ContDiffOn ℝ ∞ (fun s => VolumeNormalization.factor V (g s)) (Icc 0 A) := by
  have h : ContDiffOn ℝ ∞ (fun s => V / VolumeNormalization.volume (g s)) (Icc 0 A) :=
    contDiffOn_const.div hg.volume fun _ _ => (volume_pos _).ne'
  exact h.rpow_const_of_ne fun _ _ => (div_pos hV (volume_pos _)).ne'
-- End of JointMetricSmoothOn.factor

variable {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
  {A B V : ℝ} (hV : 0 < V) (hA : 0 < A)
  (hg : JointMetricSmoothOn (Icc 0 A) S.base.metric) (hr : Ioo 0 A ⊆ D.regular)

include hS hV hA hg hr in
/-- Continuity of the differentiated multiplier and the mean scalar
extends the usual volume evolution to both endpoints of an ordinary window. -/
theorem factor_hasDerivWithinAt_Icc (s : ℝ) (hs : s ∈ Icc 0 A) :
    HasDerivWithinAt (fun r => factor V (S.base.metric r))
      ((2 / (Module.finrank ℝ E : ℝ)) * factor V (S.base.metric s) *
        averageScalar (S.base.metric s)) (Icc 0 A) s := by
  let a (r : ℝ) := factor V (S.base.metric r)
  let r (t : ℝ) := averageScalar (S.base.metric t)
  let n := (Module.finrank ℝ E : ℝ)
  have ha : ContDiffOn ℝ ∞ a (Icc 0 A) := hg.factor hV
  have hmean : ContinuousOn r (Icc 0 A) := hg.averageScalar.continuousOn
  have hd := uniqueDiffOn_Icc hA
  have hi : EqOn (derivWithin a (Icc 0 A)) (fun t => 2 / n * a t * r t) (Ioo 0 A) :=
    fun t ht => (factor_hasDerivAt S hS hV (hr ht)).hasDerivWithinAt.derivWithin
      (hd t ⟨ht.1.le, ht.2.le⟩)
  have he := hi.of_subset_closure (ha.derivWithin hd (by simp : ∞ + 1 ≤ (∞ : ℕ∞ω))).continuousOn
    ((continuousOn_const.mul ha.continuousOn).mul hmean) Ioo_subset_Icc_self
    (by rw [closure_Ioo hA.ne])
  exact ((ha.differentiableOn (by simp)) s hs).hasDerivWithinAt.congr_deriv (he hs)
-- End of factor_hasDerivWithinAt_Icc

include hS hA hg hr in
/-- Normalizing a classical ordinary flow by its genuine Riemannian volume
and a clock with the reciprocal volume speed gives a classical normalized
flow, including its right derivative at the starting time. -/
theorem classicalNormalizedOn_of_ordinary_clock
    (hPDE : ∀ s ∈ Icc 0 A, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivWithinAt (fun r => (S.base.metric r).inner x v w)
        (-2 * metricRicciAt (S.base.metric s) x (vec2 v w)) (Icc 0 A) s)
    (hB : 0 < B) {t : ℝ → ℝ} (hm : MapsTo t (Icc 0 B) (Icc 0 A))
    (hd : ∀ τ ∈ Icc 0 B, HasDerivWithinAt t (factor V (S.base.metric (t τ)))⁻¹ (Icc 0 B) τ) :
    IsClassicalNormalizedOn (fun τ => metric V hV (S.base.metric (t τ))) B := by
  let a (r : ℝ) := factor V (S.base.metric r)
  have ha (r : ℝ) : 0 < a r := factor_pos hV _
  have hsm : ContDiffOn ℝ ∞ a (Icc 0 A) := hg.factor hV
  have ht := contDiffOn_of_hasDerivWithinAt_comp (uniqueDiffOn_Icc hB)
    (hsm.inv fun r _ => (ha r).ne') hm hd
  refine ⟨?_, ?_⟩
  · unfold JointMetricSmoothOn
    apply metricCLMSection_jointContMDiffOn_of_chartGram_on
      (fun τ => metric V hV (S.base.metric (t τ))) (Icc 0 B)
    intro x i j
    let W := (trivializationAt E (TangentSpace I) x).baseSet
    have hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (Prod.fst : ℝ × M → ℝ) (Icc 0 B ×ˢ W) := contMDiff_fst.contMDiffOn
    have hfmap : MapsTo (Prod.fst : ℝ × M → ℝ) (Icc 0 B ×ˢ W) (Icc 0 B) := fun _ h => h.1
    have hscale := (hsm.comp ht hm).contMDiffOn.comp hf hfmap
    have htime := ht.contMDiffOn.comp hf hfmap
    have hmap : MapsTo (fun p : ℝ × M => (t p.1, p.2)) (Icc 0 B ×ˢ W) (Icc 0 A ×ˢ W) :=
      fun _ h => ⟨hm h.1, h.2⟩
    have hGram := (chartGramMatrix_joint_contMDiffOn S.base.metric _ hg x i j).comp
      (htime.prodMk contMDiff_snd.contMDiffOn) hmap
    simpa only [metric, chartGramMatrix_apply, scaleMetric_inner] using! hscale.mul hGram
  · intro τ hτ x v w
    let g := S.base.metric (t τ)
    let c := a (t τ)
    have hf := factor_hasDerivWithinAt_Icc S hS hV hA hg hr (t τ) (hm hτ)
    have hcoef := hPDE (t τ) (hm hτ) x v w
    apply ((hf.mul hcoef).comp τ (hd τ hτ) hm).congr_deriv
    simp only [metric, metricRicciAt_scaleMetric, averageScalar_scale, scaleMetric_inner]
    change ((2 / (Module.finrank ℝ E : ℝ)) * c * averageScalar g * g.inner x v w +
      c * (-2 * metricRicciAt g x (vec2 v w))) * c⁻¹ =
        -2 * metricRicciAt g x (vec2 v w) +
        (2 / (Module.finrank ℝ E : ℝ)) * (c⁻¹ * averageScalar g) * (c * g.inner x v w)
    have hc : c ≠ 0 := (ha (t τ)).ne'
    field_simp [hc]
    ring
-- End of classicalNormalizedOn_of_ordinary_clock

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator

omit [Nonempty M] in
/-- For a family jointly smooth through time zero, a late exponential
estimate for a fixed spatial derivative extends to all forward times by
enlarging only its multiplicative constant. -/
theorem exponential_metric_error_on_halfLine (g : ℝ → SmoothRiemannianMetric I M)
    (hg : ∀ B > 0, JointMetricSmoothOn (Icc 0 B) g)
    (N ref : SmoothRiemannianMetric I M) (j : ℕ) (η : ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hh : ∀ᶠ t in atTop, ∀ x, metricDerivNorm j (g t) N ref x ≤ C * Real.exp (-η * t)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ≥ 0, ∀ x, metricDerivNorm j (g t) N ref x ≤ D * Real.exp (-η * t) := by
  obtain ⟨A, hA⟩ := eventually_atTop.mp hh
  let B := max 1 A
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let F (z : ℝ × M) := metricDerivNorm j (g z.1) N ref z.2
  have hc : ContinuousOn F (Icc 0 B ×ˢ univ) := by
    apply metricDerivNorm_joint_continuousOn g (fun _ => N) (fun _ => ref) _ j
    intro x _
    refine ⟨(extChartAt I x).target, isOpen_extChartAt_target x, mem_extChartAt_target x,
      Subset.rfl, fun i k => ⟨chartGramOnE_joint_contDiffOn g _ (hg B hB) x i k, ?_, ?_⟩⟩
    · exact (chartGramOnE_contDiffOn N x i k).comp contDiffOn_snd (fun _ h => h.2)
    · exact (chartGramOnE_contDiffOn ref x i k).comp contDiffOn_snd (fun _ h => h.2)
  have hw : Continuous (fun z : ℝ × M => Real.exp (η * z.1)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_fst)
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_univ).bddAbove_image (hc.mul hw.continuousOn)
  refine ⟨max C K, hC.trans (le_max_left _ _), fun t ht x => ?_⟩
  by_cases h : t ≤ B
  · have hk : F (t, x) * Real.exp (η * t) ≤ K := hK ⟨(t, x), ⟨⟨ht, h⟩, mem_univ x⟩, rfl⟩
    have hl := mul_le_mul_of_nonneg_right (hk.trans (le_max_right C K)) (Real.exp_pos (-η * t)).le
    rwa [mul_assoc, ← Real.exp_add, (by ring : η * t + -η * t = 0), Real.exp_zero, mul_one] at hl
  · exact (hA t ((le_max_right 1 A).trans (le_of_not_ge h)) x).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
-- End of exponential_metric_error_on_halfLine

end DifferentialGeometry.PDE.RicciFlow.VolumeNormalization

end

end
