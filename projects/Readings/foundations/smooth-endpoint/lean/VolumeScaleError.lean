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
