/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors.
Portions copyright 2026 The DifferentialGeometry contributors, Apache License 2.0.

The seven sections on Hausdorff volume, local contraction, retained regions,
neck bands and event volume comparison adapt DifferentialGeometry revision
bafefb7ce5ce7e40417641d67e6e95727b7bba1f to the pinned book libraries.
Their attribution and Apache-2.0 license are reproduced at the end of this file.
The remaining sections retain the Ricci Flow Stacks Project's copyright.
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.VolumeGrowth
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.VolumeContinuity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.SlabScalarLowerBarrier
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalVolume
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySlices
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.InitialScalarBarrier
import Mathlib.Topology.Order.MonotoneConvergence
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Volume
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Restriction
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.ConnectedComponent
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import DifferentialGeometry.Geometry.Metric.ChartDistanceComparison
import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling
import DifferentialGeometry.Analysis.Integration.Measure.LocalRestriction
import Mathlib.Analysis.Matrix.Order
import DifferentialGeometry.Geometry.Metric.Distance.Topology
import DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.NormDiamond
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventSurvivorMap
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.GeometricCutoff
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutCap
import DifferentialGeometry.Topology.SigmaCompactOpen
import DifferentialGeometry.Analysis.Integration.Measure.PullbackCross
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.StaticCapDistance
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ChildComparisonLocalLength
import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCapSelectedManifolds
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ObservationTower
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ExtinctionExistenceReduction
import DifferentialGeometry.Geometry.Comparison.Volume.PointedConvergence
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.OpenRestrictionVolume
import DifferentialGeometry.Geometry.Metric.CompactExistence

/-! # The volume and number of distinct late-time cores

The main results are 'finset_pointedLimit_volumes_le_liminf' for a common sequence,
'finite_core_volume_budget' and 'finite_core_count' for one compatible surgery
flow, and 'ThreeSphereComponents.three_spheres_realize_budget' for an explicit
positive finite three-observer example.

Lean 4.35.0-rc3
DifferentialGeometry 10ddf1ae376ca4679fbeca5631e37de9f1a32342
Mathlib c55e6e786f49471c72fbddbec5415808896aec1e
-/

/-! # Normalized volume loss on smooth slabs and through surgery

At positive age `u = t + c`, the normalized volume of a closed Ricci flow has
derivative minus the weighted integral of `R + n / (2 * u)`. Under the
parabolic change of variables `t = Q * s`, the metric and the age are both
divided by `Q`, so this instantaneous integral acquires exactly the time
Jacobian `Q`.

On a finite three-dimensional surgery history, assume a scalar lower bound at
time zero and a compact terminal volume comparison for each controlled cap.
The integral of the defect over selected regions of the smooth stages, from
any observation time through the final slice, is bounded by the drop of the
normalized volume. The conclusion includes integrability up to surgery times.
-/

noncomputable section

open Set Filter MeasureTheory DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private local instance normalizedVolumeLossInstance1 : MeasurableSpace M := borel M
private local instance normalizedVolumeLossInstance2 : BorelSpace M := ⟨rfl⟩

/-- The normalized Riemannian volume of a metric at age `u`. -/
def normalizedVolume [SigmaCompactSpace M] (g : SmoothRiemannianMetric I M) (u : ℝ) : ℝ :=
  u ^ (-(Module.finrank ℝ E : ℝ) / 2) * (riemannianVolumeMeasure I M g univ).toReal

/-- Integral on a spatial set of the scalar curvature above the expanding lower
barrier, with the same age weight as the normalized volume. -/
def normalizedScalarDefectIntegral [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (u : ℝ) (A : Set M) : ℝ :=
  u ^ (-(Module.finrank ℝ E : ℝ) / 2) *
    ∫ x in A, (metricScalarAt g x + (Module.finrank ℝ E : ℝ) / (2 * u))
      ∂riemannianVolumeMeasure I M g

/-- Dividing the metric and its age by the physical time scale multiplies the
weighted curvature integral by exactly the Jacobian of the time substitution. -/
theorem normalizedScalarDefectIntegral_rescale [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (A : Set M) {Q u : ℝ} (hQ : 0 < Q) (hu : 0 < u) :
    normalizedScalarDefectIntegral (scaleMetric Q⁻¹ (inv_pos.mpr hQ) g) (u / Q) A =
      Q * normalizedScalarDefectIntegral g u A := by
  let n := Module.finrank ℝ E
  let p : ℝ := -(n : ℝ) / 2
  have hvolume : (Real.sqrt Q⁻¹) ^ n = Q ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_div_two_eq_sqrt _ (inv_nonneg.mpr hQ.le),
      ← Real.rpow_neg_eq_inv_rpow]
    congr 1
    dsimp [p]
    ring
  have hscalar (x : M) : metricScalarAt (scaleMetric Q⁻¹ (inv_pos.mpr hQ) g) x +
      (n : ℝ) / (2 * (u / Q)) = Q * (metricScalarAt g x + (n : ℝ) / (2 * u)) := by
    rw [metricScalarAt_scaleMetric, inv_inv]
    field_simp
  unfold normalizedScalarDefectIntegral
  change (u / Q) ^ p * (∫ x in A, _ + (n : ℝ) / (2 * (u / Q)) ∂_) = _
  simp_rw [hscalar]
  rw [volume_scaleMetric, Measure.restrict_smul, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), hvolume,
    integral_const_mul, Real.div_rpow hu.le hQ.le]
  let m := ∫ x in A, (metricScalarAt g x + (n : ℝ) / (2 * u)) ∂riemannianVolumeMeasure I M g
  change u ^ p / Q ^ p * (Q ^ p * (Q * m)) = Q * (u ^ p * m)
  rw [← mul_assoc, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hQ p).ne']
  ring

/-- The integral on a (possibly moving) family of subsets is unchanged by the
parabolic rescaling once time is integrated. The same physical sets are
tested at time `Q * s` on both sides. -/
theorem intervalIntegral_normalizedScalarDefectIntegral_rescale [SigmaCompactSpace M]
    (g : ℝ → SmoothRiemannianMetric I M) (A : ℝ → Set M) {Q a b c : ℝ} (hQ : 0 < Q)
    (hu : ∀ s ∈ uIcc a b, 0 < Q * s + c) :
    (∫ s in a..b, normalizedScalarDefectIntegral
      (scaleMetric Q⁻¹ (inv_pos.mpr hQ) (g (Q * s))) (s + c / Q) (A (Q * s))) =
      ∫ t in Q * a..Q * b, normalizedScalarDefectIntegral (g t) (t + c) (A t) := by
  calc
    _ = ∫ s in a..b, Q * normalizedScalarDefectIntegral
        (g (Q * s)) (Q * s + c) (A (Q * s)) := by
      apply intervalIntegral.integral_congr
      intro s hs
      have heq : s + c / Q = (Q * s + c) / Q := by field_simp
      dsimp only
      rw [heq, normalizedScalarDefectIntegral_rescale _ _ hQ (hu s hs)]
    _ = _ := by
      rw [intervalIntegral.integral_const_mul]
      exact intervalIntegral.smul_integral_comp_mul_left
        (fun t => normalizedScalarDefectIntegral (g t) (t + c) (A t)) Q

section Compact

variable [CompactSpace M] {D : RealTimeInterval}

private theorem normalizedScalarDefectIntegral_univ
    (g : SmoothRiemannianMetric I M) (u : ℝ) :
    normalizedScalarDefectIntegral g u univ =
      u ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        ((∫ x, metricScalarAt g x ∂riemannianVolumeMeasure I M g) +
          (riemannianVolumeMeasure I M g univ).toReal *
            ((Module.finrank ℝ E : ℝ) / (2 * u))) := by
  let := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hR := (metricScalar_smooth g).continuous.integrable_of_hasCompactSupport
    (μ := riemannianVolumeMeasure I M g) (HasCompactSupport.of_compactSpace _)
  simp only [normalizedScalarDefectIntegral, Measure.restrict_univ,
    integral_add hR (integrable_const _),
    integral_const, Measure.real_def, smul_eq_mul]

/-- The derivative of the normalized volume is minus the actual scalar defect
integral on the entire compact slice. -/
theorem SolutionOn.hasDerivAt_normalizedVolume
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {t c : ℝ} (ht : t ∈ D.regular) (hu : 0 < t + c) :
    HasDerivAt (fun s => normalizedVolume (S.family.metric s) (s + c))
      (-normalizedScalarDefectIntegral (S.family.metric t) (t + c) univ) t := by
  let p : ℝ := -(Module.finrank ℝ E : ℝ) / 2
  have hw : HasDerivAt (fun s : ℝ => (s + c) ^ p) (p * (t + c) ^ (p - 1)) t := by
    simpa only [id_eq, one_mul] using
      (((hasDerivAt_id t).add_const c).rpow_const (p := p) (Or.inl hu.ne'))
  apply (hw.mul (S.hasDerivAt_volume hS ht)).congr_deriv
  rw [normalizedScalarDefectIntegral_univ, Real.rpow_sub_one hu.ne']
  change _ + (t + c) ^ p * (-(∫ x, metricScalarAt (S.family.metric t) x
    ∂riemannianVolumeMeasure I M (S.family.metric t))) = _
  dsimp [p]
  rw [div_mul_eq_div_div]
  ring

/-- For a fixed measurable subset of a compact slice, its normalized scalar
defect integral depends continuously on time, including endpoints in the flow
carrier. -/
theorem SolutionOn.continuousOn_normalizedScalarDefectIntegral
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {J : Set ℝ} (hJ : J ⊆ D.carrier) {c : ℝ} (hu : ∀ t ∈ J, 0 < t + c)
    {A : Set M} (hA : MeasurableSet A) :
    ContinuousOn (fun t => normalizedScalarDefectIntegral (S.family.metric t) (t + c) A) J := by
  let g := S.family.metric
  let q := g 0
  let μ := riemannianVolumeMeasure I M q
  let := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace q
  let n : ℝ := Module.finrank ℝ E
  let F (t : ℝ) (x : M) := S.scalar t x + n / (2 * (t + c))
  have hρ := riemannianVolumeDensity_family_continuousOn q g
    hS.smoothMetric.metricTensor_cont.continuousOn_chartGram
  have hF : ContinuousOn (fun p : ℝ × M => F p.1 p.2) (J ×ˢ univ) := by
    apply (hS.scalarCont.mono (prod_mono hJ Subset.rfl)).add
    exact continuousOn_const.div (continuousOn_const.mul (continuousOn_fst.add continuousOn_const))
      (fun p hp => mul_ne_zero (by norm_num) (hu p.1 hp.1).ne')
  have hprod := (hρ.mono (prod_mono hJ Subset.rfl)).mul hF
  have hc := _root_.continuousOn_integral_of_compact_support (μ := μ.restrict A)
    (f := fun t x => riemannianVolumeDensity q (g t) x * F t x)
    (s := J) isCompact_univ hprod (fun _ x _ hx => (hx (mem_univ x)).elim)
  apply ((continuousOn_id.add continuousOn_const).rpow_const
    (p := -(Module.finrank ℝ E : ℝ) / 2) (fun t ht => Or.inl (hu t ht).ne')).mul
  apply hc.congr
  intro t _
  change (∫ x in A, F t x ∂riemannianVolumeMeasure I M (g t)) =
    ∫ x in A, riemannianVolumeDensity q (g t) x * F t x ∂μ
  rw [← integral_indicator hA, integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul q,
    ← integral_indicator hA]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ A <;> simp [hx, smul_eq_mul]

/-- On a smooth slab (possibly closed only at its two time endpoints), the
integrated defect equals the difference of its normalized endpoint volumes. -/
theorem SolutionOn.intervalIntegral_normalizedScalarDefectIntegral
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b c : ℝ} (hab : a ≤ b) (hslab : Icc a b ⊆ D.carrier)
    (hreg : Ioo a b ⊆ D.regular) (ha : 0 < a + c) :
    (∫ t in a..b, normalizedScalarDefectIntegral (S.family.metric t) (t + c) univ) =
      normalizedVolume (S.family.metric a) (a + c) -
        normalizedVolume (S.family.metric b) (b + c) := by
  have hu (t : ℝ) (ht : t ∈ Icc a b) : 0 < t + c := ha.trans_le (add_le_add_left ht.1 c)
  have hcont : ContinuousOn (fun t => -normalizedVolume (S.family.metric t) (t + c)) (Icc a b) :=
    (((continuousOn_id.add continuousOn_const).rpow_const
      (fun t ht => Or.inl (hu t ht).ne')).mul ((S.continuousOn_volume hS).mono hslab)).neg
  have hc := S.continuousOn_normalizedScalarDefectIntegral hS hslab hu MeasurableSet.univ
  have hint : IntervalIntegrable (fun t => normalizedScalarDefectIntegral (S.family.metric t)
      (t + c) univ) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le hab]
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont
    (fun t ht => by simpa only [neg_neg, Pi.neg_def] using
      (S.hasDerivAt_normalizedVolume hS (hreg ht) (hu t ⟨ht.1.le, ht.2.le⟩)).neg) hint
  simpa only [neg_sub_neg] using heq

/-- Under the scalar lower barrier, the defect in any fixed measurable subset
of a smooth slab is bounded by the normalized volume drop of the whole flow. -/
theorem SolutionOn.set_defectIntegral_le_normalizedVolume_drop
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b c : ℝ} (hab : a ≤ b) (hslab : Icc a b ⊆ D.carrier)
    (hreg : Ioo a b ⊆ D.regular) (ha : 0 < a + c)
    (hscalar : ∀ t ∈ Icc a b, ∀ x,
      -(Module.finrank ℝ E : ℝ) / (2 * (t + c)) ≤ S.scalar t x)
    {A : Set M} (hA : MeasurableSet A) :
    (∫ t in a..b, normalizedScalarDefectIntegral (S.family.metric t) (t + c) A) ≤
      normalizedVolume (S.family.metric a) (a + c) -
        normalizedVolume (S.family.metric b) (b + c) := by
  rw [← S.intervalIntegral_normalizedScalarDefectIntegral hS hab hslab hreg ha]
  have hu (t : ℝ) (ht : t ∈ Icc a b) : 0 < t + c := ha.trans_le (add_le_add_left ht.1 c)
  have hint {B : Set M} (hB : MeasurableSet B) :
      IntervalIntegrable (fun t => normalizedScalarDefectIntegral (S.family.metric t) (t + c) B)
        volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact S.continuousOn_normalizedScalarDefectIntegral hS hslab hu hB
  apply intervalIntegral.integral_mono_on hab (hint hA) (hint MeasurableSet.univ)
  intro t ht
  let g := S.family.metric t
  let := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  unfold normalizedScalarDefectIntegral
  rw [Measure.restrict_univ]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (hu t ht).le _)
  apply setIntegral_le_integral
  · exact ((metricScalar_smooth g).continuous.add continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · filter_upwards with x
    have hb := hscalar t ht x
    change -(Module.finrank ℝ E : ℝ) / (2 * (t + c)) ≤ metricScalarAt g x at hb
    rw [neg_div] at hb
    change 0 ≤ metricScalarAt g x + _
    linarith only [hb]

end Compact

namespace Surgery.Topology

universe u

variable {P Q : OrientedThreeStage.{u}} {a s : ℝ}

private local instance normalizedVolumeLossInstance3 (P : OrientedThreeStage.{u}) : MeasurableSpace P.Carrier := borel P.Carrier
private local instance normalizedVolumeLossInstance4 (P : OrientedThreeStage.{u}) : BorelSpace P.Carrier := ⟨rfl⟩
private local instance normalizedVolumeLossInstance5 (G : P.IncomingSlab a s) : SigmaCompactSpace G.terminalRegularOpen :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel G.terminalRegularOpen.isOpen)

/-- A controlled surgery cannot increase the normalized volume past its value
at any earlier time in the incoming slab. The input comparison is between the
actual post-surgery volume and a compact part of the terminal regular metric.
The scalar lower barrier follows from its value at the initial time. -/
theorem MetricCutCapEvent.normalizedVolume_output_le
    (E : MetricCutCapEvent P Q a s) {c b : ℝ} (ha : 0 ≤ a) (hc : 0 < c)
    (hb : b ∈ Ico a s)
    (hinit : ∀ x, -3 / (2 * (a + c)) ≤ metricScalarAt (E.incoming.flow.base.metric a) x)
    {F : Set E.incoming.terminalRegularOpen} (hF : IsCompact F)
    (hcap : riemannianVolumeMeasure ThreeModel Q.Carrier E.outputMetric univ ≤
      riemannianVolumeMeasure ThreeModel E.incoming.terminalRegularOpen E.terminal.metric F) :
    normalizedVolume E.outputMetric (s + c) ≤
      normalizedVolume (E.incoming.flow.base.metric b) (b + c) := by
  let g := E.incoming.flow.base.metric
  let Wb := normalizedVolume (g b) (b + c)
  let w (t : ℝ) := (t + c) ^ (-3 / 2 : ℝ)
  have hws : 0 < w s := Real.rpow_pos_of_pos (by linarith [hb.1,hb.2]) _
  let := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace E.outputMetric
  let := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g b)
  have hWb : 0 ≤ Wb := mul_nonneg (Real.rpow_nonneg (by linarith [hb.1]) _) ENNReal.toReal_nonneg
  have hpre : ∀ᶠ t in 𝓝[<] s, riemannianVolumeMeasure ThreeModel P.Carrier (g t) univ ≤
      ENNReal.ofReal (Wb / w s) := by
    filter_upwards [Ioo_mem_nhdsLT hb.2] with t ht
    have hslab : Icc b t ⊆ (RealTimeInterval.closedOpen a s E.incoming.lt).carrier :=
      fun _ hy => ⟨hb.1.trans hy.1, hy.2.trans_lt ht.2⟩
    have hreg : Ioo b t ⊆ (RealTimeInterval.closedOpen a s E.incoming.lt).regular :=
      fun _ hy => ⟨hb.1.trans_lt hy.1, hy.2.trans ht.2⟩
    have hbar (v : ℝ) (hv : v ∈ Icc b t) (x : P.Carrier) :
        -(Module.finrank ℝ ThreeSpace : ℝ) / (2 * (v + c)) ≤ E.incoming.flow.scalar v x := by
      change -(Module.finrank ℝ ThreeSpace : ℝ) / (2 * (v + c)) ≤
        metricScalarAt (E.incoming.flow.base.metric v) x
      simpa only [ThreeSpace, finrank_euclideanSpace_fin, Nat.cast_ofNat] using
        incomingSlab_scalarLowerBarrier_le ha hc E.incoming hinit (hslab hv) x
    have h := E.incoming.flow.set_defectIntegral_le_normalizedVolume_drop
      E.incoming.equation ht.1.le hslab hreg (by linarith [hb.1]) hbar MeasurableSet.empty
    have hmono : normalizedVolume (g t) (t + c) ≤ Wb := by
      simpa only [normalizedScalarDefectIntegral, setIntegral_empty, mul_zero,
        intervalIntegral.integral_zero, sub_nonneg, g, Wb, SolutionOn.family_metric] using h
    have hwt : w s ≤ w t := Real.rpow_le_rpow_of_nonpos (by linarith [hb.1,ht.1])
      (by linarith [ht.2]) (by norm_num)
    let := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g t)
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    apply ENNReal.ofReal_le_ofReal
    apply (le_div_iff₀ hws).2
    calc
      _ = w s * (riemannianVolumeMeasure ThreeModel P.Carrier (g t) univ).toReal := mul_comm _ _
      _ ≤ w t * _ := mul_le_mul_of_nonneg_right hwt ENNReal.toReal_nonneg
      _ ≤ Wb := by simpa only [normalizedVolume, ThreeSpace, finrank_euclideanSpace_fin,
        Nat.cast_ofNat, w] using hmono
  have hend := hcap.trans (E.terminal.volume_compact_le_of_eventually_volume_le hF hpre)
  have hre := ENNReal.toReal_mono ENNReal.ofReal_ne_top hend
  rw [ENNReal.toReal_ofReal (div_nonneg hWb hws.le)] at hre
  have hfinal := (le_div_iff₀ hws).1 hre
  simpa only [normalizedVolume, ThreeSpace, finrank_euclideanSpace_fin, Nat.cast_ofNat,
    mul_comm _ (w s), w, Wb] using hfinal

private theorem integral_le_at_right_endpoint {f : ℝ → ℝ} {a s C : ℝ} (has : a < s)
    (hcont : ∀ b ∈ Ioo a s, ContinuousOn f (Icc a b))
    (hnn : ∀ t ∈ Ico a s, 0 ≤ f t)
    (hbound : ∀ b ∈ Ioo a s, (∫ t in a..b, f t) ≤ C) :
    IntervalIntegrable f volume a s ∧ (∫ t in a..s, f t) ≤ C := by
  obtain ⟨b, _, hb, hlim⟩ := exists_seq_strictMono_tendsto' has
  have hint : IntegrableOn f (Ioc a s) volume := by
    refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_right (I := C) (b := b) ?_ hlim ?_
    · intro i
      exact ((hcont (b i) (hb i)).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    · apply Eventually.of_forall
      intro i
      rw [← intervalIntegral.integral_of_le (hb i).1.le]
      refine (le_of_eq (intervalIntegral.integral_congr ?_)).trans (hbound (b i) (hb i))
      intro t ht
      rw [uIcc_of_le (hb i).1.le] at ht
      exact Real.norm_of_nonneg (hnn t ⟨ht.1, ht.2.trans_lt (hb i).2⟩)
  have hi : IntervalIntegrable f volume a s :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le has.le).2 hint
  have hwithin : Tendsto b atTop (𝓝[uIcc a s] s) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall fun i =>
      (uIcc_of_le has.le).symm ▸ ⟨(hb i).1.le, (hb i).2.le⟩⟩
  have hconv := ((intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc) s
    right_mem_uIcc).tendsto.comp hwithin
  exact ⟨hi, le_of_tendsto hconv (Eventually.of_forall fun i => hbound (b i) (hb i))⟩

/-- The space-time scalar defect of a fixed measurable part of the incoming
slice is integrable all the way to a surgery. Its integral is bounded by the
difference between the initial and post-surgery normalized volumes. -/
theorem MetricCutCapEvent.integrable_and_defectIntegral_le_normalizedVolume_drop
    (E : MetricCutCapEvent P Q a s) {c r : ℝ} (hr : r ∈ Ico a s) (ha : 0 ≤ a) (hc : 0 < c)
    (hinit : ∀ x, -3 / (2 * (a + c)) ≤ metricScalarAt (E.incoming.flow.base.metric a) x)
    {F : Set E.incoming.terminalRegularOpen} (hF : IsCompact F)
    (hcap : riemannianVolumeMeasure ThreeModel Q.Carrier E.outputMetric univ ≤
      riemannianVolumeMeasure ThreeModel E.incoming.terminalRegularOpen E.terminal.metric F)
    {A : Set P.Carrier} (hA : MeasurableSet A) :
    IntervalIntegrable (fun t => normalizedScalarDefectIntegral (E.incoming.flow.base.metric t)
      (t + c) A) volume r s ∧
    (∫ t in r..s, normalizedScalarDefectIntegral (E.incoming.flow.base.metric t) (t + c) A) ≤
      normalizedVolume (E.incoming.flow.base.metric r) (r + c) -
        normalizedVolume E.outputMetric (s + c) := by
  have hbar (t : ℝ) (ht : t ∈ Ico a s) (x : P.Carrier) :
      -(Module.finrank ℝ ThreeSpace : ℝ) / (2 * (t + c)) ≤
        metricScalarAt (E.incoming.flow.base.metric t) x := by
    simpa only [ThreeSpace, finrank_euclideanSpace_fin, Nat.cast_ofNat] using
      incomingSlab_scalarLowerBarrier_le ha hc E.incoming hinit ht x
  apply integral_le_at_right_endpoint hr.2
  · intro b hb
    apply E.incoming.flow.continuousOn_normalizedScalarDefectIntegral E.incoming.equation
      (fun _ ht => ⟨hr.1.trans ht.1, ht.2.trans_lt hb.2⟩) _ hA
    intro t ht
    linarith [ht.1, hr.1]
  · intro t ht
    apply mul_nonneg (Real.rpow_nonneg (by linarith [ht.1, hr.1]) _) (integral_nonneg _)
    intro x
    have hb := hbar t ⟨hr.1.trans ht.1, ht.2⟩ x
    rw [neg_div] at hb
    change 0 ≤ metricScalarAt (E.incoming.flow.base.metric t) x + _
    linarith only [hb]
  · intro b hb
    have hprefix := E.incoming.flow.set_defectIntegral_le_normalizedVolume_drop
      E.incoming.equation hb.1.le (fun _ ht => ⟨hr.1.trans ht.1, ht.2.trans_lt hb.2⟩)
      (fun _ ht => ⟨hr.1.trans_lt ht.1, ht.2.trans hb.2⟩)
      (add_pos_of_nonneg_of_pos (ha.trans hr.1) hc)
      (fun t ht x => hbar t ⟨hr.1.trans ht.1, ht.2.trans_lt hb.2⟩ x) hA
    exact hprefix.trans (sub_le_sub_left
      (E.normalizedVolume_output_le ha hc ⟨hr.1.trans hb.1.le, hb.2⟩ hinit hF hcap) _)

private theorem ObservedHistory.integrable_stages_and_sum_le
    (H : ObservedHistory.{u}) {c : ℝ} (hc : 0 < c) {params : CutoffParameters}
    (cutoff : ∀ i : Fin H.eventCount, GeometricCutoffRecord H i params)
    (h0 : ∀ x, -3 / (2 * c) ≤ metricScalarAt (H.initialMetric 0) x)
    (hcap : ∀ i : Fin H.eventCount, ∃ F : Set (H.event i).incoming.terminalRegularOpen,
      IsCompact F ∧ riemannianVolumeMeasure ThreeModel (H.stage i.succ).Carrier
        (H.event i).outputMetric univ ≤ riemannianVolumeMeasure ThreeModel
          (H.event i).incoming.terminalRegularOpen (H.event i).terminal.metric F)
    (r : Icc (0 : ℝ) H.horizon) (A : (j : Fin (H.eventCount + 1)) → Set (H.stage j).Carrier)
    (hA : ∀ j, MeasurableSet (A j)) :
    (∀ i : Fin H.eventCount, IntervalIntegrable (fun t => normalizedScalarDefectIntegral
      (H.stageMetric i.castSucc t) (t + c) (A i.castSucc)) volume
        (max r.1 (H.time i.castSucc)) (max r.1 (H.time i.succ))) ∧
    IntervalIntegrable (fun t => normalizedScalarDefectIntegral
      (H.stageMetric (Fin.last H.eventCount) t) (t + c) (A (Fin.last H.eventCount))) volume
        (max r.1 (H.time (Fin.last H.eventCount))) H.horizon ∧
    (∑ i : Fin H.eventCount, ∫ t in max r.1 (H.time i.castSucc)..max r.1 (H.time i.succ),
        normalizedScalarDefectIntegral (H.stageMetric i.castSucc t) (t + c) (A i.castSucc)) +
      (∫ t in max r.1 (H.time (Fin.last H.eventCount))..H.horizon,
        normalizedScalarDefectIntegral (H.stageMetric (Fin.last H.eventCount) t)
          (t + c) (A (Fin.last H.eventCount))) ≤
      normalizedVolume (H.stageMetric (H.activeStage r) r.1) (r.1 + c) -
        normalizedVolume (H.stageMetric (Fin.last H.eventCount) H.horizon) (H.horizon + c) := by
  let Wr := normalizedVolume (H.stageMetric (H.activeStage r) r.1) (r.1 + c)
  let z (j : Fin (H.eventCount + 1)) :=
    if H.time j ≤ r.1 then Wr else normalizedVolume (H.initialMetric j) (H.time j + c)
  have hstage := stageInitial_scalarLowerBound_of_history cutoff hc
    (by simpa [H.time_zero] using h0)
  have hstep (i : Fin H.eventCount) :
      IntervalIntegrable (fun t => normalizedScalarDefectIntegral
        (H.stageMetric i.castSucc t) (t + c) (A i.castSucc)) volume
          (max r.1 (H.time i.castSucc)) (max r.1 (H.time i.succ)) ∧
      (∫ t in max r.1 (H.time i.castSucc)..max r.1 (H.time i.succ),
        normalizedScalarDefectIntegral (H.stageMetric i.castSucc t) (t + c) (A i.castSucc)) ≤
        z i.castSucc - z i.succ := by
    by_cases hbefore : H.time i.succ ≤ r.1
    · have hstart := (H.time_strictMono.monotone (Fin.castSucc_lt_succ (i := i)).le).trans hbefore
      simp only [z, ite_eq_left hbefore, ite_eq_left hstart, max_eq_left hbefore,
        max_eq_left hstart, intervalIntegral.integral_same, sub_self, le_refl,
        IntervalIntegrable.refl, and_self]
    · have hevent := lt_of_not_ge hbefore
      have htimes := H.time_strictMono (Fin.castSucc_lt_succ (i := i))
      have hr : max r.1 (H.time i.castSucc) ∈ Ico (H.time i.castSucc) (H.time i.succ) :=
        ⟨le_max_right _ _, max_lt hevent htimes⟩
      have hz : normalizedVolume
          ((H.event i).incoming.flow.base.metric (max r.1 (H.time i.castSucc)))
          (max r.1 (H.time i.castSucc) + c) = z i.castSucc := by
        by_cases hstart : H.time i.castSucc ≤ r.1
        · have hi : H.activeStage r = i.castSucc := by
            apply H.activeStage_eq_of_maximal r _ hstart
            intro k hk
            by_contra h
            have hsk : i.succ ≤ k := by
              rw [Fin.le_iff_val_le_val] at h ⊢
              simp only [Fin.val_castSucc, Fin.val_succ] at h ⊢
              omega
            exact hbefore ((H.time_strictMono.monotone hsk).trans hk)
          simp only [z, ite_eq_left hstart, max_eq_left hstart, Wr]
          have h := congrArg (fun j : Fin (H.eventCount + 1) =>
            normalizedVolume (H.stageMetric j r.1) (r.1 + c)) hi.symm
          simpa only [stageMetric, Fin.lastCases_castSucc] using h
        · simp only [z, ite_eq_right hstart, max_eq_right (not_le.mp hstart).le, H.event_initial]
      obtain ⟨F, hF, hpost⟩ := hcap i
      have h := ((H.event i).integrable_and_defectIntegral_le_normalizedVolume_drop hr
        (H.time_nonneg i.castSucc) hc (by rw [H.event_initial]; exact hstage i.castSucc)
        hF hpost (hA i.castSucc))
      rw [hz, H.event_output] at h
      simpa only [stageMetric, Fin.lastCases_castSucc, max_eq_right hevent.le,
        z, ite_eq_right hbefore] using h
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hstep i).2)
  have htel : (∑ i : Fin H.eventCount, (z i.castSucc - z i.succ)) =
      z 0 - z (Fin.last H.eventCount) := by
    have h1 := Fin.sum_univ_castSucc z
    have h2 := Fin.sum_univ_succ z
    rw [Finset.sum_sub_distrib]
    linarith only [h1, h2]
  rw [htel] at hsum
  let j := Fin.last H.eventCount
  let b := max r.1 (H.time j)
  have hb : b ∈ Icc (H.time j) H.horizon := ⟨le_max_right _ _, max_le r.2.2 H.time_le_horizon⟩
  have hz : normalizedVolume (H.stageMetric j b) (b + c) = z j := by
    by_cases ht : H.time j ≤ r.1
    · have hj : H.activeStage r = j := le_antisymm (Fin.le_last _) (H.le_activeStage r j ht)
      simp only [Wr, z, ite_eq_left ht, b, max_eq_left ht]
      have h := congrArg (fun i : Fin (H.eventCount + 1) =>
        normalizedVolume (H.stageMetric i r.1) (r.1 + c)) hj.symm
      exact h
    · simp only [z, ite_eq_right ht, b, max_eq_right (not_le.mp ht).le, H.stageMetric_initial]
  have hlast : IntervalIntegrable (fun t => normalizedScalarDefectIntegral
        (H.stageMetric j t) (t + c) (A j)) volume b H.horizon ∧
      (∫ t in b..H.horizon, normalizedScalarDefectIntegral
        (H.stageMetric j t) (t + c) (A j)) ≤
      z j - normalizedVolume (H.stageMetric j H.horizon) (H.horizon + c) := by
    rw [← hz]
    by_cases hfin : H.time j < H.horizon
    · let G := H.finalSlab hfin
      have hbar (t : ℝ) (ht : t ∈ Icc b H.horizon) (x : (H.stage j).Carrier) :
          -(Module.finrank ℝ ThreeSpace : ℝ) / (2 * (t + c)) ≤ G.flow.scalar t x := by
        change -(Module.finrank ℝ ThreeSpace : ℝ) / (2 * (t + c)) ≤ metricScalarAt _ x
        simpa only [ThreeSpace, finrank_euclideanSpace_fin, Nat.cast_ofNat] using
          closedSlab_scalarLowerBarrier_le hfin (H.time_nonneg j) hc G
            (by dsimp [G]; rw [H.final_initial]; exact hstage j) ⟨hb.1.trans ht.1, ht.2⟩ x
      have h := G.flow.set_defectIntegral_le_normalizedVolume_drop G.equation hb.2
        (fun _ ht => ⟨hb.1.trans ht.1, ht.2⟩) (fun _ ht => ⟨hb.1.trans_lt ht.1, ht.2⟩)
        (add_pos_of_nonneg_of_pos ((H.time_nonneg j).trans hb.1) hc) hbar (hA j)
      have hint : IntervalIntegrable (fun t => normalizedScalarDefectIntegral
          (G.flow.family.metric t) (t + c) (A j)) volume b H.horizon := by
        apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le hb.2]
        exact G.flow.continuousOn_normalizedScalarDefectIntegral G.equation
          (fun _ ht => ⟨hb.1.trans ht.1, ht.2⟩)
          (fun _ ht => add_pos_of_nonneg_of_pos ((H.time_nonneg j).trans (hb.1.trans ht.1)) hc)
          (hA j)
      change H.time (Fin.last H.eventCount) < H.horizon at hfin
      simpa only [stageMetric, j, G, Fin.lastCases_last, dite_eq_left hfin,
        SolutionOn.family_metric] using And.intro hint h
    · have heq : b = H.horizon := le_antisymm hb.2 ((not_lt.mp hfin).trans hb.1)
      simp only [heq, intervalIntegral.integral_same, sub_self, le_refl, IntervalIntegrable.refl,
        and_self]
  have hz0 : z 0 = Wr := by simp only [z, H.time_zero, ite_eq_left r.2.1]
  rw [hz0] at hsum
  refine ⟨fun i => (hstep i).1, hlast.1, ?_⟩
  exact (add_le_add hsum hlast.2).trans_eq (by dsimp only [j, Wr]; ring)

/-- On a finite observed history the summed scalar defect of selected spatial
sets is bounded by the normalized volume drop from any starting time to the
observation horizon. A stage ending before the starting time contributes a
zero-length interval. Each event uses the compact-core volume comparison of
the controlled cap construction, and the initial scalar bound propagates
through its actual geometric cutoff records. -/
theorem ObservedHistory.sum_defectIntegral_le_normalizedVolume_drop
    (H : ObservedHistory.{u}) {c : ℝ} (hc : 0 < c) {params : CutoffParameters}
    (cutoff : ∀ i : Fin H.eventCount, GeometricCutoffRecord H i params)
    (h0 : ∀ x, -3 / (2 * c) ≤ metricScalarAt (H.initialMetric 0) x)
    (hcap : ∀ i : Fin H.eventCount, ∃ F : Set (H.event i).incoming.terminalRegularOpen,
      IsCompact F ∧ riemannianVolumeMeasure ThreeModel (H.stage i.succ).Carrier
        (H.event i).outputMetric univ ≤ riemannianVolumeMeasure ThreeModel
          (H.event i).incoming.terminalRegularOpen (H.event i).terminal.metric F)
    (r : Icc (0 : ℝ) H.horizon) (A : (j : Fin (H.eventCount + 1)) → Set (H.stage j).Carrier)
    (hA : ∀ j, MeasurableSet (A j)) :
    (∑ i : Fin H.eventCount, ∫ t in max r.1 (H.time i.castSucc)..max r.1 (H.time i.succ),
        normalizedScalarDefectIntegral (H.stageMetric i.castSucc t) (t + c) (A i.castSucc)) +
      (∫ t in max r.1 (H.time (Fin.last H.eventCount))..H.horizon,
        normalizedScalarDefectIntegral (H.stageMetric (Fin.last H.eventCount) t)
          (t + c) (A (Fin.last H.eventCount))) ≤
      normalizedVolume (H.stageMetric (H.activeStage r) r.1) (r.1 + c) -
        normalizedVolume (H.stageMetric (Fin.last H.eventCount) H.horizon) (H.horizon + c) := by
  exact (H.integrable_stages_and_sum_le hc cutoff h0 hcap r A hA).2.2

/-- Integrate a real-valued observation on a finite surgery history, starting at
any time. On the interior of each stage after the starting time, the observation
is the intrinsic scalar defect integral on a specified measurable spatial set.
Values at the finitely many surgery times and at either endpoint are arbitrary. -/
theorem ObservedHistory.integrable_and_integral_le_normalizedVolume_drop_of_stage_eq
    (H : ObservedHistory.{u}) {c : ℝ} (hc : 0 < c) {params : CutoffParameters}
    (cutoff : ∀ i : Fin H.eventCount, GeometricCutoffRecord H i params)
    (h0 : ∀ x, -3 / (2 * c) ≤ metricScalarAt (H.initialMetric 0) x)
    (hcap : ∀ i : Fin H.eventCount, ∃ F : Set (H.event i).incoming.terminalRegularOpen,
      IsCompact F ∧ riemannianVolumeMeasure ThreeModel (H.stage i.succ).Carrier
        (H.event i).outputMetric univ ≤ riemannianVolumeMeasure ThreeModel
          (H.event i).incoming.terminalRegularOpen (H.event i).terminal.metric F)
    (r : Icc (0 : ℝ) H.horizon) (A : (j : Fin (H.eventCount + 1)) → Set (H.stage j).Carrier)
    (hA : ∀ j, MeasurableSet (A j)) {d : ℝ → ℝ}
    (hd : ∀ j, ∀ t ∈ interior (H.stageDomain j), r.1 < t →
      d t = normalizedScalarDefectIntegral (H.stageMetric j t) (t + c) (A j)) :
    IntervalIntegrable d volume r.1 H.horizon ∧
    (∫ t in r.1..H.horizon, d t) ≤
      normalizedVolume (H.stageMetric (H.activeStage r) r.1) (r.1 + c) -
        normalizedVolume (H.stageMetric (Fin.last H.eventCount) H.horizon) (H.horizon + c) := by
  obtain ⟨hpre, hlast, hbound⟩ := H.integrable_stages_and_sum_le hc cutoff h0 hcap r A hA
  let cuts (j : Fin (H.eventCount + 1)) := max r.1 (H.time j)
  let K (j : Fin (H.eventCount + 1)) (t : ℝ) :=
    normalizedScalarDefectIntegral (H.stageMetric j t) (t + c) (A j)
  let j := Fin.last H.eventCount
  have hcuts : Monotone cuts := fun _ _ h => max_le_max_left _ (H.time_strictMono.monotone h)
  have heq (i : Fin H.eventCount) :
      EqOn d (K i.castSucc) (uIoo (cuts i.castSucc) (cuts i.succ)) := by
    rw [uIoo_of_le (hcuts (Fin.castSucc_lt_succ (i := i)).le)]
    intro t ht
    have hrt := (le_max_left _ _).trans_lt ht.1
    apply hd i.castSucc t _ hrt
    have hlo := (le_max_right _ _).trans_lt ht.1
    have hhi := (lt_max_iff.mp ht.2).resolve_left (not_lt.mpr hrt.le)
    simpa only [stageDomain, Fin.lastCases_castSucc, interior_Ico, mem_Ioo] using And.intro hlo hhi
  have hlast_eq : EqOn d (K j) (uIoo (cuts j) H.horizon) := by
    rw [uIoo_of_le (max_le r.2.2 H.time_le_horizon)]
    intro t ht
    apply hd j t _ ((le_max_left _ _).trans_lt ht.1)
    simpa only [j, stageDomain, Fin.lastCases_last, interior_Icc, mem_Ioo]
      using And.intro ((le_max_right _ _).trans_lt ht.1) ht.2
  have hi (i : Fin H.eventCount) : IntervalIntegrable d volume (cuts i.castSucc) (cuts i.succ) :=
    (hpre i).congr_uIoo (heq i).symm
  have hend : IntervalIntegrable d volume (cuts j) H.horizon := hlast.congr_uIoo hlast_eq.symm
  have hp (k : Fin (H.eventCount + 1)) : IntervalIntegrable d volume (cuts 0) (cuts k) :=
    Fin.induction (IntervalIntegrable.refl) (fun i ih => ih.trans (hi i)) k
  have hzero : cuts 0 = r.1 := by simp only [cuts, H.time_zero, max_eq_left r.2.1]
  refine ⟨hzero ▸ (hp j).trans hend, ?_⟩
  let P (k : Fin (H.eventCount + 1)) := ∫ t in cuts 0..cuts k, d t
  have hpart (i : Fin H.eventCount) :
      (∫ t in cuts i.castSucc..cuts i.succ, K i.castSucc t) = P i.succ - P i.castSucc := by
    rw [← intervalIntegral.integral_congr_uIoo (heq i)]
    have h := intervalIntegral.integral_add_adjacent_intervals (hp i.castSucc) (hi i)
    dsimp only [P]
    linarith only [h]
  have htel : (∑ i : Fin H.eventCount, (P i.succ - P i.castSucc)) = P j := by
    have h1 := Fin.sum_univ_castSucc P
    have h2 := Fin.sum_univ_succ P
    have hP : P 0 = 0 := intervalIntegral.integral_same
    rw [Finset.sum_sub_distrib]
    dsimp only [j]
    linarith only [h1, h2, hP]
  change (∑ i : Fin H.eventCount, ∫ t in cuts i.castSucc..cuts i.succ, K i.castSucc t) +
    (∫ t in cuts j..H.horizon, K j t) ≤ _ at hbound
  simp_rw [hpart] at hbound
  rw [htel, ← intervalIntegral.integral_congr_uIoo hlast_eq] at hbound
  dsimp only [P] at hbound
  rwa [intervalIntegral.integral_add_adjacent_intervals (hp j) hend, hzero] at hbound

end Surgery.Topology

end DifferentialGeometry.PDE.RicciFlow

end

/-! # The normalized volume at infinity on a surgery flow

The finite histories in an observation tower give the same Riemannian metric
at a common time. Their normalized volumes therefore define one function. Its
monotonicity follows from the finite-history volume estimate; in particular,
its drop across any two positive multiples of times tending to infinity vanishes.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Manifold Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

open Geometry.Curvature Integral.Measure

universe u

private local instance towerNormalizedVolumeInstance1 (P : OrientedThreeStage.{u}) : MeasurableSpace P.Carrier := borel P.Carrier
private local instance towerNormalizedVolumeInstance2 (P : OrientedThreeStage.{u}) : BorelSpace P.Carrier := ⟨rfl⟩
private local instance towerNormalizedVolumeInstance3 {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s) :
    SigmaCompactSpace G.terminalRegularOpen :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen ThreeModel G.terminalRegularOpen.isOpen)

/-- Each controlled surgery compares its output volume with the volume of a
compact subset of its terminal regular metric. The prepared-cap volume debit
implies this inequality on dropping its nonnegative debit term. -/
def ObservedHistory.HasCompactCapVolumeBound (H : ObservedHistory.{u}) : Prop :=
  ∀ i : Fin H.eventCount, ∃ F : Set (H.event i).incoming.terminalRegularOpen,
    IsCompact F ∧ riemannianVolumeMeasure ThreeModel (H.stage i.succ).Carrier
      (H.event i).outputMetric univ ≤ riemannianVolumeMeasure ThreeModel
        (H.event i).incoming.terminalRegularOpen (H.event i).terminal.metric F

private theorem same_stage_normalizedVolume
    {P Q : OrientedThreeStage.{u}} {g : P.Metric} {h : Q.Metric}
    (hs : P = Q) (hg : HEq g h) (age : ℝ) :
    normalizedVolume g age = normalizedVolume h age := by
  subst Q
  rw [eq_of_heq hg]

namespace ObservationTower

variable {P : OrientedThreeStage.{u}} {g : P.Metric} (T : ObservationTower P g)

/-- The age-normalized volume of the actual slice observed at time `t`. At a
surgery instant the observed slice has the output metric. -/
def normalizedVolumeAt (c t : ℝ) (ht : 0 ≤ t) : ℝ :=
  let H := T.observe t ht
  normalizedVolume (H.stageMetric (Fin.last H.eventCount) t) (t + c)

/-- Taking a later observation gives the same normalized volume at an earlier
time, including a post-surgery slice at that time. -/
theorem normalizedVolumeAt_eq_slice (c : ℝ) {t b : ℝ} (ht : 0 ≤ t) (htb : t ≤ b) :
    let H := T.observe b (ht.trans htb)
    T.normalizedVolumeAt c t ht =
      normalizedVolume (H.stageMetric (H.activeStage ⟨t, ht, htb⟩) t) (t + c) := by
  let x : Icc (0 : ℝ) t := ⟨t, ht, le_rfl⟩
  have hs := T.observe_slice_stage t b ht (ht.trans htb) htb x
  have hm := T.observe_slice_metric t b ht (ht.trans htb) htb x
  have hlast : (T.observe t ht).activeStage x = Fin.last (T.observe t ht).eventCount :=
    (T.observe t ht).activeStage_at_horizon
  change (T.observe t ht).stage ((T.observe t ht).activeStage x) = _ at hs
  rw [hlast] at hs hm
  exact same_stage_normalizedVolume hs hm _

/-- A single initial scalar bound and the controlled events through the later
time suffice to compare the two normalized volumes. -/
theorem normalizedVolumeAt_le {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 < c)
    (h0 : InitialScalarBarrier g c) {params : CutoffParameters}
    (cutoff : ∀ i, GeometricCutoffRecord (T.observe b (ha.trans hab)) i params)
    (hcap : (T.observe b (ha.trans hab)).HasCompactCapVolumeBound) :
    T.normalizedVolumeAt c b (ha.trans hab) ≤ T.normalizedVolumeAt c a ha := by
  let H := T.observe b (ha.trans hab)
  let r : Icc (0 : ℝ) H.horizon := ⟨a, ha, hab⟩
  have hinit := (T.observeInitial b (ha.trans hab)).stageZero_scalarLowerBound h0
  have hinit' : ∀ y, -3 / (2 * c) ≤ metricScalarAt (H.initialMetric 0) y := by
    simpa only [ObservedHistory.time_zero, zero_add, H] using hinit
  have h := H.integrable_and_integral_le_normalizedVolume_drop_of_stage_eq hc cutoff hinit' hcap r
    (fun _ => ∅) (fun _ => MeasurableSet.empty) (d := fun _ => 0)
    (fun _ _ _ _ => by simp only [normalizedScalarDefectIntegral, setIntegral_empty, mul_zero])
  rw [T.normalizedVolumeAt_eq_slice c ha hab]
  simpa only [intervalIntegral.integral_zero, sub_nonneg, H, r, normalizedVolumeAt,
    observe_horizon] using h.2

/-- The same volume function on a real time argument. For negative arguments
it takes its value at time zero. -/
def normalizedVolumeCurve (c t : ℝ) : ℝ :=
  T.normalizedVolumeAt c (max t 0) (le_max_right _ _)

@[simp] theorem normalizedVolumeCurve_of_nonneg (c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    T.normalizedVolumeCurve c t = T.normalizedVolumeAt c t ht := by
  unfold normalizedVolumeCurve
  simp only [max_eq_left ht]

theorem normalizedVolumeCurve_nonneg {c : ℝ} (hc : 0 ≤ c) (t : ℝ) :
    0 ≤ T.normalizedVolumeCurve c t :=
  mul_nonneg (Real.rpow_nonneg ((le_max_right t 0).trans (le_add_of_nonneg_right hc)) _)
    ENNReal.toReal_nonneg

variable {c : ℝ} (hc : 0 < c) (h0 : InitialScalarBarrier g c)
  {params : ℝ → CutoffParameters}
  (cutoff : ∀ b (hb : 0 < b), ∀ i, GeometricCutoffRecord (T.observe b hb.le) i (params b))
  (hcap : ∀ b (hb : 0 < b), (T.observe b hb.le).HasCompactCapVolumeBound)

include hc h0 cutoff hcap

/-- The normalized volumes decrease through every smooth slab and surgery. -/
theorem normalizedVolumeCurve_antitone : Antitone (T.normalizedVolumeCurve c) := by
  intro a b hab
  by_cases hb : 0 < b
  · have hle : max a 0 ≤ b := max_le hab hb.le
    rw [T.normalizedVolumeCurve_of_nonneg c hb.le]
    exact T.normalizedVolumeAt_le (le_max_right a 0) hle hc h0 (cutoff b hb) (hcap b hb)
  · have hb' : b ≤ 0 := le_of_not_gt hb
    simp only [normalizedVolumeCurve, max_eq_right hb', max_eq_right (hab.trans hb'), le_refl]

/-- The normalized volume converges to its nonnegative infimum at infinite
time. This identifies one limit for every sequence of physical times. -/
theorem tendsto_normalizedVolumeCurve :
    Tendsto (T.normalizedVolumeCurve c) atTop (𝓝 (⨅ t : ℝ, T.normalizedVolumeCurve c t)) :=
  tendsto_atTop_ciInf (T.normalizedVolumeCurve_antitone hc h0 cutoff hcap)
    ⟨0, fun _ ⟨t, ht⟩ => ht ▸ T.normalizedVolumeCurve_nonneg hc.le t⟩

/-- On time intervals whose endpoints both escape to infinity, the difference
of the two normalized volumes tends to zero. -/
theorem tendsto_normalizedVolumeCurve_sub {ι : Type*} {l : Filter ι} {a b : ι → ℝ}
    (ha : Tendsto a l atTop) (hb : Tendsto b l atTop) :
    Tendsto (fun i => T.normalizedVolumeCurve c (a i) - T.normalizedVolumeCurve c (b i))
      l (𝓝 0) := by
  have h := T.tendsto_normalizedVolumeCurve hc h0 cutoff hcap
  simpa only [Function.comp_apply, sub_self] using (h.comp ha).sub (h.comp hb)

/-- Replacing the age `t + c` by `t + d` preserves the asymptotic volume.
Setting `d = 0` gives the limit of the unshifted parabolic normalization
`t ^ (-3 / 2) * Vol(t)` used on the rescaled slices. -/
theorem tendsto_normalizedVolumeCurve_change_shift (d : ℝ) :
    Tendsto (T.normalizedVolumeCurve d) atTop (𝓝 (⨅ t : ℝ, T.normalizedVolumeCurve c t)) := by
  let p : ℝ := -3 / 2
  have hdiv : Tendsto (fun t : ℝ => (d - c) / (t + c)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ c tendsto_id)
  have hratio : Tendsto (fun t : ℝ => (t + d) / (t + c)) atTop (𝓝 1) := by
    apply (show Tendsto (fun t : ℝ => 1 + (d - c) / (t + c)) atTop (𝓝 1) by
      simpa only [add_zero] using hdiv.const_add 1).congr'
    filter_upwards [eventually_gt_atTop (-c)] with t ht
    field_simp [(by linarith : t + c ≠ 0)]
    ring
  have hp : Tendsto (fun t : ℝ => ((t + d) / (t + c)) ^ p) atTop (𝓝 1) := by
    simpa only [Real.one_rpow] using hratio.rpow_const (p := p) (Or.inl one_ne_zero)
  apply (show Tendsto (fun t : ℝ => ((t + d) / (t + c)) ^ p * T.normalizedVolumeCurve c t)
      atTop (𝓝 (⨅ t : ℝ, T.normalizedVolumeCurve c t)) by
    simpa only [one_mul] using hp.mul (T.tendsto_normalizedVolumeCurve hc h0 cutoff hcap)).congr'
  filter_upwards [eventually_gt_atTop (max 0 (-d))] with t ht
  have ht0 := (le_max_left 0 (-d)).trans_lt ht
  have htd : 0 < t + d := by linarith [(le_max_right 0 (-d)).trans_lt ht]
  have htc := add_pos ht0 hc
  rw [T.normalizedVolumeCurve_of_nonneg c ht0.le, T.normalizedVolumeCurve_of_nonneg d ht0.le,
    Real.div_rpow htd.le htc.le]
  simp only [normalizedVolumeAt, normalizedVolume, ThreeSpace, finrank_euclideanSpace_fin,
    Nat.cast_ofNat]
  change (t + d) ^ p / (t + c) ^ p * ((t + c) ^ p * _) = (t + d) ^ p * _
  rw [← mul_assoc, div_mul_cancel₀ _ (Real.rpow_pos_of_pos htc p).ne']

end ObservationTower

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

end

/-! # Total volume seen in a pointed late-time limit

Pullback convergence gives convergence of volumes on compact sets. Exhausting
the limit by compact sets bounds its full Riemannian volume by the liminf of
the volumes of the source sequence. For the metrics at rescaled time one this
upper bound is the asymptotic normalized volume of the actual surgery flow.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Manifold Topology ENNReal

namespace DifferentialGeometry

open Integral.Measure CheegerGromovCompactness

universe u v w

namespace CheegerGromovCompactness

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type w} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

private local instance limitVolumeBudgetInstance1 (P : PointedRiemannianManifold.{u, v, w} I) : MeasurableSpace P.M :=
  borel P.M
private local instance limitVolumeBudgetInstance2 (P : PointedRiemannianManifold.{u, v, w} I) : BorelSpace P.M := ⟨rfl⟩

/-- Total Riemannian volume; its value may be infinite on a noncompact manifold. -/
def PointedRiemannianManifold.totalVolume (P : PointedRiemannianManifold.{u, v, w} I) : ℝ≥0∞ :=
  riemannianVolumeMeasure I P.M P.metric univ

omit [I.Boundaryless] in
/-- Every pointed Riemannian manifold has positive total volume. -/
theorem PointedRiemannianManifold.totalVolume_pos (P : PointedRiemannianManifold.{u, v, w} I) :
    0 < P.totalVolume := by
  let μ := riemannianVolumeMeasure I P.M P.metric
  let := riemannianVolumeMeasure_isOpenPosMeasure P.metric
  exact isOpen_univ.measure_pos μ ⟨P.basepoint, mem_univ _⟩

variable {X : PointedRiemannianSeq.{u, v, w} I} {L : PointedRiemannianManifold.{u, v, w} I}
  {φ : ℕ → ℕ}

/-- A compact set in the limiting metric has the limit of the volumes of its
images under the comparison maps, with no regularity condition on its boundary. -/
theorem PointedRiemannianConvergenceMaps.tendsto_volume_image_compact
    (F : PointedRiemannianConvergenceMaps X L φ) (C : MetricConvergenceData F)
    (hC : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i)
    {K : Set L.M} (hK : IsCompact K) :
    Tendsto (fun i => riemannianVolumeMeasure I (X.obj (φ i)).M (X.obj (φ i)).metric
        (F.map i '' K)) atTop (𝓝 (riemannianVolumeMeasure I L.M L.metric K)) := by
  have h := F.tendsto_setLIntegral_image C hC hK (fun _ _ => (1 : ℝ≥0∞))
    (fun _ => measurable_const) (B := 1) (f := fun _ => 1) ENNReal.one_ne_top
    (Eventually.of_forall fun _ _ _ => le_rfl) (fun _ _ => tendsto_const_nhds)
  simpa only [setLIntegral_one] using h

/-- Regions of a sequence may escape every fixed neighborhood of the mark.
The limit volume is at most the liminf of the total volumes along the subsequence. -/
theorem PointedRiemannianConvergenceMaps.totalVolume_le_liminf
    (F : PointedRiemannianConvergenceMaps X L φ) (C : MetricConvergenceData F)
    (hC : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i) :
    L.totalVolume ≤ liminf (fun i => (X.obj (φ i)).totalVolume) atTop := by
  let μ := riemannianVolumeMeasure I L.M L.metric
  have hcomp (K : Set L.M) (hK : IsCompact K) :
      μ K ≤ liminf (fun i => (X.obj (φ i)).totalVolume) atTop := by
    change riemannianVolumeMeasure I L.M L.metric K ≤ _
    rw [← (F.tendsto_volume_image_compact C hC hK).liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun _ => measure_mono (subset_univ _))
  have h := tendsto_measure_iUnion_atTop (μ := μ) (compactCovering_subset L.M)
  rw [iUnion_compactCovering] at h
  exact le_of_tendsto' h (fun n => hcomp _ (isCompact_compactCovering L.M n))

private theorem ambient_maps_of_component
    (F : PointedRiemannianConvergenceMaps X.connectedComponent L φ) (C : MetricConvergenceData F)
    (hC : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i) :
    ∃ (G : PointedRiemannianConvergenceMaps X L φ) (D : MetricConvergenceData G),
      ∀ i, D.domain i = CanonicalMetricCompactness.canonicalSourceData G i := by
  let U := fun i => connectedComponentOpen (I := I) (X.obj i).basepoint
  have hp (i : ℕ) : (X.obj i).basepoint ∈ U i := mem_connectedComponent
  exact ⟨F.liftTargetOpen U hp, F.exists_canonical_metric_convergence_liftTargetOpen U hp C hC⟩

/-- Pointed convergence on just the component of the mark still bounds the
limit volume by the volumes of the whole ambient slices. -/
theorem PointedRiemannianConvergenceMaps.totalVolume_le_liminf_of_component
    (F : PointedRiemannianConvergenceMaps X.connectedComponent L φ) (C : MetricConvergenceData F)
    (hC : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i) :
    L.totalVolume ≤ liminf (fun i => (X.obj (φ i)).totalVolume) atTop := by
  obtain ⟨G, D, hD⟩ := ambient_maps_of_component F C hC
  exact G.totalVolume_le_liminf D hD

/-- If two marked points diverge in the same rescaled source metrics, compact
parts of their two complete connected limits eventually have disjoint images.
The sum of the two whole volumes is therefore bounded by the same liminf. -/
theorem PointedRiemannianConvergenceMaps.totalVolume_add_le_liminf_of_observer_distance
    {L' : PointedRiemannianManifold.{u, v, w} I} (y : ∀ i, (X.obj i).M)
    [NeZero (Module.finrank ℝ E)] [PreconnectedSpace L.M] [PreconnectedSpace L'.M]
    (F : PointedRiemannianConvergenceMaps X L φ) (C : MetricConvergenceData F)
    (hC : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i)
    (hL : MetricComplete L)
    (G : PointedRiemannianConvergenceMaps (X.repoint y) L' φ) (D : MetricConvergenceData G)
    (hD : ∀ i, D.domain i = CanonicalMetricCompactness.canonicalSourceData G i)
    (hL' : MetricComplete L')
    (hsep : Tendsto (fun i => riemannianEDistOf (X.obj (φ i)).metric
      (X.obj (φ i)).basepoint (y (φ i))) atTop (𝓝 ⊤)) :
    L.totalVolume + L'.totalVolume ≤ liminf (fun i => (X.obj (φ i)).totalVolume) atTop := by
  let μ := riemannianVolumeMeasure I L.M L.metric
  let ν := riemannianVolumeMeasure I L'.M L'.metric
  have hcomp (K : Set L.M) (hK : IsCompact K) (J : Set L'.M) (hJ : IsCompact J) :
      μ K + ν J ≤ liminf (fun i => (X.obj (φ i)).totalVolume) atTop := by
    obtain ⟨A, _, hA⟩ := F.exists_eventually_image_compact_subset_ball C
      (fun i => by rw [hC i]; rfl) hL hK
    obtain ⟨B, _, hB⟩ := G.exists_eventually_image_compact_subset_ball D
      (fun i => by rw [hD i]; rfl) hL' hJ
    have hfar := hsep.eventually (Ioi_mem_nhds
      (show ENNReal.ofReal A + ENNReal.ofReal B < ⊤ from
        ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩))
    have hlim := (F.tendsto_volume_image_compact C hC hK).add
      (G.tendsto_volume_image_compact D hD hJ)
    apply (le_of_eq hlim.liminf_eq.symm).trans
    refine liminf_le_liminf ?_
    filter_upwards [hA, hB, hfar] with i hi hj hdist
    let m := riemannianVolumeMeasure I (X.obj (φ i)).M (X.obj (φ i)).metric
    change m (F.map i '' K) + m (G.map i '' J) ≤ m univ
    have hdis : Disjoint (F.map i '' K) (G.map i '' J) := by
      apply Set.disjoint_left.mpr
      intro z hz hz'
      have h₁ := hi.2 hz
      have h₂ := hj.2 hz'
      change riemannianEDistOf (X.obj (φ i)).metric (X.obj (φ i)).basepoint z ≤
        ENNReal.ofReal A at h₁
      change riemannianEDistOf (X.obj (φ i)).metric (y (φ i)) z ≤ ENNReal.ofReal B at h₂
      rw [riemannianEDistOf_comm _ (y (φ i)) z] at h₂
      have hab := riemannianEDistOf_triangle (X.obj (φ i)).metric
        (X.obj (φ i)).basepoint z (y (φ i))
      exact (not_lt_of_ge (hab.trans (add_le_add h₁ h₂))) hdist
    have hmeas := (hJ.image_of_continuousOn
      ((G.partialDiffeomorph i).contMDiffOn_toFun.continuousOn.mono hj.1)).measurableSet
    exact (measure_union (μ := m) hdis hmeas).symm.le.trans (measure_mono (subset_univ _))
  have hμ := tendsto_measure_iUnion_atTop (μ := μ) (compactCovering_subset L.M)
  have hν := tendsto_measure_iUnion_atTop (μ := ν) (compactCovering_subset L'.M)
  rw [iUnion_compactCovering] at hμ hν
  exact le_of_tendsto' (hμ.add hν) (fun n => hcomp _ (isCompact_compactCovering L.M n)
    _ (isCompact_compactCovering L'.M n))

end CheegerGromovCompactness

namespace PDE.RicciFlow.Surgery.Topology.ObservationTower

variable {P : OrientedThreeStage.{u}} {g : P.Metric} (T : ObservationTower P g)

private local instance limitVolumeBudgetInstance3 (P : OrientedThreeStage.{u}) : MeasurableSpace P.Carrier := borel P.Carrier
private local instance limitVolumeBudgetInstance4 (P : OrientedThreeStage.{u}) : BorelSpace P.Carrier := ⟨rfl⟩

/-- The actual post-surgery slice present at time `t`, equipped with
`t⁻¹ g(t)` and a chosen marked point. The mark witnesses that this slice exists. -/
def normalizedPointedSlice {t : ℝ} (ht : 0 < t)
    (x : ((T.observe t ht.le).stage (Fin.last (T.observe t ht.le).eventCount)).Carrier) :
    PointedRiemannianManifold.{u, 0, 0} ThreeModel where
  M := ((T.observe t ht.le).stage (Fin.last (T.observe t ht.le).eventCount)).Carrier
  basepoint := x
  metric := scaleMetric t⁻¹ (inv_pos.mpr ht)
    ((T.observe t ht.le).stageMetric (Fin.last (T.observe t ht.le).eventCount) t)

/-- Volume in the rescaled slice is exactly the unshifted normalized volume. -/
theorem totalVolume_normalizedPointedSlice {t : ℝ} (ht : 0 < t)
    (x : ((T.observe t ht.le).stage (Fin.last (T.observe t ht.le).eventCount)).Carrier) :
    (T.normalizedPointedSlice ht x).totalVolume = ENNReal.ofReal (T.normalizedVolumeCurve 0 t) := by
  let H := T.observe t ht.le
  let P := H.stage (Fin.last H.eventCount)
  let b := H.stageMetric (Fin.last H.eventCount) t
  let := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace b
  have hpow : (Real.sqrt t⁻¹) ^ Module.finrank ℝ ThreeSpace =
      t ^ (-(Module.finrank ℝ ThreeSpace : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_div_two_eq_sqrt _ (inv_nonneg.mpr ht.le),
      ← Real.rpow_neg_eq_inv_rpow]
    congr 1
    ring
  rw [T.normalizedVolumeCurve_of_nonneg 0 ht.le]
  change riemannianVolumeMeasure ThreeModel P.Carrier (scaleMetric t⁻¹ (inv_pos.mpr ht) b) univ =
    ENNReal.ofReal (normalizedVolume b (t + 0))
  rw [volume_scale_apply, normalizedVolume, add_zero,
    ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), ENNReal.ofReal_toReal (measure_ne_top _ _),
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _) _, hpow]

/-- The sequence of normalized actual time slices at the chosen marks. -/
def normalizedPointedSliceSeq (t : ℕ → ℝ) (ht : ∀ i, 0 < t i)
    (x : ∀ i, ((T.observe (t i) (ht i).le).stage
      (Fin.last (T.observe (t i) (ht i).le).eventCount)).Carrier) :
    PointedRiemannianSeq.{u, 0, 0} ThreeModel where
  obj i := T.normalizedPointedSlice (ht i) (x i)

/-- The total volumes of the rescaled actual time slices have the limiting
normalized volume of the surgery flow, independently of the marked points. -/
theorem tendsto_totalVolume_normalizedPointedSliceSeq {c : ℝ} (hc : 0 < c)
    (h0 : InitialScalarBarrier g c)
    {params : ℝ → CutoffParameters}
    (cutoff : ∀ b (hb : 0 < b), ∀ i, GeometricCutoffRecord (T.observe b hb.le) i (params b))
    (hcap : ∀ b (hb : 0 < b), (T.observe b hb.le).HasCompactCapVolumeBound)
    {t : ℕ → ℝ} (ht : ∀ i, 0 < t i) (hlate : Tendsto t atTop atTop)
    (x : ∀ i, ((T.observe (t i) (ht i).le).stage
      (Fin.last (T.observe (t i) (ht i).le).eventCount)).Carrier) :
    Tendsto (fun i => ((T.normalizedPointedSliceSeq t ht x).obj i).totalVolume)
      atTop (𝓝 (ENNReal.ofReal (⨅ b : ℝ, T.normalizedVolumeCurve c b))) := by
  change Tendsto (fun i => (T.normalizedPointedSlice (ht i) (x i)).totalVolume) _ _
  simp_rw [T.totalVolume_normalizedPointedSlice]
  exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    ((T.tendsto_normalizedVolumeCurve_change_shift hc h0 cutoff hcap 0).comp hlate)

/-- If the marked components of rescaled late slices converge, the entire pointed
limit has finite Riemannian volume, bounded by the actual limiting normalized
volume of the surgery flow. -/
theorem pointedLimit_volume_le {c : ℝ} (hc : 0 < c) (h0 : InitialScalarBarrier g c)
    {params : ℝ → CutoffParameters}
    (cutoff : ∀ b (hb : 0 < b), ∀ i, GeometricCutoffRecord (T.observe b hb.le) i (params b))
    (hcap : ∀ b (hb : 0 < b), (T.observe b hb.le).HasCompactCapVolumeBound)
    {t : ℕ → ℝ} (ht : ∀ i, 0 < t i) (hlate : Tendsto t atTop atTop)
    (x : ∀ i, ((T.observe (t i) (ht i).le).stage
      (Fin.last (T.observe (t i) (ht i).le).eventCount)).Carrier)
    {L : PointedRiemannianManifold.{u, 0, 0} ThreeModel} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (F : PointedRiemannianConvergenceMaps
      (T.normalizedPointedSliceSeq t ht x).connectedComponent L φ)
    (C : MetricConvergenceData F)
    (hC : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i) :
    L.totalVolume ≤ ENNReal.ofReal (⨅ b : ℝ, T.normalizedVolumeCurve c b) ∧ L.totalVolume < ⊤ := by
  have hlim := (T.tendsto_totalVolume_normalizedPointedSliceSeq hc h0 cutoff hcap ht hlate x).comp
    hφ.tendsto_atTop
  have hbound := (F.totalVolume_le_liminf_of_component C hC).trans_eq hlim.liminf_eq
  exact ⟨hbound, hbound.trans_lt ENNReal.ofReal_lt_top⟩

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.sigmaCompact

/-- For two observers whose rescaled mutual distance tends to infinity, the
sum of the volumes of their complete connected pointed limits is bounded by
the same asymptotic normalized volume of the flow. -/
theorem twoPointedLimits_volume_add_le {c : ℝ} (hc : 0 < c) (h0 : InitialScalarBarrier g c)
    {params : ℝ → CutoffParameters}
    (cutoff : ∀ b (hb : 0 < b), ∀ i, GeometricCutoffRecord (T.observe b hb.le) i (params b))
    (hcap : ∀ b (hb : 0 < b), (T.observe b hb.le).HasCompactCapVolumeBound)
    {t : ℕ → ℝ} (ht : ∀ i, 0 < t i) (hlate : Tendsto t atTop atTop)
    (x : ∀ i, ((T.observe (t i) (ht i).le).stage
      (Fin.last (T.observe (t i) (ht i).le).eventCount)).Carrier)
    (y : ∀ i, ((T.normalizedPointedSliceSeq t ht x).obj i).M)
    {L L' : PointedRiemannianManifold.{u, 0, 0} ThreeModel}
    [PreconnectedSpace L.M] [PreconnectedSpace L'.M] {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (F : PointedRiemannianConvergenceMaps
      (T.normalizedPointedSliceSeq t ht x).connectedComponent L φ)
    (C : MetricConvergenceData F)
    (hC : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i)
    (hL : MetricComplete L)
    (G : PointedRiemannianConvergenceMaps
      ((T.normalizedPointedSliceSeq t ht x).repoint y).connectedComponent L' φ)
    (D : MetricConvergenceData G)
    (hD : ∀ i, D.domain i = CanonicalMetricCompactness.canonicalSourceData G i)
    (hL' : MetricComplete L')
    (hsep : Tendsto (fun i =>
      riemannianEDistOf ((T.normalizedPointedSliceSeq t ht x).obj (φ i)).metric
        (x (φ i)) (y (φ i))) atTop (𝓝 ⊤)) :
    L.totalVolume + L'.totalVolume ≤ ENNReal.ofReal (⨅ b : ℝ, T.normalizedVolumeCurve c b) := by
  let := (⟨by simp [ThreeSpace]⟩ : NeZero (Module.finrank ℝ ThreeSpace))
  have hlim := (T.tendsto_totalVolume_normalizedPointedSliceSeq hc h0 cutoff hcap ht hlate x).comp
    hφ.tendsto_atTop
  obtain ⟨F', C', hC'⟩ := ambient_maps_of_component F C hC
  obtain ⟨G', D', hD'⟩ := ambient_maps_of_component G D hD
  exact (F'.totalVolume_add_le_liminf_of_observer_distance y C' hC' hL G' D' hD' hL' hsep).trans_eq
    hlim.liminf_eq

end PDE.RicciFlow.Surgery.Topology.ObservationTower

end DifferentialGeometry

end

/- DifferentialGeometry, Apache License 2.0. Adapted module NormalizedHausdorffMeasure. -/
/-!
# Euclidean normalization of Hausdorff measure

Adapted from `DifferentialGeometry/Analysis/Integration/Measure/NormalizedHausdorffMeasure.lean`
at revision `bafefb7ce5ce7e40417641d67e6e95727b7bba1f`.
-/

set_option autoImplicit false

open Set Metric
open scoped NNReal ENNReal

namespace MeasureTheory

noncomputable def euclideanHausdorffFactor (n : ℕ) : ℝ≥0 :=
  Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin n)))
    μH[Module.finrank ℝ (EuclideanSpace ℝ (Fin n))]

theorem euclideanHausdorffFactor_pos (n : ℕ) : 0 < euclideanHausdorffFactor n :=
  Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _

noncomputable def normalizedHausdorffMeasure (n : ℕ) {X : Type*}
    [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] : Measure X :=
  euclideanHausdorffFactor n • μH[n]

@[simp] theorem normalizedHausdorffMeasure_euclidean (n : ℕ) :
    (normalizedHausdorffMeasure n : Measure (EuclideanSpace ℝ (Fin n))) = volume := by
  have h := Measure.isAddLeftInvariant_eq_smul
    (volume : Measure (EuclideanSpace ℝ (Fin n)))
    (μH[Module.finrank ℝ (EuclideanSpace ℝ (Fin n))])
  simpa only [normalizedHausdorffMeasure, euclideanHausdorffFactor,
    finrank_euclideanSpace, Fintype.card_fin] using h.symm

theorem normalizedHausdorffMeasure_image_le
    {X Y : Type*} [EMetricSpace X] [EMetricSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {K : ℝ≥0} {f : X → Y} {s : Set X} (hf : LipschitzOnWith K f s) (n : ℕ) :
    normalizedHausdorffMeasure n (f '' s) ≤ (K : ℝ≥0∞) ^ n * normalizedHausdorffMeasure n s := by
  have h := hf.hausdorffMeasure_image_le (show (0 : ℝ) ≤ n by positivity)
  simp only [ENNReal.rpow_natCast] at h
  simp only [normalizedHausdorffMeasure, Measure.smul_apply]
  exact (mul_le_mul_right h _).trans_eq (mul_left_comm _ _ _)

end MeasureTheory

/- DifferentialGeometry, Apache License 2.0. Adapted module RiemannianHausdorffVolume. -/
/-!
# Riemannian volume as normalized Hausdorff measure

Adapted from `DifferentialGeometry/Geometry/Metric/Approximation/RiemannianHausdorffVolume.lean`
at revision `bafefb7ce5ce7e40417641d67e6e95727b7bba1f`.
-/

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set MeasureTheory Matrix Filter
open scoped Manifold ContDiff Topology ENNReal NNReal MatrixOrder

namespace DifferentialGeometry.Geometry.Metric

open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates

/-! ### Countable disjointed covers -/

/-- A comparison of two measures on the measurable subsets of each member of a countable cover
holds on every measurable set. -/
theorem measure_le_mul_of_iUnion_eq_univ {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    (C : ℝ≥0∞) (V : ℕ → Set X) (hV : ∀ k, MeasurableSet (V k)) (hcov : ⋃ k, V k = univ)
    (hloc : ∀ k, ∀ A, MeasurableSet A → A ⊆ V k → μ A ≤ C * ν A)
    {s : Set X} (hs : MeasurableSet s) : μ s ≤ C * ν s := by
  have hD (k : ℕ) : MeasurableSet (s ∩ disjointed V k) :=
    hs.inter (MeasurableSet.disjointed hV k)
  have hdisj : Pairwise (Function.onFun Disjoint fun k => s ∩ disjointed V k) :=
    fun i j hij => ((disjoint_disjointed V) hij).mono inter_subset_right inter_subset_right
  have hs_eq : ⋃ k, s ∩ disjointed V k = s := by
    rw [← inter_iUnion, iUnion_disjointed, hcov, inter_univ]
  rw [← hs_eq, measure_iUnion hdisj hD, measure_iUnion hdisj hD, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun k =>
    hloc k _ (hD k) (inter_subset_right.trans (disjointed_subset V k))

/-- A bound by `ofReal (r ^ n * r) * b` for every `r > 1` gives the bound by `b`. -/
theorem le_of_forall_one_lt_le_ofReal_pow_mul {a b : ℝ≥0∞} (n : ℕ)
    (h : ∀ r : ℝ, 1 < r → a ≤ ENNReal.ofReal (r ^ n * r) * b) : a ≤ b := by
  have hcont : Tendsto (fun r : ℝ => ENNReal.ofReal (r ^ n * r)) (𝓝[>] 1) (𝓝 1) := by
    have h1 : Tendsto (fun r : ℝ => ENNReal.ofReal (r ^ n * r)) (𝓝 1)
        (𝓝 (ENNReal.ofReal (1 ^ n * 1))) :=
      (ENNReal.continuous_ofReal.comp ((continuous_pow n).mul continuous_id)).tendsto 1
    rw [one_pow, one_mul, ENNReal.ofReal_one] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hlim := ENNReal.Tendsto.mul_const hcont (Or.inl one_ne_zero) (b := b)
  rw [one_mul] at hlim
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun r hr => h r hr)

/-! ### Euclidean coordinates for the Gram matrix at a point -/

section Gram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance riemannianHausdorffVolumeInstance1 : MeasurableSpace E := borel E
private local instance riemannianHausdorffVolumeInstance2 : BorelSpace E := ⟨rfl⟩

omit [FiniteDimensional ℝ E] in
theorem sum_toEuclidean_smul_chartModelBasis [FiniteDimensional ℝ E] (v : E) :
    ∑ i, (WithLp.ofLp (toEuclidean (E := E) v)) i • chartModelBasis E i = v := by
  simp only [chartModelBasis_apply, ← map_smul, ← map_sum]
  conv_rhs => rw [← (toEuclidean (E := E)).symm_apply_apply v]
  congr 1
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

theorem exists_transpose_mul_self_eq_chartGramMatrix (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ R : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ,
      Rᵀ * R = chartGramMatrix g p p := by
  have hG : (chartGramMatrix g p p).PosDef :=
    chartGramMatrix_posDef (I := I) g p (mem_baseSet_trivializationAt E (TangentSpace I) p)
  refine ⟨CFC.sqrt (chartGramMatrix g p p), ?_⟩
  have h1 := CFC.sqrt_mul_sqrt_self (chartGramMatrix g p p) hG.posSemidef.nonneg
  have h2 : (CFC.sqrt (chartGramMatrix g p p))ᴴ = CFC.sqrt (chartGramMatrix g p p) :=
    (CFC.sqrt_nonneg _).posSemidef.isHermitian
  rw [conjTranspose_eq_transpose_of_trivial] at h2
  rw [h2, h1]

theorem inner_symmL_self_eq_dotProduct_chartGramMatrix (g : SmoothRiemannianMetric I M) (p : M)
    (v : E) :
    let S := (trivializationAt E (TangentSpace I) p).symmL ℝ p
    g.inner p (S v) (S v) =
      WithLp.ofLp (toEuclidean (E := E) v) ⬝ᵥ
        chartGramMatrix g p p *ᵥ WithLp.ofLp (toEuclidean (E := E) v) := by
  intro S
  have h := chartGramMatrix_dotProduct_mulVec (I := I) g p p
    (WithLp.ofLp (toEuclidean (E := E) v))
  simp only [star_trivial] at h
  rw [h]
  have hv : S v = ∑ i, (WithLp.ofLp (toEuclidean (E := E) v)) i •
      chartBasisVecFiber (I := I) p i p := by
    conv_lhs => rw [← sum_toEuclidean_smul_chartModelBasis v]
    simp only [map_sum, map_smul]
    rfl
  rw [hv]

/-- Euclidean coordinates at `p`: a linear map `L` from the model space to `EuclideanSpace`
whose norm is the `g_p`-norm of the chart vector, and which multiplies `modelHaar` by the chart
density at `p`. -/
theorem exists_linearMap_chartGram_isometry (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ L : E →ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
      (∀ v : E, ‖L v‖ = Real.sqrt (g.inner p
        ((trivializationAt E (TangentSpace I) p).symmL ℝ p v)
        ((trivializationAt E (TangentSpace I) p).symmL ℝ p v))) ∧
      ∀ X : Set E, volume (L '' X) =
        ENNReal.ofReal (chartDensity g p p) * modelHaar (E := E) X := by
  obtain ⟨R, hR⟩ := exists_transpose_mul_self_eq_chartGramMatrix (I := I) g p
  let T : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := Matrix.toEuclideanLin R
  refine ⟨T.comp (toEuclidean (E := E) : E →L[ℝ] _).toLinearMap, ?_, ?_⟩
  · intro v
    rw [inner_symmL_self_eq_dotProduct_chartGramMatrix (I := I) g p v, ← hR,
      norm_eq_sqrt_real_inner]
    congr 1
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    have key (x : Fin (Module.finrank ℝ E) → ℝ) :
        (R *ᵥ x) ⬝ᵥ (R *ᵥ x) = x ⬝ᵥ (Rᵀ * R) *ᵥ x := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x, Matrix.vecMul_transpose]
    simp only [LinearMap.comp_apply, T, Matrix.toLpLin_apply, star_trivial]
    exact key _
  · intro X
    have hdet : LinearMap.det T = R.det := by
      simp only [T]
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
    have hdens : chartDensity g p p = |R.det| := by
      rw [chartDensity, ← hR, Matrix.det_mul, Matrix.det_transpose, ← sq,
        Real.sqrt_sq_eq_abs]
    have hX : volume ((toEuclidean (E := E)) '' X) = modelHaar (E := E) X := by
      rw [← map_toEuclidean_modelHaar_eq_volume (E := E)]
      exact ((toEuclidean (E := E)).toHomeomorph.toMeasurableEquiv.map_apply
        (μ := modelHaar (E := E)) _).trans
        (congrArg _ ((toEuclidean (E := E)).injective.preimage_image X))
    rw [LinearMap.coe_comp, Set.image_comp, Measure.addHaar_image_linearMap, hdet, hdens]
    exact congrArg _ hX

end Gram

/-! ### Chart density bounds for the chart-local measure -/

section ChartLevel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance riemannianHausdorffVolumeInstance3 : MeasurableSpace E := borel E
private local instance riemannianHausdorffVolumeInstance4 : BorelSpace E := ⟨rfl⟩
private local instance riemannianHausdorffVolumeInstance5 : MeasurableSpace M := borel M
private local instance riemannianHausdorffVolumeInstance6 : BorelSpace M := ⟨rfl⟩

theorem chartLocalMeasure_apply_eq_setLIntegral (g : SmoothRiemannianMetric I M) (p : M)
    {A : Set M} (hA : MeasurableSet A) :
    chartLocalMeasure (I := I) g p A =
      ∫⁻ y in (extChartAt I p).symm ⁻¹' A,
        ENNReal.ofReal (chartDensity g p ((extChartAt I p).symm y))
        ∂((modelHaar (E := E)).restrict (extChartAt I p).target) := by
  have haem : AEMeasurable (extChartAt I p).symm
      (((modelHaar (E := E)).restrict (extChartAt I p).target).withDensity
        (fun y : E => ENNReal.ofReal (chartDensity g p ((extChartAt I p).symm y)))) :=
    (aemeasurable_extChartAt_symm_restrict_target (I := I) p).mono_ac
      (withDensity_absolutelyContinuous _ _)
  rw [chartLocalMeasure_def, Measure.map_apply_of_aemeasurable haem hA, withDensity_apply']

theorem chartLocalMeasure_le_ofReal_mul_modelHaar (g : SmoothRiemannianMetric I M) (p : M)
    {A : Set M} (hA : MeasurableSet A) (hAs : A ⊆ (extChartAt I p).source) {b : ℝ}
    (hb : ∀ x ∈ A, chartDensity g p x ≤ b) :
    chartLocalMeasure (I := I) g p A ≤
      ENNReal.ofReal b * modelHaar (E := E) ((extChartAt I p) '' A) := by
  have ht := measurableSet_extChartAt_target (I := I) p
  rw [chartLocalMeasure_apply_eq_setLIntegral g p hA]
  calc
    _ ≤ ∫⁻ _ in (extChartAt I p).symm ⁻¹' A, ENNReal.ofReal b
          ∂((modelHaar (E := E)).restrict (extChartAt I p).target) := by
      apply setLIntegral_mono_ae measurable_const.aemeasurable
      filter_upwards [ae_restrict_mem ht] with y _ hyA
      exact ENNReal.ofReal_le_ofReal (hb _ hyA)
    _ = ENNReal.ofReal b * modelHaar (E := E) ((extChartAt I p) '' A) := by
      rw [setLIntegral_const, Measure.restrict_apply' ht,
        (extChartAt I p).image_eq_target_inter_inv_preimage hAs, inter_comm]

theorem ofReal_mul_modelHaar_le_chartLocalMeasure (g : SmoothRiemannianMetric I M) (p : M)
    {A : Set M} (hA : MeasurableSet A) (hAs : A ⊆ (extChartAt I p).source) {a c : ℝ}
    (hc : 0 ≤ c) (ha : ∀ x ∈ A, a ≤ c * chartDensity g p x) :
    ENNReal.ofReal a * modelHaar (E := E) ((extChartAt I p) '' A) ≤
      ENNReal.ofReal c * chartLocalMeasure (I := I) g p A := by
  have ht := measurableSet_extChartAt_target (I := I) p
  rw [chartLocalMeasure_apply_eq_setLIntegral g p hA,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc
    ENNReal.ofReal a * modelHaar (E := E) ((extChartAt I p) '' A) =
        ∫⁻ _ in (extChartAt I p).symm ⁻¹' A, ENNReal.ofReal a
          ∂((modelHaar (E := E)).restrict (extChartAt I p).target) := by
      rw [setLIntegral_const, Measure.restrict_apply' ht,
        (extChartAt I p).image_eq_target_inter_inv_preimage hAs, inter_comm]
    _ ≤ _ := by
      apply setLIntegral_mono_ae
      · exact ((aemeasurable_chartDensity_symm_pullback (I := I) g p).mono_measure
          Measure.restrict_le_self).const_mul _
      filter_upwards [ae_restrict_mem ht] with y _ hyA
      rw [← ENNReal.ofReal_mul hc]
      exact ENNReal.ofReal_le_ofReal (ha _ hyA)

end ChartLevel

/-! ### The local and global comparison -/

section Local

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private local instance riemannianHausdorffVolumeInstance7 : MeasurableSpace M := borel M
private local instance riemannianHausdorffVolumeInstance8 : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Geometry.Riemannian

omit [FiniteDimensional ℝ E] [SigmaCompactSpace M] in
theorem edist_eq_riemannianEDistOf_of_isMetricNorm (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (x y : M) :
    edist x y = riemannianEDistOf (I := I) g x y := by
  rw [riemannianEDistOf_eq_riemannianEDist g hEnorm, IsRiemannianManifold.out (I := I)]

/-- Local two-sided comparison: around every point, on every measurable subset of a
neighborhood, the normalized Hausdorff measure and the Riemannian volume agree up to the factor
`K ^ n * c`. -/
theorem exists_isOpen_normalizedHausdorffMeasure_riemannianVolumeMeasure_comparison
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) {K c : ℝ} (hK : 1 < K) (hc : 1 < c) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∀ A : Set M, MeasurableSet A → A ⊆ U →
      normalizedHausdorffMeasure (Module.finrank ℝ E) A ≤
          ENNReal.ofReal (K ^ Module.finrank ℝ E * c) * riemannianVolumeMeasure I M g A ∧
      riemannianVolumeMeasure I M g A ≤
          ENNReal.ofReal (K ^ Module.finrank ℝ E * c) *
            normalizedHausdorffMeasure (Module.finrank ℝ E) A := by
  classical
  obtain ⟨U₁, hpU₁, hU₁src, hcmp⟩ := exists_open_riemannianEDistOf_comparison g p hK
  obtain ⟨L, hLnorm, hLvol⟩ := exists_linearMap_chartGram_isometry (I := I) g p
  let φ := extChartAt I p
  let F : M → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := fun x => L (φ x)
  have hFedist (x y : M) : edist (F x) (F y) =
      ENNReal.ofReal (Real.sqrt (g.inner p
        ((trivializationAt E (TangentSpace I) p).symmL ℝ p (φ y - φ x))
        ((trivializationAt E (TangentSpace I) p).symmL ℝ p (φ y - φ x)))) := by
    rw [edist_comm, edist_dist, dist_eq_norm, ← map_sub, hLnorm]
  have hd (x y : M) := edist_eq_riemannianEDistOf_of_isMetricNorm g hEnorm x y
  have hFlip : LipschitzOnWith K.toNNReal F U₁ := by
    intro x hx y hy
    rw [hFedist, hd]
    exact (hcmp x hx y hy).1
  have hinj : InjOn F U₁ := by
    intro x hx y hy hxy
    have h2 := (hcmp x hx y hy).2
    rw [← hFedist, hxy, edist_self, mul_zero, ← hd] at h2
    exact edist_le_zero.mp h2
  have : Nonempty M := ⟨p⟩
  let G := Function.invFunOn F U₁
  have hGmem {y} (hy : y ∈ F '' U₁) : G y ∈ U₁ := Function.invFunOn_mem hy
  have hGeq {y} (hy : y ∈ F '' U₁) : F (G y) = y := Function.invFunOn_eq hy
  have hGlip : LipschitzOnWith K.toNNReal G (F '' U₁) := by
    intro y₁ hy₁ y₂ hy₂
    have h2 := (hcmp (G y₁) (hGmem hy₁) (G y₂) (hGmem hy₂)).2
    rw [← hFedist, hGeq hy₁, hGeq hy₂, ← hd] at h2
    exact h2
  let ρ := chartDensity g p
  have hpbase : p ∈ (trivializationAt E (TangentSpace I) p).baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I) p
  have hρp : 0 < ρ p := chartDensity_pos (I := I) g p hpbase
  have hρcont : ContinuousAt ρ p := (chartDensity_continuousOn (I := I) g p).continuousAt
    ((trivializationAt E (TangentSpace I) p).open_baseSet.mem_nhds hpbase)
  have hD₁ : ∀ᶠ x in 𝓝 p, ρ x < c * ρ p :=
    hρcont.eventually_lt continuousAt_const (by nlinarith)
  have hD₂ : ∀ᶠ x in 𝓝 p, ρ p < c * ρ x :=
    continuousAt_const.eventually_lt (hρcont.const_mul c) (by nlinarith)
  have hN : (U₁ : Set M) ∩ (chartAt H p).source ∩ {x | ρ x < c * ρ p} ∩
      {x | ρ p < c * ρ x} ∈ 𝓝 p :=
    Filter.inter_mem (Filter.inter_mem (Filter.inter_mem (U₁.isOpen.mem_nhds hpU₁)
      ((chartAt H p).open_source.mem_nhds (mem_chart_source H p))) hD₁) hD₂
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨Kc, hKc, hKcsub, hKcc⟩ := local_compact_nhds hN
  refine ⟨interior Kc, isOpen_interior, mem_interior_iff_mem_nhds.mpr hKc, ?_⟩
  intro A hA hAU
  have hAK : A ⊆ Kc := hAU.trans interior_subset
  have hAN (x) (hx : x ∈ A) := hKcsub (hAK hx)
  have hAU₁ : A ⊆ U₁ := fun x hx => (hAN x hx).1.1.1
  have hAsrc : A ⊆ (extChartAt I p).source := by
    rw [extChartAt_source]
    exact fun x hx => (hAN x hx).1.1.2
  have hKsrc : Kc ⊆ (chartAt H p).source := fun x hx => (hKcsub hx).1.1.2
  have hvol : riemannianVolumeMeasure I M g A = chartLocalMeasure (I := I) g p A := by
    have h := congrArg (fun μ : Measure M => μ A)
      (riemannianVolumeMeasure_restrict_eq_chartLocalMeasure_restrict g p hKcc hKsrc)
    simpa only [Measure.restrict_apply hA, inter_eq_left.mpr hAK] using h
  have hFA : F '' A = L '' (φ '' A) := (image_image _ _ _).symm
  have hvolE : volume (F '' A) = ENNReal.ofReal (ρ p) * modelHaar (E := E) (φ '' A) := by
    rw [hFA, hLvol]
  have hHF : normalizedHausdorffMeasure (Module.finrank ℝ E) (F '' A) = volume (F '' A) := by
    rw [normalizedHausdorffMeasure_euclidean]
  have hup : volume (F '' A) ≤ ENNReal.ofReal K ^ Module.finrank ℝ E *
      normalizedHausdorffMeasure (Module.finrank ℝ E) A := by
    rw [← hHF]
    exact normalizedHausdorffMeasure_image_le (hFlip.mono hAU₁) _
  have hlo : normalizedHausdorffMeasure (Module.finrank ℝ E) A ≤
      ENNReal.ofReal K ^ Module.finrank ℝ E * volume (F '' A) := by
    rw [← hHF]
    have h := normalizedHausdorffMeasure_image_le (hGlip.mono (image_mono hAU₁))
      (Module.finrank ℝ E)
    rwa [((hinj.leftInvOn_invFunOn).mono hAU₁).image_image] at h
  have hcu : chartLocalMeasure (I := I) g p A ≤
      ENNReal.ofReal (c * ρ p) * modelHaar (E := E) (φ '' A) :=
    chartLocalMeasure_le_ofReal_mul_modelHaar g p hA hAsrc
      (fun x hx => (hAN x hx).1.2.le)
  have hcl : ENNReal.ofReal (ρ p) * modelHaar (E := E) (φ '' A) ≤
      ENNReal.ofReal c * chartLocalMeasure (I := I) g p A :=
    ofReal_mul_modelHaar_le_chartLocalMeasure g p hA hAsrc (by linarith)
      (fun x hx => (hAN x hx).2.le)
  have hconst : ENNReal.ofReal (K ^ Module.finrank ℝ E * c) =
      ENNReal.ofReal K ^ Module.finrank ℝ E * ENNReal.ofReal c := by
    rw [ENNReal.ofReal_mul (pow_nonneg (by linarith) _), ENNReal.ofReal_pow (by linarith)]
  rw [hvol, hconst]
  constructor
  · calc
      _ ≤ ENNReal.ofReal K ^ Module.finrank ℝ E * volume (F '' A) := hlo
      _ ≤ ENNReal.ofReal K ^ Module.finrank ℝ E *
          (ENNReal.ofReal c * chartLocalMeasure (I := I) g p A) := by
        rw [hvolE]
        gcongr
      _ = _ := by ring
  · calc
      _ ≤ ENNReal.ofReal (c * ρ p) * modelHaar (E := E) (φ '' A) := hcu
      _ = ENNReal.ofReal c * volume (F '' A) := by
        rw [hvolE, ENNReal.ofReal_mul (by linarith), mul_assoc]
      _ ≤ ENNReal.ofReal c * (ENNReal.ofReal K ^ Module.finrank ℝ E *
          normalizedHausdorffMeasure (Module.finrank ℝ E) A) := by gcongr
      _ = _ := by ring

private theorem normalizedHausdorffMeasure_riemannianVolumeMeasure_comparison_borel
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {K c : ℝ} (hK : 1 < K) (hc : 1 < c) {s : Set M} (hs : MeasurableSet s) :
    normalizedHausdorffMeasure (Module.finrank ℝ E) s ≤
        ENNReal.ofReal (K ^ Module.finrank ℝ E * c) * riemannianVolumeMeasure I M g s ∧
      riemannianVolumeMeasure I M g s ≤
        ENNReal.ofReal (K ^ Module.finrank ℝ E * c) *
          normalizedHausdorffMeasure (Module.finrank ℝ E) s := by
  choose U hUo hpU hU using fun p : M =>
    exists_isOpen_normalizedHausdorffMeasure_riemannianVolumeMeasure_comparison
      g hEnorm p hK hc
  obtain ⟨t, htc, htU⟩ := countable_cover_nhds_of_sigmaCompact
    (fun p => (hUo p).mem_nhds (hpU p))
  rcases isEmpty_or_nonempty M with hM | ⟨⟨p₀⟩⟩
  · simp [Subsingleton.elim s ∅]
  have htne : t.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have h := htU ▸ mem_univ p₀
    simp [hne] at h
  obtain ⟨f, rfl⟩ := htc.exists_eq_range htne
  have hcov : ⋃ k, U (f k) = univ := by rw [← htU, biUnion_range]
  exact ⟨measure_le_mul_of_iUnion_eq_univ _ _ _ (fun k => U (f k))
      (fun k => (hUo (f k)).measurableSet) hcov (fun k A hA hAU => (hU (f k) A hA hAU).1) hs,
    measure_le_mul_of_iUnion_eq_univ _ _ _ (fun k => U (f k))
      (fun k => (hUo (f k)).measurableSet) hcov (fun k A hA hAU => (hU (f k) A hA hAU).2) hs⟩

end Local

/-! ### Public statements for an arbitrary Borel structure -/

section Public

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  [MeasurableSpace M] [BorelSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

open DifferentialGeometry.Geometry.Riemannian

/-- Two-sided comparison with constant `K ^ n * c` for every `K > 1`, `c > 1`, on every
measurable set. -/
theorem normalizedHausdorffMeasure_riemannianVolumeMeasure_comparison
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {K c : ℝ} (hK : 1 < K) (hc : 1 < c) {s : Set M} (hs : MeasurableSet s) :
    MeasureTheory.normalizedHausdorffMeasure (Module.finrank ℝ E) s ≤
        ENNReal.ofReal (K ^ Module.finrank ℝ E * c) *
          DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I M g s ∧
      DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I M g s ≤
        ENNReal.ofReal (K ^ Module.finrank ℝ E * c) *
          MeasureTheory.normalizedHausdorffMeasure (Module.finrank ℝ E) s := by
  obtain rfl := BorelSpace.measurable_eq (α := M)
  exact normalizedHausdorffMeasure_riemannianVolumeMeasure_comparison_borel g hEnorm hK hc hs

/-- The exact identity on every set: the normalized `n`-dimensional Hausdorff measure of the
length distance is the Riemannian volume, `n = finrank ℝ E`. -/
theorem normalizedHausdorffMeasure_apply_eq_riemannianVolumeMeasure_apply
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g) (s : Set M) :
    MeasureTheory.normalizedHausdorffMeasure (Module.finrank ℝ E) s =
      DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I M g s := by
  obtain rfl := BorelSpace.measurable_eq (α := M)
  let _ : MeasurableSpace M := borel M
  have hμ : (MeasureTheory.normalizedHausdorffMeasure (Module.finrank ℝ E) : Measure M) =
      DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I M g := by
    ext t ht
    exact le_antisymm
      (le_of_forall_one_lt_le_ofReal_pow_mul _ fun r hr =>
        (normalizedHausdorffMeasure_riemannianVolumeMeasure_comparison g hEnorm hr hr ht).1)
      (le_of_forall_one_lt_le_ofReal_pow_mul _ fun r hr =>
        (normalizedHausdorffMeasure_riemannianVolumeMeasure_comparison g hEnorm hr hr ht).2)
  rw [hμ]

/-- Dimension three, every set: normalized `ℋ³ = vol_g`. -/
theorem normalizedHausdorffMeasure_three_apply_eq_riemannianVolumeMeasure_apply
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hdim : Module.finrank ℝ E = 3) (s : Set M) :
    MeasureTheory.normalizedHausdorffMeasure 3 s =
      DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I M g s := by
  have h := normalizedHausdorffMeasure_apply_eq_riemannianVolumeMeasure_apply g hEnorm s
  rw [hdim] at h
  exact h

end Public

/-! ### The exact identity as an equality of Borel measures -/

section Identity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

open DifferentialGeometry.Geometry.Riemannian

/-- The exact identity of Borel measures, `n = finrank ℝ E`. -/
theorem normalizedHausdorffMeasure_eq_riemannianVolumeMeasure
    {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g) :
    letI : MeasurableSpace M := borel M
    haveI : BorelSpace M := ⟨rfl⟩
    (MeasureTheory.normalizedHausdorffMeasure (Module.finrank ℝ E) : Measure M) =
      DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I M g := by
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  ext s _
  exact normalizedHausdorffMeasure_apply_eq_riemannianVolumeMeasure_apply g hEnorm s

/-- Dimension three: `normalizedHausdorffMeasure 3 = riemannianVolumeMeasure I M g` as Borel
measures. -/
theorem normalizedHausdorffMeasure_three_eq_riemannianVolumeMeasure
    {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hdim : Module.finrank ℝ E = 3) :
    letI : MeasurableSpace M := borel M
    haveI : BorelSpace M := ⟨rfl⟩
    (MeasureTheory.normalizedHausdorffMeasure 3 : Measure M) =
      DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I M g := by
  have h := normalizedHausdorffMeasure_eq_riemannianVolumeMeasure g hEnorm
  rw [hdim] at h
  exact h

/-- For the length distance induced by `g`, normalized three-dimensional Hausdorff measure
equals the smooth Riemannian volume of `g`. -/
theorem lengthMetric_normalizedHausdorffMeasure_three_eq_riemannianVolumeMeasure
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T3Space M]
    [SigmaCompactSpace M] (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 3) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
    letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
    letI : MeasurableSpace M := borel M
    haveI : BorelSpace M := ⟨rfl⟩
    (MeasureTheory.normalizedHausdorffMeasure 3 : Measure M) =
      DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I M g := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  have _ : IsRiemannianManifold I M := ⟨fun _ _ => rfl⟩
  exact normalizedHausdorffMeasure_three_eq_riemannianVolumeMeasure g
    (isMetricNorm_of_riemannianBundle (I := I) g) hdim

end Identity

end DifferentialGeometry.Geometry.Metric

end

/- DifferentialGeometry, Apache License 2.0. Adapted module LocalContraction. -/
/-!
# Local distance contraction gives volume contraction

Adapted from
`DifferentialGeometry/Geometry/Flow/RicciFlow/LongTime/Ch12/EventVolumeHausdorff_S14.lean`
at revision `bafefb7ce5ce7e40417641d67e6e95727b7bba1f`.
-/

set_option autoImplicit false
noncomputable section
open Bundle Set Filter MeasureTheory TopologicalSpace Manifold
open scoped Manifold ContDiff ENNReal Topology NNReal
namespace GC.LongTime.Ch12

open DifferentialGeometry DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Metric

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}

/-- A map that is locally distance non-increasing (for the length distances of two smooth
Riemannian metrics on three-manifolds) at every point of a measurable set `A` does not increase
Riemannian volume: `vol_h (f '' A) ≤ vol_g A`.  Route: `ℋ³ = vol` on both sides
(`lengthMetric_normalizedHausdorffMeasure_three_eq_riemannianVolumeMeasure`), a countable
disjointed cover of `A`, and `normalizedHausdorffMeasure_image_le`. -/
theorem riemannianVolumeMeasure_image_le_of_local_edist_le_S14
    (hE : Module.finrank ℝ E = 3) (hF : Module.finrank ℝ F = 3)
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T3Space X]
    [SigmaCompactSpace X] [SecondCountableTopology X]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J ∞ Y] [T3Space Y]
    [SigmaCompactSpace Y]
    (g : SmoothRiemannianMetric I X) (h : SmoothRiemannianMetric J Y) (f : X → Y)
    {A : Set X} (hA : MeasurableSet[borel X] A)
    (hloc : ∀ x ∈ A, ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U,
      riemannianEDistOf h (f y) (f z) ≤ riemannianEDistOf g y z) :
    riemannianVolumeMeasure J Y h (f '' A) ≤ riemannianVolumeMeasure I X g A := by
  classical
  let : RiemannianBundle (fun x : X => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle E (fun x : X => TangentSpace I x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : EMetricSpace X := EMetricSpace.ofRiemannianMetric I X
  let : RiemannianBundle (fun y : Y => TangentSpace J y) := ⟨h.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle F (fun y : Y => TangentSpace J y) :=
    ⟨h.inner, h.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : EMetricSpace Y := EMetricSpace.ofRiemannianMetric J Y
  let : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have hX : (normalizedHausdorffMeasure 3 : Measure X) = riemannianVolumeMeasure I X g :=
    lengthMetric_normalizedHausdorffMeasure_three_eq_riemannianVolumeMeasure (I := I) (M := X) g hE
  have hY : (normalizedHausdorffMeasure 3 : Measure Y) = riemannianVolumeMeasure J Y h :=
    lengthMetric_normalizedHausdorffMeasure_three_eq_riemannianVolumeMeasure (I := J) (M := Y) h hF
  rw [← hX, ← hY]
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  choose! U hU hUle using hloc
  obtain ⟨t, htA, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := A)
    (f := fun x => interior (U x))
    (fun x hx => mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.mpr (hU x hx)))
  obtain ⟨x0, hx0A⟩ := hne
  have htne : t.Nonempty := by
    have := hcov hx0A
    simp only [mem_iUnion] at this
    obtain ⟨x, hx, _⟩ := this
    exact ⟨x, hx⟩
  obtain ⟨c, hc⟩ := htc.exists_eq_range htne
  let S : ℕ → Set X := fun n => A ∩ interior (U (c n))
  have hcA : ∀ n, c n ∈ A := fun n => htA (hc ▸ mem_range_self n)
  have hSmeas : ∀ n, MeasurableSet (S n) := fun n =>
    hA.inter isOpen_interior.measurableSet
  have hAS : A = ⋃ n, S n := by
    ext x
    constructor
    · intro hx
      have := hcov hx
      simp only [mem_iUnion] at this
      obtain ⟨y, hy, hxy⟩ := this
      rw [hc] at hy
      obtain ⟨n, rfl⟩ := hy
      exact mem_iUnion.mpr ⟨n, hx, hxy⟩
    · intro hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact hn.1
  let B : ℕ → Set X := disjointed S
  have hBmeas : ∀ n, MeasurableSet (B n) := MeasurableSet.disjointed hSmeas
  have hBdisj : Pairwise (Function.onFun Disjoint B) := disjoint_disjointed S
  have hAB : A = ⋃ n, B n := by rw [iUnion_disjointed, ← hAS]
  have hlip : ∀ n, LipschitzOnWith 1 f (B n) := by
    intro n y hy z hz
    rw [ENNReal.coe_one, one_mul]
    have hyU : y ∈ U (c n) := interior_subset (disjointed_subset S n hy).2
    have hzU : z ∈ U (c n) := interior_subset (disjointed_subset S n hz).2
    exact hUle (c n) (hcA n) y hyU z hzU
  calc (normalizedHausdorffMeasure 3 : Measure Y) (f '' A)
      = (normalizedHausdorffMeasure 3 : Measure Y) (⋃ n, f '' B n) := by
        rw [hAB, image_iUnion]
    _ ≤ ∑' n, (normalizedHausdorffMeasure 3 : Measure Y) (f '' B n) := measure_iUnion_le _
    _ ≤ ∑' n, (normalizedHausdorffMeasure 3 : Measure X) (B n) := by
        refine ENNReal.tsum_le_tsum fun n => ?_
        have := normalizedHausdorffMeasure_image_le (hlip n) 3
        simpa using this
    _ = (normalizedHausdorffMeasure 3 : Measure X) (⋃ n, B n) :=
        (measure_iUnion hBdisj hBmeas).symm
    _ = (normalizedHausdorffMeasure 3 : Measure X) A := by rw [← hAB]

end GC.LongTime.Ch12

end

/- DifferentialGeometry, Apache License 2.0. Adapted module RetainedPart. -/
/-! # Volume on the retained part outside the surgery tubes -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory TopologicalSpace Manifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal Topology
universe u
namespace GC.LongTime.Ch12

variable {P Q : OrientedThreeStage.{u}} {a s : ℝ} (E : MetricCutCapEvent P Q a s)

/-- Points of the incoming stage lying in the retained core. -/
def retainedPts_S14 : Set P.Carrier := Subtype.val '' E.transition.trace.retainedCore

/-- The (closed) tube images. -/
def tubeClosure_S14 : Set P.Carrier := ⋃ α, Set.range (E.transition.trace.tubes.tube α)

theorem isClosed_tubeClosure_S14 : IsClosed (tubeClosure_S14 E) := by
  have : Finite E.transition.trace.tubes.Index := inferInstance
  exact isClosed_iUnion_of_finite fun α =>
    (isCompact_range (E.transition.trace.tubes.tube α).continuous).isClosed

theorem tubeClosure_compl_subset_core_S14 :
    (tubeClosure_S14 E)ᶜ ⊆ E.transition.trace.tubes.core := by
  intro p hp hpb
  apply hp
  simp only [mem_iUnion] at hpb
  obtain ⟨α, hα⟩ := hpb
  obtain ⟨z, _, rfl⟩ := hα
  exact mem_iUnion.mpr ⟨α, mem_range_self z⟩

/-- A preconnected subset of the core lies entirely inside the retained core or entirely outside
it. -/
theorem conn_retained_S14 {T : Set P.Carrier} (hT : IsPreconnected T)
    (hTc : T ⊆ E.transition.trace.tubes.core) {x y : P.Carrier} (hx : x ∈ T) (hy : y ∈ T)
    (hxr : x ∈ retainedPts_S14 E) : y ∈ retainedPts_S14 E := by
  have hpc : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.mp hT
  let g : T → Q.Carrier ⊕ E.discarded.Carrier := fun p =>
    E.transition.trace.presentation (E.transition.trace.capping.coreInclusion ⟨p.1, hTc p.2⟩)
  have hg : Continuous g :=
    E.transition.trace.presentation.continuous.comp
      (E.transition.trace.capping.coreInclusion.continuous.comp
        (continuous_subtype_val.subtype_mk _))
  have hrange : IsPreconnected (range g) := isPreconnected_range hg
  have hcases := hrange.subset_or_subset isOpen_range_inl isOpen_range_inr
    (Set.disjoint_left.mpr (by rintro _ ⟨a, rfl⟩ ⟨b, hb⟩; cases hb))
    (by rw [Set.range_inl_union_range_inr]; exact subset_univ _)
  obtain ⟨xx, hxx, rfl⟩ := hxr
  obtain ⟨q, hq⟩ := hxx
  have hgx : g ⟨xx.1, hx⟩ = Sum.inl q := by
    simpa only [g] using hq
  have hleft : range g ⊆ range (Sum.inl : Q.Carrier → _) := by
    rcases hcases with h | h
    · exact h
    · exfalso
      obtain ⟨q', hq'⟩ := h (mem_range_self (⟨xx.1, hx⟩ : T))
      rw [hgx] at hq'
      cases hq'
  obtain ⟨q', hq'⟩ := hleft (mem_range_self (⟨y, hy⟩ : T))
  exact ⟨⟨y, hTc hy⟩, ⟨q', hq'.symm⟩, rfl⟩

/-- Retained core points off the closed tubes. -/
def offTubeRetained_S14 : Set P.Carrier := (tubeClosure_S14 E)ᶜ ∩ retainedPts_S14 E

theorem isOpen_offTubeRetained_S14 [LocallyConnectedSpace P.Carrier] :
    IsOpen (offTubeRetained_S14 E) := by
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨hpU, hpR⟩
  have hU : (tubeClosure_S14 E)ᶜ ∈ 𝓝 p :=
    (isClosed_tubeClosure_S14 E).isOpen_compl.mem_nhds hpU
  obtain ⟨V, ⟨hVo, hpV, hVc⟩, hVU⟩ := (LocallyConnectedSpace.open_connected_basis p).mem_iff.mp hU
  refine Filter.mem_of_superset (hVo.mem_nhds hpV) fun y hy => ?_
  exact ⟨hVU hy, conn_retained_S14 E hVc.isPreconnected
    (hVU.trans (tubeClosure_compl_subset_core_S14 E)) hpV hy hpR⟩

theorem offTubeRetained_subset_old_S14 :
    offTubeRetained_S14 E ⊆ Subtype.val '' E.old := by
  rintro p ⟨hpU, xx, hxx, rfl⟩
  refine ⟨xx, E.old_contains_outside xx hxx fun α hα => hpU ?_, rfl⟩
  exact mem_iUnion.mpr ⟨α, hα.choose, by rw [hα.choose_spec.2]⟩

private local instance sigmaCompactTRO3_S14 {a s : ℝ} (G : P.IncomingSlab a s) :
    SigmaCompactSpace G.terminalRegularOpen :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel
      G.terminalRegularOpen.isOpen)

/-- The retained core off the closed tubes is mapped isometrically onto an open set of the output:
`T` covers `oldOutput` of every old point off the tubes, and its volume is at most that of the
corresponding open region of the terminal limit. -/
theorem offTube_image_S14 [LocallyConnectedSpace P.Carrier] : ∃ T : Set Q.Carrier,
    riemannianVolumeMeasure ThreeModel Q.Carrier E.outputMetric T ≤
      riemannianVolumeMeasure ThreeModel E.incoming.terminalRegularOpen E.terminal.metric
        {y | y.1 ∈ offTubeRetained_S14 E} ∧
    ∀ z : E.old, z.1.1 ∉ tubeClosure_S14 E → E.oldOutput z ∈ T := by
  let W : TopologicalSpace.Opens E.incoming.terminalRegularOpen :=
    ⟨{y | y.1 ∈ offTubeRetained_S14 E},
      (isOpen_offTubeRetained_S14 E).preimage continuous_subtype_val⟩
  have hzW : ∀ z : E.old, z.1.1 ∉ tubeClosure_S14 E → E.oldTerminal z ∈ W := by
    intro z hz
    change (E.oldTerminal z).1 ∈ offTubeRetained_S14 E
    rw [E.oldTerminal_eq]
    exact ⟨hz, z.1, E.old_retained z.2, rfl⟩
  by_cases hne : Nonempty W
  · obtain ⟨x₀⟩ := hne
    have hW : ∀ x ∈ W, x.val ∈ interior (Subtype.val '' E.old) := by
      intro x hx
      exact interior_maximal (offTubeRetained_subset_old_S14 E) (isOpen_offTubeRetained_S14 E) hx
    obtain ⟨F, hsource, _, hold, hmetric⟩ := E.exists_survivor_partialDiffeomorph W x₀ hW
    let F₁ : PartialDiffeomorph ThreeModel ThreeModel E.incoming.terminalRegularOpen Q.Carrier 1 :=
      { F.toPartialEquiv with
        open_source := F.open_source
        open_target := F.open_target
        contMDiffOn_toFun := F.contMDiffOn_toFun.of_le (by norm_num)
        contMDiffOn_invFun := F.contMDiffOn_invFun.of_le (by norm_num) }
    let : MeasurableSpace E.incoming.terminalRegularOpen := borel _
    have : BorelSpace E.incoming.terminalRegularOpen := ⟨rfl⟩
    have hvol := riemannianVolumeMeasure_image_of_partialIsometry
      E.terminal.metric E.outputMetric F₁
      (A := (W : Set E.incoming.terminalRegularOpen))
      (fun x hx v w => by
        change x ∈ F.source at hx
        rw [hsource] at hx
        exact (hmetric x hx v w).symm)
      W.isOpen.measurableSet (by change _ ⊆ F.source; rw [hsource])
    refine ⟨F₁ '' (W : Set E.incoming.terminalRegularOpen), hvol.symm.le, ?_⟩
    intro z hz
    refine ⟨E.oldTerminal z, hzW z hz, ?_⟩
    exact hold z (hzW z hz)
  · refine ⟨∅, by simp, fun z hz => ?_⟩
    exact absurd ⟨E.oldTerminal z, hzW z hz⟩ hne

end GC.LongTime.Ch12

end

/- DifferentialGeometry, Apache License 2.0. Adapted module CapBand. -/
/-! # The volume of a cap controlled by its incoming band -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory TopologicalSpace Manifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal Topology
universe u
namespace GC.LongTime.Ch12

variable {P Q : OrientedThreeStage.{u}} {a s : ℝ} {E : MetricCutCapEvent P Q a s}
  {fixed : StaticCapScaffold} {D : ℝ} {m : ℕ} {η : ℝ} {b : E.RetainedBoundaryIndex}

/-- The inclusion of a presented static cap into the output stage does not increase the length
distance (it is a local isometry). -/
theorem inclusion_edist_le_S14 (S : E.PresentedStaticCap fixed D m η b)
    (u v : S.witness.Output) :
    riemannianEDistOf E.outputMetric (S.inclusion u) (S.inclusion v) ≤
      riemannianEDistOf S.witness.metric u v := by
  have hld : IsLocalDiffeomorph ThreeModel ThreeModel ∞
      (S.inclusion : S.witness.Output → Q.Carrier) := by
    obtain ⟨Q', hQng, hQns, hQimm⟩ := S.inclusion_smooth.isImmersion
    refine DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv _
      S.inclusion_smooth.contMDiff (fun x => ?_) (by simp)
    exact DifferentialGeometry.Topology.Manifold.injective_mfderiv_of_isImmersionAt
      ThreeModel ThreeModel _ x ⟨Q', hQng, hQns, hQimm x⟩
  have h := DifferentialGeometry.Geometry.Metric.edistOf_le_of_quad_of_localDiffeomorph
    S.witness.metric E.outputMetric (S.inclusion : S.witness.Output → Q.Carrier) hld
    (c := 1) one_pos (fun x v => by
      simpa only [one_mul] using (S.inclusion_metric x v v).ge) u v
  simpa using h

/-- Cylinder coordinates `tip ≤ z ≤ 1` of a presented static cap: the region replaced by the cap
together with the first unit of retained collar. -/
def capBandBuf_S14 (S : E.PresentedStaticCap fixed D m η b) : Set (neckBuffer S.delta) :=
  {x | S.witness.tipCoordinate ≤ x.1.2 ∧ x.1.2 ≤ 1}

theorem one_lt_inv_delta_S14 (S : E.PresentedStaticCap fixed D m η b) : 1 < S.delta⁻¹ := by
  have h0 := S.neck.delta_pos
  have h1 := S.neck.delta_lt_one
  rw [lt_inv_comm₀ one_pos h0]
  simpa using h1

theorem capBandBuf_subset_central_S14 (S : E.PresentedStaticCap fixed D m η b) :
    capBandBuf_S14 S ⊆ neckCentralDomain S.delta := by
  intro x hx
  exact ⟨lt_of_lt_of_le S.witness.tipCoordinate_lower hx.1,
    lt_of_le_of_lt hx.2 (one_lt_inv_delta_S14 S)⟩

theorem isCompact_capBandBuf_S14 (S : E.PresentedStaticCap fixed D m η b) :
    IsCompact (capBandBuf_S14 S) := by
  have hT : IsCompact ((univ : Set (Sphere 2)) ×ˢ Icc S.witness.tipCoordinate 1) :=
    isCompact_univ.prod isCompact_Icc
  have hsub : ((univ : Set (Sphere 2)) ×ˢ Icc S.witness.tipCoordinate 1) ⊆
      (neckBuffer S.delta : Set NeckCylinder) := by
    intro x hx
    have h1 := S.witness.tipCoordinate_lower
    have h2 := one_lt_inv_delta_S14 S
    exact ⟨by have := hx.2.1; linarith, by have := hx.2.2; linarith⟩
  have himg : (Subtype.val : neckBuffer S.delta → NeckCylinder) '' capBandBuf_S14 S =
      (univ : Set (Sphere 2)) ×ˢ Icc S.witness.tipCoordinate 1 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨mem_univ _, hy.1, hy.2⟩
    · intro hx
      exact ⟨⟨x, hsub hx⟩, ⟨hx.2.1, hx.2.2⟩, rfl⟩
  exact (Topology.IsInducing.subtypeVal.isCompact_iff).mpr (himg ▸ hT)

/-- The central-domain version of `capBandBuf_S14`. -/
def capBandDom_S14 (S : E.PresentedStaticCap fixed D m η b) :
    Set (neckCentralDomain S.delta) :=
  {x | x.1 ∈ capBandBuf_S14 S}

/-- Central-domain point with prescribed cylinder coordinates. -/
def centralPt_S14 {δ : ℝ} (hδ : 0 < δ) (y : Sphere 2) (z : ℝ) (h1 : -δ⁻¹ < z) (h2 : z < δ⁻¹) :
    neckCentralDomain δ :=
  ⟨⟨(y, z), by
    have := inv_pos.mpr hδ
    exact ⟨by linarith, by linarith⟩⟩, h1, h2⟩

theorem retained_mem_collapse_image_S14 (S : E.PresentedStaticCap fixed D m η b)
    (x : neckRetainedCollar S.delta) (hx : x.1.2 ≤ 1) :
    S.witness.retained x ∈ S.witness.collapse '' capBandDom_S14 S := by
  have hδ := S.neck.delta_pos
  have hpos := inv_pos.mpr hδ
  have h1 : -S.delta⁻¹ < x.1.2 := by have := x.2.1; linarith
  let y := centralPt_S14 hδ x.1.1 x.1.2 h1 x.2.2
  have hy : y ∈ capBandDom_S14 S := ⟨by
    have := S.witness.tipCoordinate_lower
    have := x.2.1
    change S.witness.tipCoordinate ≤ x.1.2
    linarith [S.witness.tipCoordinate_upper, S.witness.radius_pos, fixed.collar_pos,
      standardCapL_pos], hx⟩
  refine ⟨y, hy, ?_⟩
  rw [S.witness.collapse_retained y x.2.1]
  rfl

theorem range_cap_subset_collapse_image_S14 (S : E.PresentedStaticCap fixed D m η b) :
    range S.witness.cap ⊆ S.witness.collapse '' capBandDom_S14 S := by
  have hδ := S.neck.delta_pos
  have hpos := inv_pos.mpr hδ
  have hL := standardCapL_pos
  have htip0 : S.witness.tipCoordinate ≤ 0 := by
    have := S.witness.tipCoordinate_upper
    have := fixed.collar_pos
    linarith
  have hbandOK : ∀ z : ℝ, S.witness.tipCoordinate ≤ z → z ≤ 0 → -S.delta⁻¹ < z ∧ z < S.delta⁻¹ := by
    intro z h1 h2
    exact ⟨lt_of_lt_of_le S.witness.tipCoordinate_lower h1, by linarith⟩
  rw [← S.witness.capChart_range]
  rintro _ ⟨p, rfl⟩
  by_cases hp0 : p.1 = 0
  · obtain ⟨y⟩ : Nonempty (Sphere 2) := ⟨S.neck.sphereMark⟩
    have hz := hbandOK _ le_rfl htip0
    let x := centralPt_S14 hδ y S.witness.tipCoordinate hz.1 hz.2
    refine ⟨x, ⟨le_rfl, (htip0.trans zero_le_one : S.witness.tipCoordinate ≤ 1)⟩, ?_⟩
    rw [S.witness.collapse_tip x le_rfl]
    have hmem : (0 : ThreeSpace) ∈ standardCapClosedCore := by
      simp [standardCapClosedCore, hL.le]
    rw [← S.witness.capChart_tip hmem]
    congr 1
    exact Subtype.ext hp0.symm
  · have hr : 0 < ‖p.1‖ := norm_pos_iff.mpr hp0
    have hrL : ‖p.1‖ ≤ standardCapL := by
      have := p.2
      simpa [standardCapClosedCore] using this
    have hivt := intermediate_value_Icc htip0 S.witness.radial_continuous
    have hmem : ‖p.1‖ ∈ Icc (S.witness.radial S.witness.tipCoordinate) (S.witness.radial 0) := by
      rw [S.witness.radial_tip, S.witness.radial_boundary]
      exact ⟨hr.le, hrL⟩
    obtain ⟨z, hzI, hz⟩ := hivt hmem
    have hzne : S.witness.tipCoordinate < z := by
      rcases hzI.1.eq_or_lt with h | h
      · exfalso
        rw [← h, S.witness.radial_tip] at hz
        exact hr.ne hz
      · exact h
    have hz' := hbandOK z hzI.1 hzI.2
    have hy : ‖‖p.1‖⁻¹ • p.1‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
    let yS : Sphere 2 := ⟨‖p.1‖⁻¹ • p.1, by simpa using hy⟩
    let x := centralPt_S14 hδ yS z hz'.1 hz'.2
    refine ⟨x, ⟨hzI.1, hzI.2.trans (by linarith)⟩, ?_⟩
    have hxmem : S.witness.radial z • yS.1 ∈ standardCapClosedCore := by
      have : S.witness.radial z • yS.1 = p.1 := by
        simp only [yS, hz, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      rw [this]; exact p.2
    rw [S.witness.collapse_radial x hzne hzI.2 hxmem]
    congr 1
    apply Subtype.ext
    change S.witness.radial z • yS.1 = p.1
    simp only [yS, hz, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]

private local instance sigmaCompactTRO2_S14 {a s : ℝ} (G : P.IncomingSlab a s) :
    SigmaCompactSpace G.terminalRegularOpen :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel
      G.terminalRegularOpen.isOpen)

private local instance secondCountableTRO_S14 {a s : ℝ} (G : P.IncomingSlab a s) :
    SecondCountableTopology G.terminalRegularOpen :=
  have : SecondCountableTopology P.Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact ThreeSpace P.Carrier
  inferInstance

theorem isOpenEmbedding_neckChartCentral_S14 (S : E.PresentedStaticCap fixed D m η b) :
    _root_.Topology.IsOpenEmbedding
      (fun x : neckCentralDomain S.delta => S.neck.chart x.1) := by
  have hchart : _root_.Topology.IsOpenEmbedding (S.neck.chart : neckBuffer S.delta →
      E.incoming.terminalRegularOpen) :=
    DifferentialGeometry.Topology.Manifold.isOpenEmbedding_of_injective_immersion
      S.neck.chart S.neck.chart_smooth.contMDiff S.neck.chart_smooth.isEmbedding.injective
      (fun z => DifferentialGeometry.Topology.Manifold.injective_mfderiv_of_isImmersionAt
        NeckCylinderModel ThreeModel S.neck.chart z
          (S.neck.chart_smooth.isImmersion.isImmersionAt z))
      (by simp [Module.finrank_prod, ThreeSpace])
  exact hchart.comp (isOpen_neckCentralDomain S.delta).isOpenEmbedding_subtypeVal

theorem collapse_volume_le_band_S14 (S : E.PresentedStaticCap fixed D m η b) :
    riemannianVolumeMeasure ThreeModel Q.Carrier E.outputMetric
        (S.inclusion '' (S.witness.collapse '' capBandDom_S14 S)) ≤
      riemannianVolumeMeasure ThreeModel E.incoming.terminalRegularOpen E.terminal.metric
        (S.neck.chart '' capBandBuf_S14 S) := by
  have hδ := S.neck.delta_pos
  let Φ : neckCentralDomain S.delta → E.incoming.terminalRegularOpen :=
    fun x => S.neck.chart x.1
  have hΦ : _root_.Topology.IsOpenEmbedding Φ := isOpenEmbedding_neckChartCentral_S14 S
  have hne : Nonempty (neckCentralDomain S.delta) :=
    ⟨centralPt_S14 hδ S.neck.sphereMark 0 (by simpa using inv_pos.mpr hδ)
      (by simpa using inv_pos.mpr hδ)⟩
  let f : E.incoming.terminalRegularOpen → Q.Carrier :=
    fun x => S.inclusion (S.witness.collapse (Function.invFun Φ x))
  have himg : S.inclusion '' (S.witness.collapse '' capBandDom_S14 S) =
      f '' (Φ '' capBandDom_S14 S) := by
    rw [image_image, image_image]
    apply image_congr
    intro x _
    simp only [f, Function.leftInverse_invFun hΦ.injective x]
  have hcomp : IsCompact (S.neck.chart '' capBandBuf_S14 S) :=
    (isCompact_capBandBuf_S14 S).image S.neck.chart.continuous
  have hset : S.neck.chart '' capBandBuf_S14 S = Φ '' capBandDom_S14 S := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, capBandBuf_subset_central_S14 S hy⟩, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.1, hy, rfl⟩
  rw [himg, ← hset]
  let : MeasurableSpace E.incoming.terminalRegularOpen := borel _
  have : BorelSpace E.incoming.terminalRegularOpen := ⟨rfl⟩
  refine riemannianVolumeMeasure_image_le_of_local_edist_le_S14 (I := ThreeModel) (J := ThreeModel)
    (by simp [ThreeSpace]) (by simp [ThreeSpace]) E.terminal.metric E.outputMetric f
    (hcomp.isClosed.measurableSet) ?_
  intro x hx
  rw [hset] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨U, hU, hUle⟩ := S.witness.exists_mem_nhds_collapse_riemannianEDistOf_le p
  refine ⟨Φ '' U, hΦ.isOpenMap.image_mem_nhds hU, ?_⟩
  rintro _ ⟨y1, hy1, rfl⟩ _ ⟨y2, hy2, rfl⟩
  simp only [f, Function.leftInverse_invFun hΦ.injective y1,
    Function.leftInverse_invFun hΦ.injective y2]
  exact (inclusion_edist_le_S14 S _ _).trans (hUle y1 hy1 y2 hy2)

end GC.LongTime.Ch12

end

/- DifferentialGeometry, Apache License 2.0. Adapted module NeckPartition. -/
/-! # Disjoint source bands for all retained cap sides -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory TopologicalSpace Manifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal Topology
universe u
namespace GC.LongTime.Ch12

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  (R : GeometricCutoffRecord H i parameters)

/-- The point of the incoming stage with neck coordinates `(y, z)` in the neck of the tube `α`. -/
def chartPt_S14 (α : (H.event i).transition.trace.tubes.Index) (y : Sphere 2) (z : ℝ)
    (h : (y, z) ∈ neckBuffer (R.delta α)) : (H.stage i.castSucc).Carrier :=
  ((R.neck α).chart ⟨(y, z), h⟩).1

theorem tube_eq_chartPt_S14 (α : (H.event i).transition.trace.tubes.Index) (y : Sphere 2)
    (z : ℝ) (hz : z ∈ Icc (-2 : ℝ) 2) :
    (H.event i).transition.trace.tubes.tube α (y, ⟨z, hz⟩) =
      chartPt_S14 R α y z (R.tube_in_buffer α (y, ⟨z, hz⟩)) :=
  R.tube_eq α _ _

theorem chartPt_injective_S14 (α : (H.event i).transition.trace.tubes.Index) {y y' : Sphere 2}
    {z z' : ℝ} {h : (y, z) ∈ neckBuffer (R.delta α)} {h' : (y', z') ∈ neckBuffer (R.delta α)}
    (he : chartPt_S14 R α y z h = chartPt_S14 R α y' z' h') : y = y' ∧ z = z' := by
  have h1 : (R.neck α).chart ⟨(y, z), h⟩ = (R.neck α).chart ⟨(y', z'), h'⟩ := Subtype.ext he
  have h2 := (R.neck α).chart_smooth.isEmbedding.injective h1
  have h3 := congrArg Subtype.val h2
  exact ⟨congrArg Prod.fst h3, congrArg Prod.snd h3⟩

theorem chartPt_ne_of_ne_S14 {α β : (H.event i).transition.trace.tubes.Index} (hαβ : α ≠ β)
    {y y' : Sphere 2} {z z' : ℝ} {h : (y, z) ∈ neckBuffer (R.delta α)}
    {h' : (y', z') ∈ neckBuffer (R.delta β)} :
    chartPt_S14 R α y z h ≠ chartPt_S14 R β y' z' h' := by
  intro he
  have h1 : (R.neck α).chart ⟨(y, z), h⟩ = (R.neck β).chart ⟨(y', z'), h'⟩ := Subtype.ext he
  exact Set.disjoint_left.mp (R.buffer_disjoint hαβ) ⟨_, rfl⟩ ⟨_, h1.symm⟩

/-- A neck point with `1 ≤ |z|` lies in the core. -/
theorem chartPt_mem_core_S14 (α : (H.event i).transition.trace.tubes.Index) (y : Sphere 2)
    (z : ℝ) (h : (y, z) ∈ neckBuffer (R.delta α)) (hz : 1 ≤ |z|) :
    chartPt_S14 R α y z h ∈ (H.event i).transition.trace.tubes.core := by
  intro hmem
  have hmem' := mem_iUnion.mp hmem
  obtain ⟨β, x, hx, hxe⟩ := hmem'
  have hxe' : chartPt_S14 R β x.1 x.2.1 (R.tube_in_buffer β x) =
      chartPt_S14 R α y z h := by
    rw [← hxe]
    exact (R.tube_eq β x (R.tube_in_buffer β x)).symm
  by_cases hβα : β = α
  · subst hβα
    obtain ⟨_, hzz⟩ := chartPt_injective_S14 R β hxe'
    have h1 : -1 < z := hzz ▸ hx.1
    have h2 : z < 1 := hzz ▸ hx.2
    rcases le_or_gt 0 z with hz0 | hz0
    · rw [abs_of_nonneg hz0] at hz; linarith
    · rw [abs_of_neg hz0] at hz; linarith
  · exact chartPt_ne_of_ne_S14 R hβα hxe'

/-- Segment lemma: the cylinder segment from the cutting level `±1` to `z` (on the side of `σ`)
lies in the core, and if one of its points is retained then the boundary `(α, σ)` is retained. -/
theorem seg_S14 (α : (H.event i).transition.trace.tubes.Index) (σ : Bool) (y : Sphere 2)
    (z : ℝ) (h : (y, z) ∈ neckBuffer (R.delta α))
    (hσ : σ = true → 1 ≤ z) (hσ' : σ = false → z ≤ -1) :
    chartPt_S14 R α y z h ∈ (H.event i).transition.trace.tubes.core ∧
    (chartPt_S14 R α y z h ∈ retainedPts_S14 (H.event i) →
      (H.event i).RetainedBoundary (α, σ)) := by
  have hδ := inv_pos.mpr (R.delta_pos α)
  let lvl : ℝ := if σ then 1 else -1
  have hseg : ∀ w ∈ uIcc lvl z, 1 ≤ |w| ∧ (σ = true → 1 ≤ w) ∧ (σ = false → w ≤ -1) := by
    intro w hw
    cases σ
    · have h1 := hσ' rfl
      have : lvl = -1 := by simp [lvl]
      rw [this, mem_uIcc] at hw
      have hw' : w ≤ -1 := by rcases hw with hw | hw <;> linarith [hw.1, hw.2]
      exact ⟨by rw [abs_of_neg (by linarith)]; linarith, by simp, fun _ => hw'⟩
    · have h1 := hσ rfl
      have : lvl = 1 := by simp [lvl]
      rw [this, mem_uIcc] at hw
      have hw' : 1 ≤ w := by rcases hw with hw | hw <;> linarith [hw.1, hw.2]
      exact ⟨by rw [abs_of_pos (by linarith)]; exact hw', fun _ => hw', by simp⟩
  have hbuf : ∀ w ∈ uIcc lvl z, (y, w) ∈ neckBuffer (R.delta α) := by
    intro w hw
    have hl : |lvl| = 1 := by by_cases hs : σ <;> simp [lvl, hs]
    have h1 : -(R.delta α)⁻¹ - 1 < z := h.1
    have h2 : z < (R.delta α)⁻¹ + 1 := h.2
    have hl1 : -1 ≤ lvl := by by_cases hs : σ <;> simp [lvl, hs]
    have hl2 : lvl ≤ 1 := by by_cases hs : σ <;> simp [lvl, hs]
    rw [mem_uIcc] at hw
    constructor <;> rcases hw with hw | hw <;> linarith [hw.1, hw.2]
  let φ : Sphere 2 × uIcc lvl z → (H.stage i.castSucc).Carrier := fun w =>
    chartPt_S14 R α w.1 w.2.1 (hbuf w.2.1 w.2.2)
  have hφ : Continuous φ := by
    have : Continuous fun w : Sphere 2 × uIcc lvl z =>
        (⟨(w.1, w.2.1), hbuf w.2.1 w.2.2⟩ : neckBuffer (R.delta α)) :=
      Continuous.subtype_mk (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)) _
    exact continuous_subtype_val.comp ((R.neck α).chart.continuous.comp this)
  have : ConnectedSpace (Sphere 2) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num)
      (0 : EuclideanSpace ℝ (Fin 3)) (by norm_num : (0 : ℝ) ≤ 1))
  have : PreconnectedSpace (uIcc lvl z) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_uIcc
  have hT : IsPreconnected (range φ) := isPreconnected_range hφ
  have hTc : range φ ⊆ (H.event i).transition.trace.tubes.core := by
    rintro _ ⟨w, rfl⟩
    exact chartPt_mem_core_S14 R α w.1 w.2.1 _ (hseg w.2.1 w.2.2).1
  have hzmem : z ∈ uIcc lvl z := right_mem_uIcc
  have hx0 : chartPt_S14 R α y z h = φ (y, ⟨z, hzmem⟩) := rfl
  refine ⟨hTc ⟨(y, ⟨z, hzmem⟩), hx0.symm⟩, fun hret y' => ?_⟩
  have hlmem : lvl ∈ uIcc lvl z := left_mem_uIcc
  have hb : ((H.event i).transition.trace.tubes.coreBoundarySphere (α, σ) y').1 =
      φ (y', ⟨lvl, hlmem⟩) := by
    have hlev : ((TubeSystem.boundaryLevel σ : Icc (-2 : ℝ) 2) : ℝ) = lvl := by
      cases σ <;> simp [TubeSystem.boundaryLevel, lvl]
    change (H.event i).transition.trace.tubes.tube α (y', TubeSystem.boundaryLevel σ) = _
    rw [tube_eq_chartPt_S14 R α y' _ (TubeSystem.boundaryLevel σ).2]
    simp only [φ, hlev]
  have hrt := conn_retained_S14 (H.event i) hT hTc (x := chartPt_S14 R α y z h)
    (y := φ (y', ⟨lvl, hlmem⟩)) ⟨(y, ⟨z, hzmem⟩), hx0.symm⟩ ⟨(y', ⟨lvl, hlmem⟩), rfl⟩ hret
  obtain ⟨xx, hxx, hxe⟩ := hrt
  have : xx = (H.event i).transition.trace.tubes.coreBoundarySphere (α, σ) y' :=
    Subtype.ext (hxe.trans hb.symm)
  rw [← this]
  exact hxx

/-- The sign `±1` of the retained side of a retained boundary. -/
def lvl_S14 (b : (H.event i).RetainedBoundaryIndex) : ℝ := if b.1.2 then 1 else -1

theorem lvl_sq_S14 (b : (H.event i).RetainedBoundaryIndex) : lvl_S14 b * lvl_S14 b = 1 := by
  unfold lvl_S14; split_ifs <;> norm_num

theorem abs_lvl_S14 (b : (H.event i).RetainedBoundaryIndex) : |lvl_S14 b| = 1 := by
  unfold lvl_S14; split_ifs <;> norm_num

theorem inv_static_delta_S14 (b : (H.event i).RetainedBoundaryIndex) :
    (R.delta b.1.1)⁻¹ ≥ ((R.static b).delta)⁻¹ + 3 := by
  have hc := parameters.recenterConstant_ge_four
  have hd := R.recenter_delta b
  have hα := R.delta_pos b.1.1
  have hb1 := (R.static b).neck.delta_lt_one
  have hbpos := (R.static b).neck.delta_pos
  have h1 : 1 < ((R.static b).delta)⁻¹ := by
    rw [lt_inv_comm₀ one_pos hbpos]; simpa using hb1
  have hm : (R.delta b.1.1)⁻¹ = parameters.recenterConstant * ((R.static b).delta)⁻¹ := by
    rw [hd, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by linarith), one_mul]
  rw [hm]
  nlinarith

theorem recenter_buf_S14 (b : (H.event i).RetainedBoundaryIndex)
    (q : neckBuffer (R.static b).delta) :
    (q.1.1, lvl_S14 b * (1 + q.1.2)) ∈ neckBuffer (R.delta b.1.1) := by
  have h3 := inv_static_delta_S14 R b
  have h1 : -((R.static b).delta)⁻¹ - 1 < q.1.2 := q.2.1
  have h2 : q.1.2 < ((R.static b).delta)⁻¹ + 1 := q.2.2
  have hl : |lvl_S14 b| = 1 := abs_lvl_S14 b
  have hab : |lvl_S14 b * (1 + q.1.2)| < ((R.static b).delta)⁻¹ + 2 := by
    rw [abs_mul, hl, one_mul]
    rw [abs_lt]; constructor <;> linarith
  rw [abs_lt] at hab
  constructor <;> linarith [hab.1, hab.2]

theorem static_chart_eq_S14 (b : (H.event i).RetainedBoundaryIndex)
    (q : neckBuffer (R.static b).delta) :
    (((R.static b).neck.chart q) : (H.event i).incoming.terminalRegularOpen).1 =
      chartPt_S14 R b.1.1 q.1.1 (lvl_S14 b * (1 + q.1.2)) (recenter_buf_S14 R b q) := by
  have := R.recenter_chart b q (recenter_buf_S14 R b q)
  unfold chartPt_S14
  rw [this]
  rfl

/-- Band points of a static cap are not off-tube retained points. -/
theorem band_not_offTube_S14 (b : (H.event i).RetainedBoundaryIndex)
    (q : neckBuffer (R.static b).delta) (hq : q ∈ capBandBuf_S14 (R.static b)) :
    ((R.static b).neck.chart q : (H.event i).incoming.terminalRegularOpen).1 ∉
      offTubeRetained_S14 (H.event i) := by
  rintro ⟨hnt, hret⟩
  rw [static_chart_eq_S14 R b q] at hnt hret
  set za : ℝ := lvl_S14 b * (1 + q.1.2) with hza
  have hq1 : q.1.2 ≤ 1 := hq.2
  have hbq := b.2
  have hb' : (H.event i).RetainedBoundary (b.1.1, b.1.2) := b.2
  have hos := R.one_retained_side b.1.1
  have hxbuf := recenter_buf_S14 R b q
  by_cases h2 : |za| ≤ 2
  · apply hnt
    have hz : za ∈ Icc (-2 : ℝ) 2 := abs_le.mp h2
    exact mem_iUnion.mpr ⟨b.1.1, ⟨(q.1.1, ⟨za, hz⟩), tube_eq_chartPt_S14 R b.1.1 q.1.1 za hz⟩⟩
  · rw [not_le] at h2
    cases hσ : b.1.2
    · have hl : lvl_S14 b = -1 := by simp [lvl_S14, hσ]
      have hza2 : 2 < za := by
        rcases lt_abs.mp h2 with h | h
        · exact h
        · exfalso; rw [hza, hl] at h; linarith
      have := (seg_S14 R b.1.1 true q.1.1 za hxbuf (fun _ => by linarith) (by simp)).2 hret
      rw [hσ] at hb'
      exact (hos.mp this) hb'
    · have hl : lvl_S14 b = 1 := by simp [lvl_S14, hσ]
      have hza2 : za < -2 := by
        rcases lt_abs.mp h2 with h | h
        · exfalso; rw [hza, hl] at h; linarith
        · linarith
      have := (seg_S14 R b.1.1 false q.1.1 za hxbuf (by simp) (fun _ => by linarith)).2 hret
      rw [hσ] at hb'
      exact (hos.mp hb') this

/-- The terminal-region band replaced by the static cap of the retained boundary `b`. -/
def band_S14 (b : (H.event i).RetainedBoundaryIndex) :
    Set (H.event i).incoming.terminalRegularOpen :=
  (R.static b).neck.chart '' capBandBuf_S14 (R.static b)

include R in
theorem retained_boundary_unique_S14 (b b' : (H.event i).RetainedBoundaryIndex)
    (h : b.1.1 = b'.1.1) : b = b' := by
  obtain ⟨⟨α, σ⟩, hb⟩ := b
  obtain ⟨⟨α', σ'⟩, hb'⟩ := b'
  simp only at h
  subst h
  have hos := R.one_retained_side α
  have : σ = σ' := by
    cases σ <;> cases σ'
    · rfl
    · exact absurd hb (hos.mp hb')
    · exact absurd hb' (hos.mp hb)
    · rfl
  subst this
  rfl

theorem band_disjoint_S14 {b b' : (H.event i).RetainedBoundaryIndex} (hne : b ≠ b') :
    Disjoint (band_S14 R b) (band_S14 R b') := by
  rw [Set.disjoint_left]
  rintro _ ⟨q, _, rfl⟩ ⟨q', _, he⟩
  have hv := congrArg Subtype.val he
  rw [static_chart_eq_S14 R b q, static_chart_eq_S14 R b' q'] at hv
  by_cases hα : b.1.1 = b'.1.1
  · exact hne (retained_boundary_unique_S14 R b b' hα)
  · exact chartPt_ne_of_ne_S14 R hα hv.symm

theorem isCompact_band_S14 (b : (H.event i).RetainedBoundaryIndex) :
    IsCompact (band_S14 R b) :=
  (isCompact_capBandBuf_S14 (R.static b)).image (R.static b).neck.chart.continuous

theorem chartPt_congr_S14 (α : (H.event i).transition.trace.tubes.Index) (y : Sphere 2) {z z' : ℝ}
    (h : (y, z) ∈ neckBuffer (R.delta α)) (h' : (y, z') ∈ neckBuffer (R.delta α)) (hz : z = z') :
    chartPt_S14 R α y z h = chartPt_S14 R α y z' h' := by
  subst hz; rfl

/-- Cover of the output stage: every output point is the image of an old point off the tubes, or
lies in the image of the collapse of a static cap band. -/
theorem cover_S14 (q : (H.stage i.succ).Carrier) :
    (∃ z : (H.event i).old, z.1.1 ∉ tubeClosure_S14 (H.event i) ∧ (H.event i).oldOutput z = q) ∨
    ∃ b : (H.event i).RetainedBoundaryIndex,
      q ∈ (R.static b).inclusion ''
        ((R.static b).witness.collapse '' capBandDom_S14 (R.static b)) := by
  classical
  let tr := (H.event i).transition.trace
  have hex := tr.capping.exhaustive
  have hn : tr.capping.coreInclusion.1 = tr.capping.coreInclusion.1 := rfl
  have hmem : tr.presentation.symm (Sum.inl q) ∈ range tr.capping.coreInclusion ∪
      ⋃ b, range (tr.capping.cap b) := by rw [hex]; trivial
  have hpres : ∀ n, tr.presentation.symm (Sum.inl q) = n → tr.presentation n = Sum.inl q := by
    rintro n rfl; exact tr.presentation.apply_symm_apply _
  rcases hmem with ⟨x, hx⟩ | hmem
  · have hxq : tr.presentation (tr.capping.coreInclusion x) = Sum.inl q := hpres _ hx.symm
    have hxret : x ∈ tr.retainedCore := ⟨q, hxq⟩
    by_cases ht : x.1 ∈ tubeClosure_S14 (H.event i)
    · right
      obtain ⟨α, ⟨y, ⟨zz, hz⟩⟩, hxe⟩ := mem_iUnion.mp ht
      have hxe' : x.1 = chartPt_S14 R α y zz (R.tube_in_buffer α (y, ⟨zz, hz⟩)) := by
        rw [← tube_eq_chartPt_S14 R α y zz hz]; exact hxe.symm
      have h1 : 1 ≤ |zz| := by
        by_contra hlt
        rw [not_le, abs_lt] at hlt
        apply x.2
        exact mem_iUnion.mpr ⟨α, ⟨(y, ⟨zz, hz⟩), hlt, hxe⟩⟩
      have hretP : x.1 ∈ retainedPts_S14 (H.event i) := ⟨x, hxret, rfl⟩
      let σ : Bool := decide (1 ≤ zz)
      have hσ1 : σ = true → 1 ≤ zz := fun h => by simpa [σ] using h
      have hσ2 : σ = false → zz ≤ -1 := by
        intro h
        have : ¬ 1 ≤ zz := by simpa [σ] using h
        rcases le_or_gt 0 zz with h0 | h0
        · rw [abs_of_nonneg h0] at h1; exact absurd h1 this
        · rw [abs_of_neg h0] at h1; linarith
      have hseg := seg_S14 R α σ y zz (R.tube_in_buffer α (y, ⟨zz, hz⟩)) hσ1 hσ2
      have hb : (H.event i).RetainedBoundary (α, σ) := hseg.2 (hxe' ▸ hretP)
      let b : (H.event i).RetainedBoundaryIndex := ⟨(α, σ), hb⟩
      have hlvl : lvl_S14 b * zz ≥ 1 := by
        by_cases hs : σ = true
        · have : lvl_S14 b = 1 := by simp [lvl_S14, b, hs]
          rw [this]; linarith [hσ1 hs]
        · have hs' : σ = false := by simpa using hs
          have : lvl_S14 b = -1 := by simp [lvl_S14, b, hs']
          rw [this]; linarith [hσ2 hs']
      have hlvl2 : lvl_S14 b * zz ≤ 2 := by
        have habs : |lvl_S14 b * zz| = |zz| := by rw [abs_mul, abs_lvl_S14, one_mul]
        have : |zz| ≤ 2 := abs_le.mpr hz
        rw [← habs] at this
        exact (abs_le.mp this).2
      have hδ1 := one_lt_inv_delta_S14 (R.static b)
      let x' : neckRetainedCollar (R.static b).delta :=
        ⟨(y, lvl_S14 b * zz - 1), by linarith, by linarith⟩
      have hx'buf : x'.1 ∈ neckBuffer (R.static b).delta := by
        have := inv_pos.mpr (R.static b).neck.delta_pos
        exact ⟨by have := x'.2.1; linarith, by have := x'.2.2; linarith⟩
      have hpt : ((R.static b).retainedPoint x').1.1 = x.1 := by
        rw [(R.static b).retained_point_eq x' hx'buf]
        have := static_chart_eq_S14 R b ⟨x'.1, hx'buf⟩
        rw [this, hxe']
        apply chartPt_congr_S14
        have := lvl_sq_S14 b
        change lvl_S14 b * (1 + (lvl_S14 b * zz - 1)) = zz
        calc lvl_S14 b * (1 + (lvl_S14 b * zz - 1)) = (lvl_S14 b * lvl_S14 b) * zz := by ring
          _ = zz := by rw [this, one_mul]
      have hxx : ((R.static b).retainedPoint x').1 = x := Subtype.ext hpt
      have hre := (R.static b).retained_eq x'
      rw [hxx, hxq] at hre
      have hqe : q = (R.static b).inclusion ((R.static b).witness.retained x') :=
        Sum.inl.inj hre
      refine ⟨b, ?_⟩
      rw [hqe]
      exact ⟨_, retained_mem_collapse_image_S14 (R.static b) x' (by
        change lvl_S14 b * zz - 1 ≤ 1; linarith), rfl⟩
    · left
      have hxold : x ∈ (H.event i).old := (H.event i).old_contains_outside x hxret (fun α hα => by
        obtain ⟨w, _, hw⟩ := hα
        exact ht (mem_iUnion.mpr ⟨α, w, hw⟩))
      refine ⟨⟨x, hxold⟩, ht, ?_⟩
      have := (H.event i).oldOutput_eq ⟨x, hxold⟩
      rw [hxq] at this
      exact (Sum.inl.inj this).symm
  · obtain ⟨b', hb'⟩ := mem_iUnion.mp hmem
    obtain ⟨p, hp⟩ := hb'
    have hpq : tr.presentation (tr.capping.cap b' p) = Sum.inl q := hpres _ hp.symm
    have : ConnectedSpace ThreeBall := isConnected_iff_connectedSpace.mp
      ((convex_closedBall (0 : ThreeSpace) 1).isConnected ⟨0, by simp⟩)
    have hpc : IsPreconnected (tr.presentation '' range (tr.capping.cap b')) :=
      (isPreconnected_range (tr.capping.cap b').continuous).image _
        tr.presentation.continuous.continuousOn
    have hcases := hpc.subset_or_subset isOpen_range_inl isOpen_range_inr
      (Set.disjoint_left.mpr (by rintro _ ⟨a, rfl⟩ ⟨b, hb⟩; cases hb))
      (by rw [Set.range_inl_union_range_inr]; exact subset_univ _)
    have hleft : tr.presentation '' range (tr.capping.cap b') ⊆ range (Sum.inl : _ → _ ⊕ _) := by
      rcases hcases with h | h
      · exact h
      · exfalso
        obtain ⟨q', hq'⟩ := h ⟨_, ⟨p, rfl⟩, rfl⟩
        rw [hpq] at hq'; cases hq'
    have hb : (H.event i).RetainedBoundary b' := by
      intro y
      have hbd := tr.capping.boundary_eq b' ((tr.capping.attaching b').symm y)
      rw [Homeomorph.apply_symm_apply] at hbd
      have hm : tr.presentation (tr.capping.cap b'
          (sphereToThreeBall ((tr.capping.attaching b').symm y))) ∈
          tr.presentation '' range (tr.capping.cap b') := ⟨_, mem_range_self _, rfl⟩
      obtain ⟨q', hq'⟩ := hleft hm
      exact ⟨q', by rw [← hbd]; exact hq'.symm⟩
    right
    refine ⟨⟨b', hb⟩, ?_⟩
    have hcap := (R.static ⟨b', hb⟩).cap_eq p
    change tr.presentation (tr.capping.cap b' p) = _ at hcap
    rw [hpq] at hcap
    have hqe : q = (R.static ⟨b', hb⟩).inclusion ((R.static ⟨b', hb⟩).witness.cap p) :=
      Sum.inl.inj hcap
    rw [hqe]
    exact ⟨_, range_cap_subset_collapse_image_S14 (R.static ⟨b', hb⟩) (mem_range_self p), rfl⟩

end GC.LongTime.Ch12

end

/- DifferentialGeometry, Apache License 2.0. Adapted module EventComparison. -/
/-! # Volume of the output at a geometric cutoff event -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory TopologicalSpace Manifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal Topology
universe u
namespace GC.LongTime.Ch12

private local instance sigmaCompactTRO4_S14 {P : OrientedThreeStage.{u}} {a s : ℝ}
    (G : P.IncomingSlab a s) : SigmaCompactSpace G.terminalRegularOpen :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel
      G.terminalRegularOpen.isOpen)

/-- VB-B: every actual event carrying a `GeometricCutoffRecord` does not increase volume: the output
stage volume is at most the terminal-limit volume of a compact set of the terminal regular open
set.  No smallness hypothesis on `δ` is needed: the static cap is `1`-Lipschitz-collapsed from the
removed band (`StaticCapWitness.collapse_length`). -/
theorem event_volume_le_compact_S14 {H : ObservedHistory.{u}} {i : Fin H.eventCount}
    {parameters : CutoffParameters} (R : GeometricCutoffRecord H i parameters) :
    ∃ K : Set (H.event i).incoming.terminalRegularOpen, IsCompact K ∧
      riemannianVolumeMeasure ThreeModel (H.stage i.succ).Carrier (H.event i).outputMetric univ ≤
        riemannianVolumeMeasure ThreeModel (H.event i).incoming.terminalRegularOpen
          (H.event i).terminal.metric K := by
  classical
  have : Fact (Module.finrank ℝ ThreeSpace = 3) := ⟨by simp⟩
  have hLC : LocallyPathConnectedSpace (H.stage i.castSucc).Carrier :=
    DifferentialGeometry.Topology.ThreeManifold.Surgery.originalModel_locallyPathConnected
      ThreeModel (by simp [ThreeSpace])
  obtain ⟨T, hTvol, hT⟩ := offTube_image_S14 (H.event i)
  let X := (H.event i).incoming.terminalRegularOpen
  let : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  have : Finite (H.event i).RetainedBoundaryIndex := by
    have : Finite (H.event i).transition.trace.tubes.Index := inferInstance
    infer_instance
  let W₁ : Set X := {y | y.1 ∈ offTubeRetained_S14 (H.event i)}
  let B : Set X := ⋃ b, band_S14 R b
  let K : Set X := range (H.event i).oldTerminal ∪ B
  have hold : CompactSpace (H.event i).old := isCompact_iff_compactSpace.mp (H.event i).old_compact
  have hKc : IsCompact K :=
    (isCompact_range (H.event i).oldTerminal.continuous).union
      (isCompact_iUnion fun b => isCompact_band_S14 R b)
  refine ⟨K, hKc, ?_⟩
  -- covering
  have hcov : (univ : Set (H.stage i.succ).Carrier) ⊆ T ∪ ⋃ b, (R.static b).inclusion ''
      ((R.static b).witness.collapse '' capBandDom_S14 (R.static b)) := by
    intro q _
    rcases cover_S14 R q with ⟨z, hz, rfl⟩ | ⟨b, hb⟩
    · exact Or.inl (hT z hz)
    · exact Or.inr (mem_iUnion.mpr ⟨b, hb⟩)
  have h1 :
      riemannianVolumeMeasure ThreeModel (H.stage i.succ).Carrier (H.event i).outputMetric univ ≤
      riemannianVolumeMeasure ThreeModel (H.stage i.succ).Carrier (H.event i).outputMetric T +
        ∑' b : (H.event i).RetainedBoundaryIndex,
          riemannianVolumeMeasure ThreeModel (H.stage i.succ).Carrier (H.event i).outputMetric
            ((R.static b).inclusion ''
              ((R.static b).witness.collapse '' capBandDom_S14 (R.static b))) :=
    (measure_mono hcov).trans ((measure_union_le _ _).trans
      (add_le_add le_rfl (measure_iUnion_le _)))
  have h2 : ∑' b : (H.event i).RetainedBoundaryIndex,
        riemannianVolumeMeasure ThreeModel (H.stage i.succ).Carrier (H.event i).outputMetric
          ((R.static b).inclusion ''
            ((R.static b).witness.collapse '' capBandDom_S14 (R.static b))) ≤
      ∑' b : (H.event i).RetainedBoundaryIndex,
        riemannianVolumeMeasure ThreeModel X (H.event i).terminal.metric (band_S14 R b) :=
    ENNReal.tsum_le_tsum fun b => collapse_volume_le_band_S14 (R.static b)
  have hBmeas : ∀ b, MeasurableSet (band_S14 R b) := fun b =>
    (isCompact_band_S14 R b).isClosed.measurableSet
  have hW₁ : MeasurableSet W₁ :=
    ((isOpen_offTubeRetained_S14 (H.event i)).preimage continuous_subtype_val).measurableSet
  have hdisj : Pairwise (Function.onFun Disjoint fun b => band_S14 R b) := fun b b' hne =>
    band_disjoint_S14 R hne
  have hBm : MeasurableSet B := MeasurableSet.iUnion hBmeas
  have hWB : Disjoint W₁ B := by
    rw [Set.disjoint_left]
    intro y hy hyB
    obtain ⟨b, q, hq, rfl⟩ := mem_iUnion.mp hyB
    exact band_not_offTube_S14 R b q hq hy
  have h3 : riemannianVolumeMeasure ThreeModel X (H.event i).terminal.metric W₁ +
        ∑' b, riemannianVolumeMeasure ThreeModel X (H.event i).terminal.metric (band_S14 R b) =
      riemannianVolumeMeasure ThreeModel X (H.event i).terminal.metric (W₁ ∪ B) := by
    rw [measure_union hWB hBm, measure_iUnion hdisj hBmeas]
  have hsub : W₁ ∪ B ⊆ K := by
    refine union_subset_union_left _ ?_
    intro y hy
    obtain ⟨z, hz, hze⟩ := offTubeRetained_subset_old_S14 (H.event i) hy
    exact ⟨⟨z, hz⟩, Subtype.ext (by rw [(H.event i).oldTerminal_eq]; exact hze)⟩
  calc _ ≤ _ := h1
    _ ≤ riemannianVolumeMeasure ThreeModel X (H.event i).terminal.metric W₁ +
        ∑' b, riemannianVolumeMeasure ThreeModel X (H.event i).terminal.metric (band_S14 R b) :=
      add_le_add hTvol h2
    _ = _ := h3
    _ ≤ _ := measure_mono hsub

end GC.LongTime.Ch12

end

/-! # Cutoff records on finite observations of the same history -/

noncomputable section
open Set
namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

/-- Stopping a history after a completed event leaves the same backward neck.
Only the upper bound on the number of available stage indices changes. -/
def IncomingBackwardNeck.restrictHistory {H : ObservedHistory.{u}}
    (r : Icc (0 : ℝ) H.horizon) (i : Fin (H.restrict r).eventCount)
    {δ d : ℝ} {k : ℕ} {N : NormalizedNeck ((H.restrict r).event i).terminal.metric δ k}
    (B : IncomingBackwardNeck H (i.castLE (Nat.le_of_lt_succ (H.activeStage r).isLt)) N d) :
    IncomingBackwardNeck (H.restrict r) i N d where
  radius_pos := B.radius_pos
  left_nonneg := B.left_nonneg
  stageChart j := B.stageChart (j.castLE (Nat.le_of_lt_succ (H.activeStage r).isLt))
  stageChart_smooth j := B.stageChart_smooth (j.castLE (Nat.le_of_lt_succ (H.activeStage r).isLt))
  terminal_chart := B.terminal_chart
  crossing j := B.crossing (j.castLE (Nat.le_of_lt_succ (H.activeStage r).isLt))
  metric := B.metric
  terminal_metric := B.terminal_metric
  metric_on_slab j := B.metric_on_slab (j.castLE (Nat.le_of_lt_succ (H.activeStage r).isLt))
  timeDifferenceJet := B.timeDifferenceJet
  timeDifferenceJet_eq := B.timeDifferenceJet_eq
  parabolic_closeness := B.parabolic_closeness
  metric_smooth := B.metric_smooth

/-- The actual surgery records on a history give records for each completed
event when its horizon is shortened, including a horizon exactly at surgery. -/
def ObservedHistory.restrictCutoffRecords (H : ObservedHistory.{u}) (r : Icc (0 : ℝ) H.horizon)
    {parameters : CutoffParameters} (records : ∀ i, GeometricCutoffRecord H i parameters)
    (i : Fin (H.restrict r).eventCount) : GeometricCutoffRecord (H.restrict r) i parameters :=
  let j := i.castLE (Nat.le_of_lt_succ (H.activeStage r).isLt)
  { records j with backward := fun α => ((records j).backward α).restrictHistory r i }

/-- The parameters and the actual presented caps at an old event are
unchanged by restriction to a shorter horizon. -/
theorem ObservedHistory.restrictCutoffRecords_geometry (H : ObservedHistory.{u})
    (r : Icc (0 : ℝ) H.horizon) {parameters : CutoffParameters}
    (records : ∀ i, GeometricCutoffRecord H i parameters) (i : Fin (H.restrict r).eventCount) :
    let j := i.castLE (Nat.le_of_lt_succ (H.activeStage r).isLt)
    HEq (H.restrictCutoffRecords r records i).nominalRadius (records j).nominalRadius ∧
      HEq (H.restrictCutoffRecords r records i).delta (records j).delta ∧
      HEq (H.restrictCutoffRecords r records i).neck (records j).neck ∧
      HEq (H.restrictCutoffRecords r records i).static (records j).static :=
  ⟨HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

/-- An actual observation is a restriction of the tower at its ceiling time.
The restriction keeps the cap geometry chosen for that event. -/
def ObservationTower.observedCutoffRecords {P : OrientedThreeStage.{u}} {g : P.Metric}
    (T : ObservationTower P g) {params : ℕ → CutoffParameters}
    (records : ∀ n i, GeometricCutoffRecord (T.history n) i (params n))
    (t : ℝ) (ht : 0 ≤ t) (i : Fin (T.observe t ht).eventCount) :
    GeometricCutoffRecord (T.observe t ht) i (params ⌈t⌉₊) :=
  (T.history ⌈t⌉₊).restrictCutoffRecords ⟨t, ht, by rw [T.horizon_eq]; exact Nat.le_ceil t⟩
    (records ⌈t⌉₊) i

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

end

/-! # Normalized volume from the actual geometric cutoff records -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

/-- A geometric cutoff record determines the required compact terminal
volume comparison for every event of a finite observed history. -/
theorem ObservedHistory.hasCompactCapVolumeBound_of_records (H : ObservedHistory.{u})
    {p : CutoffParameters} (records : ∀ i, GeometricCutoffRecord H i p) :
    H.HasCompactCapVolumeBound :=
  fun i => GC.LongTime.Ch12.event_volume_le_compact_S14 (records i)

variable {P : OrientedThreeStage.{u}} {g : P.Metric}

/-- The comparison applies at the actual events of each real-time observation.
No prepared replacement metric is chosen after prescribing the flow. -/
theorem ObservationTower.observed_cap_volume_bound (T : ObservationTower P g)
    {params : ℕ → CutoffParameters}
    (records : ∀ n i, GeometricCutoffRecord (T.history n) i (params n))
    (t : ℝ) (ht : 0 ≤ t) :
    (T.observe t ht).HasCompactCapVolumeBound :=
  (T.observe t ht).hasCompactCapVolumeBound_of_records (T.observedCutoffRecords records t ht)

/-- The shifted normalized volume of one compatible all-time surgery flow
decreases, with the cap contribution deduced from its own recorded geometry. -/
theorem ObservationTower.normalizedVolume_antitone_of_cutoff_records (T : ObservationTower P g)
    {params : ℕ → CutoffParameters}
    (records : ∀ n i, GeometricCutoffRecord (T.history n) i (params n))
    {c : ℝ}
    (hc : 0 < c) (h0 : InitialScalarBarrier g c) : Antitone (T.normalizedVolumeCurve c) :=
  T.normalizedVolumeCurve_antitone hc h0 (fun t ht => T.observedCutoffRecords records t ht.le)
    (fun t ht => T.observed_cap_volume_bound records t ht.le)

/-- At large time the unshifted volume in rescaled units tends to the same
finite limit as the monotone shifted volume. -/
theorem ObservationTower.tendsto_unshifted_normalizedVolume_of_cutoff_records
    (T : ObservationTower P g)
    {params : ℕ → CutoffParameters}
    (records : ∀ n i, GeometricCutoffRecord (T.history n) i (params n))
    {c : ℝ}
    (hc : 0 < c) (h0 : InitialScalarBarrier g c) :
    Tendsto (T.normalizedVolumeCurve 0) atTop (𝓝 (⨅ t : ℝ, T.normalizedVolumeCurve c t)) :=
  T.tendsto_normalizedVolumeCurve_change_shift hc h0
    (fun t ht => T.observedCutoffRecords records t ht.le)
    (fun t ht => T.observed_cap_volume_bound records t ht.le) 0

/-- For any compact initial stage, some positive shift makes normalized volume
monotone. In the empty case the initial scalar inequality is vacuous. -/
theorem ObservationTower.exists_shift_normalizedVolume_antitone (T : ObservationTower P g)
    {params : ℕ → CutoffParameters}
    (records : ∀ n i, GeometricCutoffRecord (T.history n) i (params n)) :
    ∃ c : ℝ, 0 < c ∧ InitialScalarBarrier g c ∧ Antitone (T.normalizedVolumeCurve c) := by
  classical
  have hs : ∃ c : ℝ, 0 < c ∧ InitialScalarBarrier g c := by
    cases isEmpty_or_nonempty P.Carrier with
    | inl he =>
      let := he
      exact ⟨1, zero_lt_one, fun x => isEmptyElim x⟩
    | inr hn =>
      let := hn
      exact exists_initialScalarBarrier_of_compact g
  obtain ⟨c, hc, h0⟩ := hs
  exact ⟨c, hc, h0, T.normalizedVolume_antitone_of_cutoff_records records hc h0⟩

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

end

/-! # Total volume of mutually escaping pointed limits

All observers use one subsequence of the same ambient metrics. On that
subsequence, the compact images around any finite choice of observers
eventually become pairwise disjoint.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Manifold Topology ENNReal

namespace DifferentialGeometry
open Integral.Measure CheegerGromovCompactness

universe u v w
namespace CheegerGromovCompactness

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type w} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact
private local instance finiteCoreVolumeInstance1 (P : PointedRiemannianManifold.{u, v, w} I) : MeasurableSpace P.M :=
  borel P.M
private local instance finiteCoreVolumeInstance2 (P : PointedRiemannianManifold.{u, v, w} I) : BorelSpace P.M := ⟨rfl⟩

/-- Disjoint compact regions of finitely many pointed limits draw on the
volume of a single ambient sequence. Completeness and connectedness of each
limit place every fixed compact set in a bounded neighborhood of its mark. -/
theorem finset_pointedLimit_volumes_le_liminf
    {ι : Type*} {X : PointedRiemannianSeq.{u, v, w} I} {φ : ℕ → ℕ}
    (p : ι → (i : ℕ) → (X.obj i).M) (L : ι → PointedRiemannianManifold.{u, v, w} I)
    [NeZero (Module.finrank ℝ E)] [∀ a, PreconnectedSpace (L a).M]
    (F : ∀ a, PointedRiemannianConvergenceMaps (X.repoint (p a)) (L a) φ)
    (C : ∀ a, MetricConvergenceData (F a))
    (hC : ∀ a i, (C a).domain i = CanonicalMetricCompactness.canonicalSourceData (F a) i)
    (hL : ∀ a, MetricComplete (L a))
    (hsep : ∀ a b, a ≠ b → Tendsto (fun i =>
      riemannianEDistOf (X.obj (φ i)).metric (p a (φ i)) (p b (φ i))) atTop (𝓝 ⊤))
    (s : Finset ι) :
    ∑ a ∈ s, (L a).totalVolume ≤ liminf (fun i => (X.obj (φ i)).totalVolume) atTop := by
  classical
  let μ := fun a => riemannianVolumeMeasure I (L a).M (L a).metric
  let ν := fun i => riemannianVolumeMeasure I (X.obj (φ i)).M (X.obj (φ i)).metric
  have hcompact (K : ∀ a, Set (L a).M) (hK : ∀ a, IsCompact (K a)) :
      ∑ a ∈ s, μ a (K a) ≤ liminf (fun i => (X.obj (φ i)).totalVolume) atTop := by
    choose A _ hA using fun a => (F a).exists_eventually_image_compact_subset_ball (C a)
      (fun i => by rw [hC a i]; rfl) (hL a) (hK a)
    let V : ι → (i : ℕ) → Set (X.obj (φ i)).M := fun a i => (F a).map i '' K a
    have hlim (a : ι) : Tendsto (fun i => ν i (V a i)) atTop (𝓝 (μ a (K a))) :=
      (F a).tendsto_volume_image_compact (C a) (hC a) (hK a)
    apply (le_of_eq (tendsto_finsetSum s (fun a _ => hlim a)).liminf_eq.symm).trans
    refine liminf_le_liminf ?_
    have hnear := (eventually_all_finset s).2 (fun a _ => hA a)
    have hfar : ∀ᶠ i in atTop, ∀ a ∈ s, ∀ b ∈ s, a ≠ b →
        ENNReal.ofReal (A a) + ENNReal.ofReal (A b) <
          riemannianEDistOf (X.obj (φ i)).metric (p a (φ i)) (p b (φ i)) := by
      apply (eventually_all_finset s).2
      intro a _
      apply (eventually_all_finset s).2
      intro b _
      by_cases hab : a = b
      · exact Eventually.of_forall fun _ hn => (hn hab).elim
      · exact ((hsep a b hab).eventually (Ioi_mem_nhds
          (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩))).mono
          (fun _ hi _ => hi)
    filter_upwards [hnear, hfar] with i hnear hfar
    change ∑ a ∈ s, ν i (V a i) ≤ ν i univ
    have hdis : (s : Set ι).PairwiseDisjoint (fun a => V a i) := by
      intro a ha b hb hab
      apply Set.disjoint_left.mpr
      intro z hza hzb
      have h₁ := (hnear a ha).2 hza
      have h₂ := (hnear b hb).2 hzb
      change riemannianEDistOf (X.obj (φ i)).metric (p a (φ i)) z ≤ ENNReal.ofReal (A a) at h₁
      change riemannianEDistOf (X.obj (φ i)).metric (p b (φ i)) z ≤ ENNReal.ofReal (A b) at h₂
      rw [riemannianEDistOf_comm _ (p b (φ i)) z] at h₂
      exact ((riemannianEDistOf_triangle _ (p a (φ i)) z (p b (φ i))).trans
        (add_le_add h₁ h₂)).not_gt (hfar a ha b hb hab)
    have hmeas (a : ι) (ha : a ∈ s) : MeasurableSet (V a i) :=
      ((hK a).image_of_continuousOn
        (((F a).partialDiffeomorph i).contMDiffOn_toFun.continuousOn.mono
          (hnear a ha).1)).measurableSet
    rw [← measure_biUnion_finset hdis hmeas]
    exact measure_mono (subset_univ _)
  have hexh (a : ι) : Tendsto (fun n => μ a (compactCovering (L a).M n)) atTop
      (𝓝 ((L a).totalVolume)) := by
    have h := tendsto_measure_iUnion_atTop (μ := μ a) (compactCovering_subset (L a).M)
    rwa [iUnion_compactCovering] at h
  exact le_of_tendsto' (tendsto_finsetSum s (fun a _ => hexh a))
    (fun n => hcompact (fun a => compactCovering (L a).M n)
      (fun a => isCompact_compactCovering (L a).M n))

/-- The same bound when the comparison maps are defined into the connected
component of each marked point of the ambient sequence. -/
theorem finset_componentLimit_volumes_le_liminf
    {ι : Type*} {X : PointedRiemannianSeq.{u, v, w} I} {φ : ℕ → ℕ}
    (p : ι → (i : ℕ) → (X.obj i).M) (L : ι → PointedRiemannianManifold.{u, v, w} I)
    [NeZero (Module.finrank ℝ E)] [∀ a, PreconnectedSpace (L a).M]
    (F : ∀ a, PointedRiemannianConvergenceMaps (X.repoint (p a)).connectedComponent (L a) φ)
    (C : ∀ a, MetricConvergenceData (F a))
    (hC : ∀ a i, (C a).domain i = CanonicalMetricCompactness.canonicalSourceData (F a) i)
    (hL : ∀ a, MetricComplete (L a))
    (hsep : ∀ a b, a ≠ b → Tendsto (fun i =>
      riemannianEDistOf (X.obj (φ i)).metric (p a (φ i)) (p b (φ i))) atTop (𝓝 ⊤))
    (s : Finset ι) :
    ∑ a ∈ s, (L a).totalVolume ≤ liminf (fun i => (X.obj (φ i)).totalVolume) atTop := by
  let U := fun a i => connectedComponentOpen (I := I) (p a i)
  have hp (a : ι) (i : ℕ) : p a i ∈ U a i := mem_connectedComponent
  let G := fun a => (F a).liftTargetOpen (S := X.repoint (p a)) (U a) (hp a)
  choose D hD using fun a => (F a).exists_canonical_metric_convergence_liftTargetOpen
    (X := X.repoint (p a)) (U a) (hp a) (C a) (hC a)
  exact finset_pointedLimit_volumes_le_liminf p L G D hD hL hsep s

/-- A positive lower volume per observer bounds the cardinality sharply.
The conclusion rules out infinitely many observers even when the indexing
type was allowed to be infinite from the start. -/
theorem finite_and_card_le_of_volume_budget {ι : Type*} (m : ι → ℝ≥0∞)
    {v B : ℝ} (hv : 0 < v) (hB : 0 ≤ B) (hm : ∀ a, ENNReal.ofReal v ≤ m a)
    (hbudget : ∀ s : Finset ι, ∑ a ∈ s, m a ≤ ENNReal.ofReal B) :
    Finite ι ∧ Nat.card ι ≤ ⌊B / v⌋₊ := by
  classical
  have hcard (s : Finset ι) : s.card ≤ ⌊B / v⌋₊ := by
    apply Nat.le_floor
    apply (le_div_iff₀ hv).2
    apply (ENNReal.ofReal_le_ofReal_iff hB).1
    calc ENNReal.ofReal ((s.card : ℝ) * v) = ∑ _ ∈ s, ENNReal.ofReal v := by
          simp [ENNReal.ofReal_mul, nsmul_eq_mul]
      _ ≤ ∑ a ∈ s, m a := Finset.sum_le_sum fun a _ => hm a
      _ ≤ _ := hbudget s
  have hfin : Finite ι := by
    by_contra! h
    let := h
    obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq ι (⌊B / v⌋₊ + 1)
    have := hcard s
    omega
  let := Fintype.ofFinite ι
  exact ⟨hfin, by simpa only [Finset.card_univ, Nat.card_eq_fintype_card] using hcard Finset.univ⟩

open PDE.RicciFlow.Surgery.Topology in
/-- On a three-manifold, multiplying the metric by four doubles lengths
and multiplies every volume, including the entire extended volume, by eight. -/
theorem PointedRiemannianManifold.volume_metric_times_four
    (Y : PointedRiemannianManifold.{u, 0, 0} ThreeModel) (K : Set Y.M) :
    riemannianVolumeMeasure ThreeModel Y.M (scaleMetric 4 (by norm_num) Y.metric) K =
      8 * riemannianVolumeMeasure ThreeModel Y.M Y.metric K := by
  rw [volume_scale_apply]
  norm_num [ThreeSpace]

end CheegerGromovCompactness

namespace PDE.RicciFlow.Surgery.Topology.ObservationTower

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact
variable {P : OrientedThreeStage.{u}} {g : P.Metric} (T : ObservationTower P g)
  {params : ℕ → CutoffParameters}
  (records : ∀ n i, GeometricCutoffRecord (T.history n) i (params n))
  {c : ℝ} (hc : 0 < c) (h₀ : InitialScalarBarrier g c) {t : ℕ → ℝ}
  (ht : ∀ i, 0 < t i) (hlate : Tendsto t atTop atTop)
  (x : ∀ i, ((T.observe (t i) (ht i).le).stage
    (Fin.last (T.observe (t i) (ht i).le).eventCount)).Carrier)
  {ι : Type*} (p : ι → (i : ℕ) → ((T.normalizedPointedSliceSeq t ht x).obj i).M)
  (L : ι → PointedRiemannianManifold.{u, 0, 0} ThreeModel)
  [∀ a, PreconnectedSpace (L a).M] {φ : ℕ → ℕ} (hφ : StrictMono φ)
  (F : ∀ a, PointedRiemannianConvergenceMaps
    ((T.normalizedPointedSliceSeq t ht x).repoint (p a)).connectedComponent (L a) φ)
  (C : ∀ a, MetricConvergenceData (F a))
  (hC : ∀ a i, (C a).domain i = CanonicalMetricCompactness.canonicalSourceData (F a) i)
  (hL : ∀ a, MetricComplete (L a))
  (hsep : ∀ a b, a ≠ b → Tendsto (fun i =>
    riemannianEDistOf ((T.normalizedPointedSliceSeq t ht x).obj (φ i)).metric
      (p a (φ i)) (p b (φ i))) atTop (𝓝 ⊤))

include records hc h₀ hlate hφ C hC hL hsep in
/-- Any finite set of pairwise escaping marked limits shares the single
limiting normalized volume of this flow. The cutoff records refer to the
actual events of its compatible surgery tower. -/
theorem finite_core_volume_budget (s : Finset ι) :
    ∑ a ∈ s, (L a).totalVolume ≤ ENNReal.ofReal (⨅ b : ℝ, T.normalizedVolumeCurve c b) := by
  let := (⟨by simp [ThreeSpace]⟩ : NeZero (Module.finrank ℝ ThreeSpace))
  have hlim := (T.tendsto_totalVolume_normalizedPointedSliceSeq hc h₀
    (fun b hb => T.observedCutoffRecords records b hb.le)
    (fun b hb => T.observed_cap_volume_bound records b hb.le) ht hlate x).comp hφ.tendsto_atTop
  exact (finset_componentLimit_volumes_le_liminf p L F C hC hL hsep s).trans_eq hlim.liminf_eq

include records hc h₀ hlate hφ C hC hL hsep in
/-- If every distinct extracted core has at least volume v in the chosen
curvature normalization, their number is at most the integer part of
W-infinity divided by v. Distinct isometric pieces are counted separately. -/
theorem finite_core_count {v : ℝ} (hv : 0 < v)
    (hmin : ∀ a, ENNReal.ofReal v ≤ (L a).totalVolume) :
    Finite ι ∧ Nat.card ι ≤ ⌊(⨅ b : ℝ, T.normalizedVolumeCurve c b) / v⌋₊ := by
  refine finite_and_card_le_of_volume_budget (fun a => (L a).totalVolume) hv
    (le_ciInf fun b => T.normalizedVolumeCurve_nonneg hc.le b) hmin ?_
  exact T.finite_core_volume_budget records hc h₀ ht hlate x p L hφ F C hC hL hsep

end PDE.RicciFlow.Surgery.Topology.ObservationTower
end DifferentialGeometry

end

/-! # Three observers in three compact components

A fixed Riemannian manifold with three components gives real positive finite
volumes for all three observers. The identity maps provide smooth pointed
convergence on their components. Their volumes exhaust the volume of the
single ambient manifold.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Manifold Topology ENNReal
namespace DifferentialGeometry.CheegerGromovCompactness

open DifferentialGeometry Integral.Measure Geometry.Riemannian.VolumeComparison

universe u v w
variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type w} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact
private local instance finiteCoreVolumeExamplesInstance1 (Y : PointedRiemannianManifold.{u, v, w} I) : MeasurableSpace Y.M :=
  borel Y.M
private local instance finiteCoreVolumeExamplesInstance2 (Y : PointedRiemannianManifold.{u, v, w} I) : BorelSpace Y.M := ⟨rfl⟩

omit [FiniteDimensional ℝ E] in
private theorem infinite_distance_of_different_components
    (Y : PointedRiemannianManifold.{u, v, w} I) {x y : Y.M} (hy : y ∉ connectedComponent x) :
    riemannianEDistOf Y.metric x y = ⊤ := by
  by_contra hd
  let d := riemannianEDistOf Y.metric x y
  have hnear : d < ENNReal.ofReal (d.toReal + 1) :=
    (ENNReal.lt_ofReal_iff_toReal_lt hd).2 (lt_add_one _)
  exact hy (Geometry.Metric.edistOf_ball_subset_connCompOpen Y.metric x _ hnear)

private theorem volume_of_component (Y : PointedRiemannianManifold.{u, v, w} I) (x : Y.M) :
    ((Y.repoint x).connectedComponent).totalVolume =
      riemannianVolumeMeasure I Y.M Y.metric (connectedComponent x) := by
  let U := connectedComponentOpen (I := I) x
  let : SigmaCompactSpace U := ((Y.repoint x).connectedComponent).sigmaCompact
  have h := PDE.RicciFlow.Perelman.KappaSolutions.riemannianVolumeMeasure_restrictOpen_apply
    Y.metric U (univ : Set U)
  have hset : (Subtype.val : U → Y.M) '' univ = connectedComponent x := by
    ext y
    constructor
    · rintro ⟨z, _, rfl⟩
      exact z.2
    · intro hy
      exact ⟨⟨y, hy⟩, mem_univ _, rfl⟩
  exact h.trans (congrArg (riemannianVolumeMeasure I Y.M Y.metric) hset)

/-- The constant sequence has three genuine pointed limits through identity
maps on the marked components. Their positive finite volumes add to the
entire ambient volume. The extended intrinsic distances are infinite. -/
theorem three_component_observers
    (Y : PointedRiemannianManifold.{u, v, w} I) [CompactSpace Y.M]
    [NeZero (Module.finrank ℝ E)]
    (p : Fin 3 → Y.M) (hdiff : ∀ a b, a ≠ b → p b ∉ connectedComponent (p a))
    (hcover : (⋃ a, connectedComponent (p a)) = univ) :
    let X := constantPointedRiemannianSeq Y
    let L := fun a => (Y.repoint (p a)).connectedComponent
    (∀ a b, a ≠ b → Tendsto (fun i : ℕ =>
      riemannianEDistOf (X.obj i).metric (p a) (p b)) atTop (𝓝 ⊤)) ∧
    (∀ a, ∃ (F : PointedRiemannianConvergenceMaps
        (X.repoint (fun _ => p a)).connectedComponent (L a) id) (C : MetricConvergenceData F),
      ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i) ∧
    (∀ a, 0 < (L a).totalVolume ∧ (L a).totalVolume < ⊤) ∧
    ∑ a, (L a).totalVolume = Y.totalVolume := by
  classical
  intro X L
  have hlim (a : Fin 3) :
      ∃ (F : PointedRiemannianConvergenceMaps
          (X.repoint (fun _ => p a)).connectedComponent (L a) id) (C : MetricConvergenceData F),
        ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i := by
    let F := constantPointedRiemannianCGMaps (L a)
    have h := constantPointedRiemannianCGMaps_canonicalConverges (L a)
    let C : MetricConvergenceData F :=
      { domain := fun k => canonicalMetricSourceData F k
        converges := by
          intro K hK r ε hε
          obtain ⟨N, hN⟩ := h.converges K hK r ε hε
          exact ⟨N, fun k hk => ⟨subset_univ K, hN k hk⟩⟩ }
    exact ⟨F, C, fun _ => rfl⟩
  let μ := riemannianVolumeMeasure I Y.M Y.metric
  have hpart : Pairwise (Function.onFun Disjoint fun a => connectedComponent (p a)) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    intro x hxa hxb
    exact hdiff a b hab (by rw [connectedComponent_eq hxa, ← connectedComponent_eq hxb]
                            exact mem_connectedComponent)
  have hwhole : μ univ < ⊤ :=
    (riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace Y.metric).measure_univ_lt_top
  have hsep (a b : Fin 3) (hab : a ≠ b) : Tendsto (fun i : ℕ =>
      riemannianEDistOf (X.obj i).metric (p a) (p b)) atTop (𝓝 ⊤) := by
    change Tendsto (fun _ : ℕ => riemannianEDistOf Y.metric (p a) (p b)) atTop (𝓝 ⊤)
    rw [infinite_distance_of_different_components Y (hdiff a b hab)]
    exact tendsto_const_nhds
  choose F C hC using hlim
  have hcomp (a : Fin 3) : MetricComplete (L a) := by
    apply MetricComplete.connectedComponent
    change MetricComplete Y
    unfold MetricComplete
    infer_instance
  let : ∀ a, PreconnectedSpace (L a).M :=
    fun a => ((Y.repoint (p a)).connectedComponent_connected).toPreconnectedSpace
  have hbound := finset_componentLimit_volumes_le_liminf (X := X) (fun a _ => p a)
    L F C hC hcomp hsep Finset.univ
  have hsum : ∑ a, (L a).totalVolume ≤ Y.totalVolume := by
    simpa only [X, id_eq, constantPointedRiemannianSeq, liminf_const] using hbound
  refine ⟨hsep, fun a => ⟨F a, C a, hC a⟩, ?_, ?_⟩
  · intro a
    have hle : (L a).totalVolume ≤ ∑ k, (L k).totalVolume :=
      Finset.single_le_sum (f := fun k => (L k).totalVolume)
        (fun _ _ => bot_le) (Finset.mem_univ a)
    exact ⟨(L a).totalVolume_pos, (hle.trans hsum).trans_lt hwhole⟩
  · change ∑ a, ((Y.repoint (p a)).connectedComponent).totalVolume = μ univ
    simp_rw [volume_of_component]
    have h := measure_biUnion_finset (μ := μ) (s := Finset.univ)
      (fun _ _ _ _ hab => hpart hab) (fun _ _ => isClosed_connectedComponent.measurableSet)
    simpa only [Finset.mem_univ, iUnion_true, hcover] using h.symm

namespace ThreeSphereComponents

open PDE.RicciFlow.Surgery.Topology

/-- Three copies separated in the topology, with one point on each. -/
abbrev Carrier := Sphere 3 ⊕ (Sphere 3 ⊕ Sphere 3)

private def pole : Sphere 3 :=
  ⟨EuclideanSpace.single 0 1, by
    rw [Metric.mem_sphere, dist_eq_norm, sub_zero, PiLp.norm_single]
    norm_num⟩

def mark : Fin 3 → Carrier := ![Sum.inl pole, Sum.inr (Sum.inl pole), Sum.inr (Sum.inr pole)]

private def componentNumber : Carrier → Fin 3 :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 2))

private theorem number_mark (a : Fin 3) : componentNumber (mark a) = a := by
  fin_cases a <;> rfl

private theorem marks_separated (a b : Fin 3) (hab : a ≠ b) :
    mark b ∉ connectedComponent (mark a) := by
  intro hba
  have hc : Continuous componentNumber :=
    continuous_const.sumElim (continuous_const.sumElim continuous_const)
  have h := (isPreconnected_connectedComponent.image _ hc.continuousOn).subsingleton
    (show componentNumber (mark a) ∈ componentNumber '' connectedComponent (mark a) from
      ⟨mark a, mem_connectedComponent, rfl⟩)
    (show componentNumber (mark b) ∈ componentNumber '' connectedComponent (mark a) from
      ⟨mark b, hba, rfl⟩)
  exact hab (by simpa only [number_mark] using h)

private theorem component_cover : (⋃ a, connectedComponent (mark a)) = univ := by
  let : PreconnectedSpace (Sphere 3) :=
    isPreconnected_iff_preconnectedSpace.mp (isPreconnected_sphere (by
      rw [← Module.finrank_eq_rank]; norm_num) _ _)
  have h (f : Sphere 3 → Carrier) (hf : Continuous f) (x : Sphere 3) :
      f x ∈ connectedComponent (f pole) :=
    (isPreconnected_range hf).subset_connectedComponent ⟨pole, rfl⟩ ⟨x, rfl⟩
  apply eq_univ_of_forall
  rintro (x | x | x)
  · exact mem_iUnion.mpr ⟨0, h Sum.inl continuous_inl x⟩
  · exact mem_iUnion.mpr ⟨1, h (Sum.inr ∘ Sum.inl) (continuous_inr.comp continuous_inl) x⟩
  · exact mem_iUnion.mpr ⟨2, h (Sum.inr ∘ Sum.inr) (continuous_inr.comp continuous_inr) x⟩

/-- Use any smooth Riemannian metric on the compact three-component manifold. -/
def space : PointedRiemannianManifold ThreeModel where
  M := Carrier
  basepoint := mark 0
  metric := (Geometry.nonempty_smoothRiemannianMetric_of_compact ThreeModel (M := Carrier)).some

/-- Actual three-dimensional observers, metric, comparison maps and volume
identity, with no geometric input left to choose. -/
theorem three_spheres_realize_budget :
    let X := constantPointedRiemannianSeq space
    let L := fun a => (space.repoint (mark a)).connectedComponent
    (∀ a b, a ≠ b → Tendsto (fun i : ℕ =>
      riemannianEDistOf (X.obj i).metric (mark a) (mark b)) atTop (𝓝 ⊤)) ∧
    (∀ a, ∃ (F : PointedRiemannianConvergenceMaps
        (X.repoint (fun _ => mark a)).connectedComponent (L a) id) (C : MetricConvergenceData F),
      ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i) ∧
    (∀ a, 0 < (L a).totalVolume ∧ (L a).totalVolume < ⊤) ∧
    ∑ a, (L a).totalVolume = space.totalVolume := by
  let := (⟨by simp [ThreeSpace]⟩ : NeZero (Module.finrank ℝ ThreeSpace))
  let : CompactSpace space.M := inferInstanceAs (CompactSpace Carrier)
  exact three_component_observers space mark marks_separated component_cover

end ThreeSphereComponents
end DifferentialGeometry.CheegerGromovCompactness

end

/-
DifferentialGeometry
Copyright 2026 The DifferentialGeometry contributors

The following portions are adapted from
https://github.com/qinz1yang/differential-geometry/tree/bafefb7ce5ce7e40417641d67e6e95727b7bba1f

Analysis/Integration/Measure/NormalizedHausdorffMeasure.lean
Geometry/Metric/Approximation/RiemannianHausdorffVolume.lean
Geometry/Flow/RicciFlow/LongTime/Ch12/EventVolumeHausdorff_S14.lean
Geometry/Flow/RicciFlow/LongTime/Ch12/EventVolumeTopology_S14.lean
Geometry/Flow/RicciFlow/LongTime/Ch12/EventVolumeCap_S14.lean
Geometry/Flow/RicciFlow/LongTime/Ch12/EventVolumeRecord_S14.lean
Geometry/Flow/RicciFlow/LongTime/Ch12/EventVolumeAssembly_S14.lean

The adaptations retain the volume-comparison declarations needed by the book,
use imports from the book's pinned geometry library, assign local instance
names suitable for this combined file, and adjust formatting/documentation.

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
