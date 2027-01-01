/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
The book contributors reserve all rights in the original book material.
The upstream cutoff proof material retains its included Apache License 2.0.
Authors: Ricci Flow Stacks Project contributors
-/
/-
Chapter 16. Lean 4.35.0-rc3, mathlib c55e6e78,
DifferentialGeometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
-/
-- Chapter 17. The actual Riemannian volume of each late cusp ball gives
-- a probability measure. Reading height in its geometric comparison chart
-- yields the exponential law on the limiting interval. The final sections
-- prove weak convergence and evaluate its inward half and its median.
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.CuspThickDistanceWindow_S26
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.CuspThickDistanceDist_S26
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.TruncationLevelDiam
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.CuspThickDistanceVolume_S26
import DifferentialGeometry.Analysis.Integration.Measure.ExponentialTail
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.OuterTransferVolume_S40
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SmoothBallVolumeContinuity
import DifferentialGeometry.Geometry.Comparison.OpenEmbeddingBallCapture
import DifferentialGeometry.Geometry.Metric.Distance.Finiteness
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall
import DifferentialGeometry.Geometry.Metric.IntrinsicInjectivityRadius
import DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed.ClosedBallImage
import DifferentialGeometry.Geometry.Metric.Pullback.ImmersionDistance
import Mathlib.Analysis.Convex.Contractible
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
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RegularSlice
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.A12Enhanced
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.EventVolumeAssembly_S14
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutoffRecordHistoryRestriction.BasicPortC11P
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import DifferentialGeometry.Geometry.Collapse.CurvatureScale
import DifferentialGeometry.Analysis.Calculus.UpperSupport.Monotonicity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic
import DifferentialGeometry.Analysis.ODE.AreaUpperBarrierOffCountableDV
import DifferentialGeometry.Geometry.Hyperbolic.CuspSlice
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspCurvatureCV.Horocycle
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspBoundaryBD.LengthTopWA
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspP1.ShortGeodesicScale
import DifferentialGeometry.Geometry.Metric.CurveSpeedCalculus
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspP1.P2AdapterImportedMorreyHC2
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspCurvatureCV.BoundaryFluxTop
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MorreyBarrierHbConfDV
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.WindowDataFluxST2
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspP1.RouteWGlueWA
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspP1.WindowComparisonWA
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.WindowDataRightST
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspP1.Ims05HC2ClosedIM6
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspP1.RetainedBandDataWA2
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspP1.MeridianTopAssemblyV6
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspP1.SurgeryTpwTopRangeWA2
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspP1.InteriorImmersionHC_KP
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspP1.CollarScalarNegHN
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LateCutGeometry
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspBoundaryBD.BallPullback
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.SingleTimeHLow_O81
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.External.MGLProofC12X
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.MetricCompleteness
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.WR.A09OfEnhancedC11M
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.LateCutAssemblyReal_S31
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.LateThinSide_O17
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.AmbientSliceThin_O17
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.LateCutFamilyOfCoresV3_S47
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.LateCutFamilyOfCoresV4_S59
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.LateCutFamilyOfCoresV5_S69
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.A09Final_S153
import DifferentialGeometry.Geometry.Hyperbolic.TruncationVolume
import DifferentialGeometry.Geometry.Metric.Pullback.Local
import DifferentialGeometry.Geometry.Metric.Comparison.CompactBilipschitz
import DifferentialGeometry.Geometry.Collapse.CurvatureRadiusPullback
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.CkErrNaturality_O19
import DifferentialGeometry.Geometry.Collapse.ScaleInvariance
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.OuterTransferFinal_S40
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.HLowAux_S114
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.OuterThinStatic_S35

section
section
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

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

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

private local instance (P : OrientedThreeStage.{u}) : MeasurableSpace P.Carrier := borel P.Carrier
private local instance (P : OrientedThreeStage.{u}) : BorelSpace P.Carrier := ⟨rfl⟩
private local instance (G : P.IncomingSlab a s) : SigmaCompactSpace G.terminalRegularOpen :=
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

section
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

private local instance (P : OrientedThreeStage.{u}) : MeasurableSpace P.Carrier := borel P.Carrier
private local instance (P : OrientedThreeStage.{u}) : BorelSpace P.Carrier := ⟨rfl⟩
private local instance {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s) :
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

section
/-! # The volume of the parabolically rescaled observed slice

A positive parabolic scale changes the full Riemannian volume by its
inverse half-dimension power. Measuring a whole slice requires no marked
point, so the same identification works when surgery has removed the last
component. The positive-time limit records the normalized volume using
the metric actually placed on the slice.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow
open Integral.Measure Geometry.Riemannian

section CompactMetric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The normalized volume is the full Riemannian volume in the actual
metric obtained by dividing by the positive age. -/
theorem volume_inverse_scale_eq_normalizedVolume (g : SmoothRiemannianMetric I M)
    {age : ℝ} (h : 0 < age) :
    (riemannianVolumeMeasure I M (scaleMetric age⁻¹ (inv_pos.mpr h) g) univ).toReal =
      normalizedVolume g age := by
  have hp : (Real.sqrt age⁻¹) ^ Module.finrank ℝ E =
      age ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_div_two_eq_sqrt _ (inv_nonneg.mpr h.le),
      ← Real.rpow_neg_eq_inv_rpow]
    congr 1
    ring
  rw [volume_scale_apply, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _), hp, normalizedVolume]

end CompactMetric

namespace Surgery.Topology.ObservationTower
universe u
variable {P : OrientedThreeStage.{u}} {g : P.Metric}

private local instance (P : OrientedThreeStage.{u}) : MeasurableSpace P.Carrier := borel P.Carrier
private local instance (P : OrientedThreeStage.{u}) : BorelSpace P.Carrier := ⟨rfl⟩

/-- The carrier observed at a positive time, including the post-surgery
stage when the observation horizon is an event. -/
abbrev positiveTimeStage (T : ObservationTower P g) (t : Ioi (0 : ℝ)) : OrientedThreeStage :=
  let H := T.observe t t.2.le
  H.stage (Fin.last H.eventCount)

/-- The flowing metric divided by the observation time. -/
def rescaledSliceMetric (T : ObservationTower P g) (t : Ioi (0 : ℝ)) :
    (T.positiveTimeStage t).Metric :=
  let H := T.observe t t.2.le
  scaleMetric (t : ℝ)⁻¹ (inv_pos.mpr t.2) (H.stageMetric (Fin.last H.eventCount) t)

/-- Volume of the entire observation in the metric divided by its positive
time, with no choice of a point in a possibly empty stage. -/
def rescaledSliceVolume (T : ObservationTower P g) (t : Ioi (0 : ℝ)) : ℝ :=
  (riemannianVolumeMeasure ThreeModel (T.positiveTimeStage t).Carrier (T.rescaledSliceMetric t)
    univ).toReal

/-- This is the unshifted normalized-volume curve on every positive observed
slice, including a post-surgery output and an empty carrier. -/
theorem rescaledSliceVolume_eq_curve (T : ObservationTower P g) (t : Ioi (0 : ℝ)) :
    T.rescaledSliceVolume t = T.normalizedVolumeCurve 0 t := by
  let H := T.observe t t.2.le
  let i := Fin.last H.eventCount
  rw [T.normalizedVolumeCurve_of_nonneg 0 t.2.le]
  simpa only [rescaledSliceVolume, rescaledSliceMetric, positiveTimeStage, normalizedVolumeAt, add_zero, H, i]
    using volume_inverse_scale_eq_normalizedVolume (H.stageMetric i t) t.2

/-- The actual volumes in the metrics divided by time converge to the
infimum of the shifted volume curve. -/
theorem tendsto_rescaledSliceVolume (T : ObservationTower P g) {c : ℝ} (hc : 0 < c)
    (h₀ : InitialScalarBarrier g c) {params : ℝ → CutoffParameters}
    (cutoff : ∀ b (hb : 0 < b), ∀ i, GeometricCutoffRecord (T.observe b hb.le) i (params b))
    (hcap : ∀ b (hb : 0 < b), (T.observe b hb.le).HasCompactCapVolumeBound) :
    Tendsto T.rescaledSliceVolume atTop (𝓝 (⨅ s : ℝ, T.normalizedVolumeCurve c s)) := by
  rw [show T.rescaledSliceVolume = fun t : Ioi (0 : ℝ) => T.normalizedVolumeCurve 0 t from
    funext T.rescaledSliceVolume_eq_curve]
  exact tendsto_comp_val_Ioi_atTop.mpr
    (T.tendsto_normalizedVolumeCurve_change_shift hc h₀ cutoff hcap 0)

/-- Every ball, at any center or radius, has at most the total volume of its
own rescaled slice. -/
theorem rescaled_ballVolume_le_total (T : ObservationTower P g) (t : Ioi (0 : ℝ))
    (x : (T.positiveTimeStage t).Carrier) (r : ℝ) :
    riemannianVolumeMeasure ThreeModel _ (T.rescaledSliceMetric t)
      (riemannianBallOf (T.rescaledSliceMetric t) x r) ≤ ENNReal.ofReal (T.rescaledSliceVolume t) := by
  let μ := riemannianVolumeMeasure ThreeModel (T.positiveTimeStage t).Carrier (T.rescaledSliceMetric t)
  let _ : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  change μ _ ≤ ENNReal.ofReal (μ univ).toReal
  rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact measure_mono (subset_univ _)

/-- If total rescaled volume tends to zero, the ratio volume/r³ is eventually
small at every center and every radius above a fixed positive lower bound.
There is just one time threshold for all those centers and radii. -/
theorem eventually_all_rescaled_balls_small (T : ObservationTower P g)
    (h : Tendsto T.rescaledSliceVolume atTop (𝓝 0)) {r₀ w : ℝ} (hr₀ : 0 < r₀) (hw : 0 < w) :
    ∀ᶠ t : Ioi (0 : ℝ) in atTop, ∀ (x : (T.positiveTimeStage t).Carrier) (r : ℝ), r₀ ≤ r →
      riemannianVolumeMeasure ThreeModel _ (T.rescaledSliceMetric t)
        (riemannianBallOf (T.rescaledSliceMetric t) x r) < ENNReal.ofReal (w * r ^ 3) := by
  have hsmall := h.eventually_lt_const (mul_pos hw (pow_pos hr₀ 3))
  filter_upwards [hsmall] with t ht
  intro x r hle
  have hr := hr₀.trans_le hle
  apply (T.rescaled_ballVolume_le_total t x r).trans_lt
  apply (ENNReal.ofReal_lt_ofReal_iff (mul_pos hw (pow_pos hr 3))).mpr
  exact ht.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₀.le hle 3) hw.le)

/-- A ball retaining a positive volume along a cofinal sequence of
observations forces at least the same lower bound for limiting total volume.
The marked points and radii may vary from observation to observation. -/
theorem le_rescaled_volume_limit_of_ball_lower (T : ObservationTower P g) {V v : ℝ}
    (h : Tendsto T.rescaledSliceVolume atTop (𝓝 V)) {α : Type*} {l : Filter α} [NeBot l]
    (times : α → Ioi (0 : ℝ)) (late : Tendsto times l atTop)
    (centers : ∀ i, (T.positiveTimeStage (times i)).Carrier) (radii : α → ℝ)
    (balls : ∀ᶠ i in l, v ≤ (riemannianVolumeMeasure ThreeModel _
      (T.rescaledSliceMetric (times i)) (riemannianBallOf (T.rescaledSliceMetric (times i))
        (centers i) (radii i))).toReal) : v ≤ V := by
  apply ge_of_tendsto (h.comp late)
  filter_upwards [balls] with i hi
  let μ := riemannianVolumeMeasure ThreeModel (T.positiveTimeStage (times i)).Carrier
    (T.rescaledSliceMetric (times i))
  let _ : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  exact hi.trans (ENNReal.toReal_mono (measure_ne_top μ univ) (measure_mono (subset_univ _)))

end Surgery.Topology.ObservationTower
end DifferentialGeometry.PDE.RicciFlow
end

section
set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology GC.LongTime

namespace RicciFlowStacksProject
universe u
variable {P : OrientedThreeStage.{u}} {g : P.Metric}

private local instance (P : OrientedThreeStage.{u}) : MeasurableSpace P.Carrier := borel P.Carrier
private local instance (P : OrientedThreeStage.{u}) : BorelSpace P.Carrier := ⟨rfl⟩

/-- The volume in the metric actually used to take pointed limits and place
the truncations on a native regular surgery slice. -/
def regularSliceRescaledVolume {T : ObservationTower P g} (s : RegularSlice T) : ℝ :=
  (riemannianVolumeMeasure ThreeModel s.stage.Carrier s.normalizedMetric univ).toReal

/-- A regular slice and the observation ending at its time give exactly the
same scaled metric and hence exactly the same Riemannian volume measure. -/
theorem regularSliceRescaledVolume_eq_observed {T : ObservationTower P g} (s : RegularSlice T) :
    regularSliceRescaledVolume s = T.rescaledSliceVolume ⟨s.time, s.positive⟩ := rfl

/-- Sampling along any cofinal family of regular times preserves the
limiting volume, in precisely the normalized metrics of the late slices. -/
theorem tendsto_regular_slice_volumes_of_rescaled {T : ObservationTower P g} {V : ℝ}
    (h : Tendsto T.rescaledSliceVolume atTop (𝓝 V))
    {α : Type*} {l : Filter α} (slices : α → RegularSlice T)
    (late : Tendsto (fun i => (slices i).time) l atTop) :
    Tendsto (fun i => regularSliceRescaledVolume (slices i)) l (𝓝 V) := by
  let clock : α → Ioi (0 : ℝ) := fun i => ⟨(slices i).time, (slices i).positive⟩
  have hclock : Tendsto clock l atTop := tendsto_Ioi_atTop.mpr late
  simp_rw [regularSliceRescaledVolume_eq_observed]
  exact h.comp hclock

/-- At each point whose finite curvature radius is bounded below by the
same positive scale, the late slice satisfies the native volume-collapse
inequality. The time threshold is uniform in the marked point. -/
theorem eventually_collapsed_where_curvatureRadius_ge (T : ObservationTower P g)
    (h : Tendsto T.rescaledSliceVolume atTop (𝓝 0)) {a w : ℝ} (ha : 0 < a) (hw : 0 < w) :
    ∀ᶠ t : Ioi (0 : ℝ) in atTop, ∀ (x : (T.positiveTimeStage t).Carrier),
      ENNReal.ofReal a ≤ curvatureRadius (T.rescaledSliceMetric t) x →
        volumeCollapsedAtCurvatureScale (T.rescaledSliceMetric t) w x := by
  filter_upwards [T.eventually_all_rescaled_balls_small h ha hw] with t hsmall
  intro x hscale r hr hR
  rw [hR] at hscale
  exact (hsmall x r ((ENNReal.ofReal_le_ofReal_iff hr.le).1 hscale)).le

end RicciFlowStacksProject

end

/-! # The enhanced surgery flow has volume-controlled caps

Lean 4.35.0-rc3 and DifferentialGeometry revision
`bafefb7ce5ce7e40417641d67e6e95727b7bba1f`.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open GC.LongTime
universe u

namespace RicciFlowStacksProject

private local instance {P : OrientedThreeStage.{u}} {a t : ℝ} (G : P.IncomingSlab a t) :
    SigmaCompactSpace G.terminalRegularOpen :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen ThreeModel G.terminalRegularOpen.isOpen)

/-- The whole outgoing slice is bounded by a compact part of the incoming
terminal regular region, separately for every event of the observation. -/
def compactCapVolume (H : ObservedHistory.{u}) : Prop :=
  ∀ i : Fin H.eventCount, ∃ K : Set (H.event i).incoming.terminalRegularOpen, IsCompact K ∧
    riemannianVolumeMeasure ThreeModel (H.stage i.succ).Carrier (H.event i).outputMetric univ ≤
      riemannianVolumeMeasure ThreeModel (H.event i).incoming.terminalRegularOpen
        (H.event i).terminal.metric K

/-- At every real horizon the restricted history has the same fitted
caps as its integer parent. The horizon may itself be a surgery time. -/
def observedCutoffsOfAnalyticProfile {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : GC.Interface.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (b : ℝ) (hb : 0 ≤ b) :
    ∀ i, GeometricCutoffRecord (F.observation.observe b hb) i Hp.parameters := by
  let r : Icc (0 : ℝ) (F.tower.history ⌈b⌉₊).horizon :=
    ⟨b, hb, by rw [F.tower.horizon_eq]; exact Nat.le_ceil b⟩
  exact (F.tower.history ⌈b⌉₊).restrictRecords r (Hp.records ⌈b⌉₊)

/-- The analytic surgery profile supplies the compact comparison for the
very same flow at all events of every real-time observation. -/
theorem compactCapVolume_of_analyticProfile {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : GC.Interface.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (b : ℝ) (hb : 0 ≤ b) : compactCapVolume (F.observation.observe b hb) :=
  fun i => Ch12.event_volume_le_compact_S14 (observedCutoffsOfAnalyticProfile Hp b hb i)

/-- At time zero, the scalar bound of the profile is the initial scalar
bound on the given metric, through the tower's initial isometry. -/
theorem initialScalarBarrier_of_analyticProfile {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : GC.Interface.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ) :
    InitialScalarBarrier g Hp.scalarShift := by
  let H := F.observation.observe 0 le_rfl
  let bound (t : Ici (0 : ℝ)) : Prop :=
    let J := F.observation.observe t t.2
    ∀ y : (J.stage (Fin.last J.eventCount)).Carrier,
      -3 / (2 * Hp.scalarShift) ≤
        Geometry.Curvature.metricScalarAt (J.stageMetric (Fin.last J.eventCount) t) y
  let z : Ici (0 : ℝ) := ⟨max 0 0, le_max_right (0 : ℝ) 0⟩
  have hzero : z = ⟨0, show (0 : ℝ) ≤ 0 from le_rfl⟩ := Subtype.ext (max_self (0 : ℝ))
  have hz : bound z := by
    simpa only [zero_add, bound, z, postStage, postMetric] using Hp.scalar_lower 0 le_rfl
  have hl : bound ⟨0, show (0 : ℝ) ≤ 0 from le_rfl⟩ := hzero ▸ hz
  change ∀ y : (H.stage (Fin.last H.eventCount)).Carrier,
    -3 / (2 * Hp.scalarShift) ≤
      Geometry.Curvature.metricScalarAt (H.stageMetric (Fin.last H.eventCount) 0) y at hl
  have hlast : Fin.last H.eventCount = 0 := by
    apply Fin.ext
    exact H.eventCount_eq_zero_of_horizon_zero rfl
  rw [hlast] at hl
  have hmetric : H.stageMetric 0 0 = H.initialMetric 0 := by
    simpa only [H.time_zero] using H.stageMetric_initial 0
  rw [hmetric] at hl
  let d := F.observation.observeInitial 0 le_rfl
  intro x
  exact (hl (d.map x)).trans_eq (d.metricScalarAt_map x)

/-- The profile bounds the volume at every pair of times, with the same
shift as its scalar lower bound. In the parabolically rescaled metrics the
unshifted volumes approach the infimum of this monotone curve. -/
theorem normalizedVolume_of_analyticProfile {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : GC.Interface.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ) :
    Antitone (F.observation.normalizedVolumeCurve Hp.scalarShift) ∧
      Tendsto (F.observation.normalizedVolumeCurve 0) atTop
        (𝓝 (⨅ t : ℝ, F.observation.normalizedVolumeCurve Hp.scalarShift t)) := by
  let T := F.observation
  have records (b : ℝ) (hb : 0 < b) :
      ∀ i, GeometricCutoffRecord (T.observe b hb.le) i Hp.parameters :=
    observedCutoffsOfAnalyticProfile Hp b hb.le
  have hcap (b : ℝ) (hb : 0 < b) : (T.observe b hb.le).HasCompactCapVolumeBound :=
    compactCapVolume_of_analyticProfile Hp b hb.le
  have h₀ := initialScalarBarrier_of_analyticProfile Hp
  exact ⟨T.normalizedVolumeCurve_antitone Hp.scalarShift_pos h₀ records hcap,
    T.tendsto_normalizedVolumeCurve_change_shift Hp.scalarShift_pos h₀ records hcap 0⟩

/-- The limiting volume measured on the entire post-surgery slice in the
actual metric divided by time, including an empty output carrier. -/
theorem rescaledSliceVolumes_of_analyticProfile {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : GC.Interface.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ) :
    Tendsto F.observation.rescaledSliceVolume atTop
      (𝓝 (⨅ s : ℝ, F.observation.normalizedVolumeCurve Hp.scalarShift s)) := by
  apply F.observation.tendsto_rescaledSliceVolume Hp.scalarShift_pos
    (initialScalarBarrier_of_analyticProfile Hp)
    (params := fun _ => Hp.parameters)
  · intro b hb
    exact observedCutoffsOfAnalyticProfile Hp b hb.le
  · intro b hb
    exact compactCapVolume_of_analyticProfile Hp b hb.le

/-- The same volumes measured with the native regular metrics used for
pointed limits and for placing the hyperbolic truncations. -/
theorem tendsto_late_regular_slice_volumes {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : GC.Interface.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    {α : Type*} {l : Filter α} (slices : α → RegularSlice F.observation)
    (late : Tendsto (fun i => (slices i).time) l atTop) :
    Tendsto (fun i => regularSliceRescaledVolume (slices i)) l
      (𝓝 (⨅ t : ℝ, F.observation.normalizedVolumeCurve Hp.scalarShift t)) := by
  exact tendsto_regular_slice_volumes_of_rescaled (rescaledSliceVolumes_of_analyticProfile Hp)
    slices late

/-- A zero limiting volume on the chosen flow forces uniform collapse at
each finite curvature radius bounded below by a common positive scale. -/
theorem zero_limit_forces_collapse_above_scale {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : GC.Interface.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (hzero : (⨅ s : ℝ, F.observation.normalizedVolumeCurve Hp.scalarShift s) = 0)
    {a w : ℝ} (ha : 0 < a) (hw : 0 < w) :
    ∀ᶠ t : Ioi (0 : ℝ) in atTop, ∀ (x : (F.observation.positiveTimeStage t).Carrier),
      ENNReal.ofReal a ≤ Geometry.Collapse.curvatureRadius (F.observation.rescaledSliceMetric t) x →
      Geometry.Collapse.volumeCollapsedAtCurvatureScale (F.observation.rescaledSliceMetric t) w x := by
  have h := rescaledSliceVolumes_of_analyticProfile Hp
  rw [hzero] at h
  exact eventually_collapsed_where_curvatureRadius_ge F.observation h ha hw

/-- For every initial closed oriented three-dimensional stage and metric,
there is a single global flow of decaying surgery accuracy whose fitted
caps have the compact volume comparison and whose normalized volumes
converge at infinity. -/
theorem exists_enhanced_surgery_with_cap_volume (P : OrientedThreeStage.{u}) (g : P.Metric) :
    ∃ (δ : ℝ → ℝ) (F : GC.Interface.RawSurgery P g) (E : Ch11.EnhancedSurgeryProfileFull_C11F F δ),
      AntitoneOn δ (Ici 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧
      (∀ b (hb : 0 ≤ b), compactCapVolume (F.observation.observe b hb)) ∧
        let c := E.toAnalyticSurgeryProfile.scalarShift
        Antitone (F.observation.normalizedVolumeCurve c) ∧
          Tendsto F.observation.rescaledSliceVolume atTop
            (𝓝 (⨅ t : ℝ, F.observation.normalizedVolumeCurve c t)) := by
  obtain ⟨δ, F, hδ, hdecay, ⟨E⟩⟩ := exists_surgery_with_decaying_accuracy_enhanced P g
  exact ⟨δ, F, E, hδ, hdecay, compactCapVolume_of_analyticProfile E.toAnalyticSurgeryProfile,
    (normalizedVolume_of_analyticProfile E.toAnalyticSurgeryProfile).1,
    rescaledSliceVolumes_of_analyticProfile E.toAnalyticSurgeryProfile⟩

end RicciFlowStacksProject
end

section
/-!
# The finite time available to a persistent compressing disk

The area upper support comes from moving a minimizing disk with a prescribed
boundary. Here `D` is the part of the Gauss–Bonnet term left after both boundary
errors have been paid. This argument needs no differentiability of the least area.
-/

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped Topology

namespace RicciFlow.Geometrization.HamiltonCuspDisk

/-- Integrating factor and primitive for `A' ≤ 3 A / (4(t+c)) − D`. -/
def compensatedArea (c D : ℝ) (A : ℝ → ℝ) (t : ℝ) : ℝ :=
  (t + c) ^ (-(3 / 4) : ℝ) * A t + 4 * D * (t + c) ^ (1 / 4 : ℝ)

/-- The derivative of the compensated area of a differentiable comparison disk. -/
theorem hasDerivAt_compensatedArea {c D t : ℝ} {B : ℝ → ℝ} {v : ℝ}
    (ht : 0 < t + c) (hB : HasDerivAt B v t) :
    HasDerivAt (compensatedArea c D B)
      ((t + c) ^ (-(3 / 4) : ℝ) * (v - 3 * B t / (4 * (t + c)) + D)) t := by
  have htime : HasDerivAt (fun s : ℝ => s + c) 1 t := (hasDerivAt_id t).add_const c
  have hpow (p : ℝ) : HasDerivAt (fun s : ℝ => (s + c) ^ p)
      (p * (t + c) ^ (p - 1)) t := by
    simpa only [Function.comp_def, mul_one] using
      (Real.hasDerivAt_rpow_const (p := p) (Or.inl ht.ne')).comp t htime
  change HasDerivAt (fun s : ℝ => (s + c) ^ (-(3 / 4) : ℝ) * B s +
    4 * D * (s + c) ^ (1 / 4 : ℝ)) _ t
  apply (((hpow (-(3 / 4))).mul hB).add ((hpow (1 / 4)).const_mul (4 * D))).congr_deriv
  rw [Real.rpow_sub ht, Real.rpow_one, show (1 / 4 - 1 : ℝ) = -(3 / 4) by norm_num]
  rw [div_mul_eq_div_div]
  ring

/-- A touching disk supplies a touching upper support after the integrating factor. -/
theorem compensatedArea_upper_support {c D t : ℝ} {A B : ℝ → ℝ} {v : ℝ}
    (ht : 0 < t + c) (hcontact : B t = A t) (hmajor : A ≤ᶠ[𝓝[>] t] B)
    (hd : HasDerivAt B v t) (hrate : v ≤ 3 * A t / (4 * (t + c)) - D) :
    ∃ φ : ℝ → ℝ, ∃ d : ℝ, φ t = compensatedArea c D A t ∧
      compensatedArea c D A ≤ᶠ[𝓝[>] t] φ ∧ HasDerivAt φ d t ∧ d ≤ 0 := by
  refine ⟨compensatedArea c D B, _, by simp only [compensatedArea, hcontact],
    ?_, hasDerivAt_compensatedArea ht hd, ?_⟩
  · filter_upwards [hmajor, self_mem_nhdsWithin] with s hs hts
    have hp : 0 < s + c := by linarith [show t < s from hts]
    exact add_le_add (mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hp.le _)) le_rfl
  · exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg ht.le _)
      (by rw [hcontact]; linarith)

/-- On a continuous window the infimum of disk areas obeys the exact integrated
inequality as soon as touching competitors obey the first variation bound. -/
theorem compensatedArea_antitone {c D T H : ℝ} {A : ℝ → ℝ} (hT : 0 < T + c)
    (hc : ContinuousOn A (Icc T H))
    (hs : ∀ t ∈ Ioo T H, ∃ (B : ℝ → ℝ) (v : ℝ), B t = A t ∧
      A ≤ᶠ[𝓝[>] t] B ∧ HasDerivAt B v t ∧ v ≤ 3 * A t / (4 * (t + c)) - D) :
    AntitoneOn (compensatedArea c D A) (Icc T H) := by
  have hpow (p : ℝ) : ContinuousOn (fun t : ℝ => (t + c) ^ p) (Icc T H) := by
    apply (continuous_id.add continuous_const).continuousOn.rpow_const
    exact fun t ht => Or.inl (show t + c ≠ 0 by linarith [ht.1])
  apply DifferentialGeometry.antitoneOn_of_deriv_upper_support_le_pos
    (((hpow _).mul hc).add (continuousOn_const.mul (hpow _)))
  intro t ht ε hε
  obtain ⟨B, v, he, hm, hd, hv⟩ := hs t ht
  obtain ⟨φ, d, heq, hmajor, hder, hsign⟩ :=
    compensatedArea_upper_support (by linarith [ht.1]) he hm hd hv
  exact ⟨φ, d, heq, hmajor, hder.hasDerivWithinAt, hsign.trans hε.le⟩

/-- A nonnegative area at the later time gives an explicit upper bound on that
time. This also applies after patching smooth windows across surgeries. -/
theorem disk_time_bound {c D T H : ℝ} {A : ℝ → ℝ} (hT : 0 < T + c) (hTH : T ≤ H)
    (hD : 0 < D) (hA : 0 ≤ A H)
    (hbound : compensatedArea c D A H ≤ compensatedArea c D A T) :
    H + c ≤ ((T + c) ^ (1 / 4 : ℝ) +
      ((T + c) ^ (-(3 / 4) : ℝ) * A T) / (4 * D)) ^ (4 : ℕ) := by
  have hH : 0 < H + c := by linarith
  have hx := mul_nonneg (Real.rpow_nonneg hH.le (-(3 / 4) : ℝ)) hA
  change _ + 4 * D * (H + c) ^ (1 / 4 : ℝ) ≤ _ + 4 * D * (T + c) ^ (1 / 4 : ℝ) at hbound
  have hroot : (H + c) ^ (1 / 4 : ℝ) ≤ (T + c) ^ (1 / 4 : ℝ) +
      ((T + c) ^ (-(3 / 4) : ℝ) * A T) / (4 * D) := by
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    linarith
  have hfour := pow_le_pow_left₀ (Real.rpow_nonneg hH.le _) hroot 4
  have heval : ((H + c) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = H + c := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hH.le]
    norm_num
  rwa [heval] at hfour

/-- Equality in the scalar comparison up to a chosen terminal time `H`. This
scalar example calibrates the deadline independently of the geometry of a disk. -/
def equalityArea (c D H t : ℝ) : ℝ :=
  4 * D * (t + c) ^ (3 / 4 : ℝ) * ((H + c) ^ (1 / 4 : ℝ) - (t + c) ^ (1 / 4 : ℝ))

theorem compensated_equalityArea {c D H t : ℝ} (ht : 0 < t + c) :
    compensatedArea c D (equalityArea c D H) t = 4 * D * (H + c) ^ (1 / 4 : ℝ) := by
  have hp := Real.rpow_pos_of_pos ht (3 / 4 : ℝ)
  simp only [compensatedArea, equalityArea, Real.rpow_neg ht.le]
  field_simp [hp.ne']
  ring

theorem hasDerivAt_equalityArea {c D H t : ℝ} (ht : 0 < t + c) :
    HasDerivAt (equalityArea c D H) (3 * equalityArea c D H t / (4 * (t + c)) - D) t := by
  have hd : DifferentiableAt ℝ (equalityArea c D H) t := by
    have hpow (p : ℝ) : DifferentiableAt ℝ (fun z : ℝ => (z + c) ^ p) t :=
      (differentiableAt_id.add_const c).rpow_const (Or.inl ht.ne')
    exact ((differentiableAt_const _).mul (hpow _)).mul ((differentiableAt_const _).sub (hpow _))
  have hc := hasDerivAt_compensatedArea (D := D) ht hd.hasDerivAt
  have he : compensatedArea c D (equalityArea c D H) =ᶠ[𝓝 t]
      fun _ => 4 * D * (H + c) ^ (1 / 4 : ℝ) := by
    filter_upwards [eventually_gt_nhds (show -c < t by linarith)] with s hs
    exact compensated_equalityArea (by linarith)
  have hzero := (hc.congr_of_eventuallyEq he.symm).unique (hasDerivAt_const t _)
  have hbracket := (mul_eq_zero.mp hzero).resolve_left (Real.rpow_pos_of_pos ht _).ne'
  exact hd.hasDerivAt.congr_deriv (by linarith)

theorem equalityArea_positive_until {c D H t : ℝ} (hD : 0 < D) (ht : 0 < t + c) (htH : t < H) :
    0 < equalityArea c D H t ∧ equalityArea c D H H = 0 := by
  refine ⟨?_, by simp [equalityArea]⟩
  have hdiff := sub_pos.mpr (Real.rpow_lt_rpow ht.le (by linarith : t + c < H + c)
    (by norm_num : 0 < (1 / 4 : ℝ)))
  exact mul_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos ht _)) hdiff

end RicciFlow.Geometrization.HamiltonCuspDisk

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped Topology

namespace RicciFlow.Geometrization.HamiltonCuspDisk

/-- The exact integrating factor also works through countably many exceptional
times. The one-sided inputs allow a downward jump at surgery. All hypotheses
refer only to the specified finite interval. -/
theorem compensatedArea_le_of_surgery_comparisons
    {A : ℝ → ℝ} {T H c D : ℝ} {E : Set ℝ} (hE : E.Countable) (hT : 0 < T + c) (hTH : T ≤ H)
    (hleft : ∀ t ∈ Ioc T H, ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝[<] t, A t ≤ Real.exp ε * A s)
    (hright : ∀ t ∈ Ico T H ∩ E, ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝[>] t, A s ≤ Real.exp ε * A t)
    (hsupp : ∀ t ∈ Ico T H \ E, ∃ (B : ℝ → ℝ) (v : ℝ), B t = A t ∧
      A ≤ᶠ[𝓝[>] t] B ∧ HasDerivAt B v t ∧ v ≤ 3 * A t / (4 * (t + c)) - D) :
    compensatedArea c D A H ≤ compensatedArea c D A T := by
  let F := compensatedArea c D A
  let f : ℝ → ℝ := fun t => F (min t H)
  have hF (t : ℝ) (ht : T ≤ t) (b : ℝ) : ContinuousAt (compensatedArea c D (fun _ => b)) t :=
    (hasDerivAt_compensatedArea (by linarith : 0 < t + c) (hasDerivAt_const t b)).continuousAt
  have hl (t : ℝ) (ht : t ∈ Ioc T H) (η : ℝ) (hη : 0 < η) :
      ∀ᶠ s in 𝓝[<] t, F t ≤ F s + η := by
    have lim : ContinuousAt (fun ε : ℝ => compensatedArea c D
        (fun _ => Real.exp (-ε) * A t) t) 0 := by unfold compensatedArea; fun_prop
    have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, F t - η < compensatedArea c D
        (fun _ => Real.exp (-ε) * A t) t := lim.continuousWithinAt.tendsto.eventually_const_lt
      (by simpa only [F, compensatedArea, neg_zero, Real.exp_zero, one_mul] using sub_lt_self (F t) hη)
    have hp : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
    obtain ⟨ε, hε, he'⟩ := (hp.and he).exists
    have hz := (hF t ht.1.le (Real.exp (-ε) * A t)).continuousWithinAt
      (s := Iio t) |>.tendsto.eventually_const_lt he'
    filter_upwards [hz, hleft t ht ε hε, Ioo_mem_nhdsLT ht.1] with s hs hAs hst
    have hsA : Real.exp (-ε) * A t ≤ A s := by
      rw [Real.exp_neg, ← div_eq_inv_mul, div_le_iff₀ (Real.exp_pos _)]
      simpa only [mul_comm (Real.exp ε)] using hAs
    have hb : compensatedArea c D (fun _ => Real.exp (-ε) * A t) s ≤ F s :=
      add_le_add (mul_le_mul_of_nonneg_left hsA
        (Real.rpow_nonneg (by linarith [hst.1] : 0 ≤ s + c) _)) le_rfl
    linarith
  have hr (t : ℝ) (ht : t ∈ Ico T H ∩ E) (η : ℝ) (hη : 0 < η) :
      ∀ᶠ s in 𝓝[>] t, F s ≤ F t + η := by
    have lim : ContinuousAt (fun ε : ℝ => compensatedArea c D
        (fun _ => Real.exp ε * A t) t) 0 := by unfold compensatedArea; fun_prop
    have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, compensatedArea c D (fun _ => Real.exp ε * A t) t < F t + η :=
      lim.continuousWithinAt.tendsto.eventually_lt_const
        (by simpa only [F, compensatedArea, Real.exp_zero, one_mul] using lt_add_of_pos_right (F t) hη)
    have hp : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
    obtain ⟨ε, hε, he'⟩ := (hp.and he).exists
    have hz := (hF t ht.1.1 (Real.exp ε * A t)).continuousWithinAt
      (s := Ioi t) |>.tendsto.eventually_lt_const he'
    filter_upwards [hz, hright t ht ε hε, self_mem_nhdsWithin] with s hs hAs hst
    have hb : F s ≤ compensatedArea c D (fun _ => Real.exp ε * A t) s :=
      add_le_add (mul_le_mul_of_nonneg_left hAs
        (Real.rpow_nonneg (by linarith [ht.1.1, show t < s from hst] : 0 ≤ s + c) _)) le_rfl
    exact hb.trans hs.le
  have result : f H ≤ f T := by
    apply DifferentialGeometry.Analysis.le_initial_of_left_lsc_off_countable_DV hE (a := T) _ _ _ H hTH
    · intro t htT _ η hη
      by_cases htH : t ≤ H
      · obtain ⟨p, hp, hsp⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (hl t ⟨htT, htH⟩ η hη)
        refine ⟨t - p, sub_pos.mpr hp, fun s _ hps hst _ => ?_⟩
        have h := hsp ⟨by linarith, hst⟩
        change F t ≤ F s + η at h
        simpa only [f, min_eq_left htH, min_eq_left (hst.le.trans htH)] using h
      · refine ⟨t - H, by linarith, fun s _ hs _ _ => ?_⟩
        have hsH : H ≤ s := by linarith
        simp only [f, min_eq_right (by linarith : H ≤ t), min_eq_right hsH]
        linarith
    · intro t htE htT η hη
      by_cases htH : t < H
      · obtain ⟨p, hp, hsp⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hr t ⟨⟨htT, htH⟩, htE⟩ η hη)
        refine ⟨min p H - t, sub_pos.mpr (lt_min hp htH), fun s hts hs => ?_⟩
        have hsm : s < min p H := by linarith
        have h := hsp ⟨hts, hsm.trans_le (min_le_left _ _)⟩
        change F s ≤ F t + η at h
        simpa only [f, min_eq_left htH.le, min_eq_left (hsm.le.trans (min_le_right _ _))] using h
      · refine ⟨1, one_pos, fun s hts _ => ?_⟩
        simp only [f, min_eq_right (le_of_not_gt htH), min_eq_right ((le_of_not_gt htH).trans hts.le)]
        linarith
    · intro t htT htE
      by_cases htH : t < H
      · obtain ⟨B, v, he, hm, hd, hv⟩ := hsupp t ⟨⟨htT, htH⟩, htE⟩
        obtain ⟨φ, d, he', hm', hd', hv'⟩ :=
          compensatedArea_upper_support (by linarith : 0 < t + c) he hm hd hv
        refine ⟨φ, d, by simpa only [f, F, min_eq_left htH.le] using he', ?_, hd', hv'⟩
        filter_upwards [hm', Ioo_mem_nhdsGT htH] with s hs hsH
        simpa only [f, F, min_eq_left hsH.2.le] using hs
      · refine ⟨fun _ => F H, 0, by simp [f, min_eq_right (le_of_not_gt htH)], ?_,
          hasDerivAt_const t _, le_rfl⟩
        filter_upwards [self_mem_nhdsWithin] with s hs
        simp only [f, min_eq_right ((le_of_not_gt htH).trans (show t < s from hs).le), le_refl]
  simpa only [f, F, min_self, min_eq_left hTH] using result

end RicciFlow.Geometrization.HamiltonCuspDisk

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Bundle Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Hyperbolic GC.Endpoint
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open scoped ContDiff Manifold Topology ENNReal

namespace RicciFlow.Geometrization.HamiltonCuspDisk

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section Length
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace V] {I : ModelWithCorners ℝ E V}
  {X : Type*} [TopologicalSpace X] [ChartedSpace V X] [IsManifold I ∞ X]

/-- Mathlib's path length with the tangent norms supplied by the indicated
Riemannian metric, including on a manifold with boundary. -/
def metricPathELength (g : SmoothRiemannianMetric I X) (γ : ℝ → X) (a b : ℝ) : ℝ≥0∞ :=
  letI : RiemannianBundle (fun x : X => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  Manifold.pathELength I γ a b

theorem metricPathELength_eq_lintegral (g : SmoothRiemannianMetric I X) (γ : ℝ → X) (a b : ℝ) :
    metricPathELength g γ a b = ∫⁻ t in Icc a b, ENNReal.ofReal (Real.sqrt
      (g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) (mfderiv 𝓘(ℝ, ℝ) I γ t 1))) := by
  let : RiemannianBundle (fun x : X => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  rw [metricPathELength, pathELength_eq_lintegral_mfderiv_Icc]
  apply lintegral_congr
  intro t
  rw [← ofReal_norm, norm_eq_sqrt_real_inner]
  rfl

/-- A smooth curve on a compact time interval has finite metric length. -/
theorem metricPathELength_ne_top (g : SmoothRiemannianMetric I X) {γ : ℝ → X}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (a b : ℝ) : metricPathELength g γ a b ≠ (⊤ : ℝ≥0∞) := by
  let speed (t : ℝ) := Real.sqrt (g.inner (γ t)
    (mfderiv 𝓘(ℝ, ℝ) I γ t 1) (mfderiv 𝓘(ℝ, ℝ) I γ t 1))
  have hc : Continuous speed := (GC.LongTime.CuspP1.continuous_speed_CPA g γ _
    (GC.LongTime.CuspP1.continuous_velocity_CPA γ hγ)).sqrt
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := a) (b := b)).bddAbove_image hc.continuousOn
  rw [metricPathELength_eq_lintegral]
  apply ne_top_of_le_ne_top (b := ENNReal.ofReal B * volume (Icc a b))
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_Icc_lt_top.ne
  · calc
      _ ≤ ∫⁻ _ in Icc a b, ENNReal.ofReal B := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact ENNReal.ofReal_le_ofReal (hB ⟨t, ht, rfl⟩)
      _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ]

end Length

/-- The *same* smooth curve at two horospherical depths. No change in slope,
choice of coordinates on the torus, or reparametrization is required. -/
theorem cusp_slice_length (H : HyperbolicCusp) (r : EuclideanHalfSpace 1)
    {γ : ℝ → Torus} (hγ : ContMDiff 𝓘(ℝ, ℝ) torusModel ∞ γ) (a b : ℝ) :
    metricPathELength H.metric ((cuspSlice r) ∘ γ) a b =
      ENNReal.ofReal (Real.exp (-(r.val 0) / 2)) * metricPathELength H.torusMetric γ a b := by
  rw [metricPathELength_eq_lintegral, metricPathELength_eq_lintegral, ← lintegral_const_mul' _ _
    ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro t
  have hchain := mfderiv_comp t ((cuspSlice_contMDiff r).mdifferentiable (by simp) (γ t))
    (hγ.mdifferentiable (by simp) t)
  simp only [Function.comp_apply, hchain, ContinuousLinearMap.comp_apply, H.cuspSlice_inner]
  rw [Real.sqrt_mul (Real.exp_pos _).le, ← Real.exp_half, ENNReal.ofReal_mul (Real.exp_pos _).le]

/-- Every sufficiently deep copy of the fixed curve is shorter than the chosen
positive length. The initial length is finite because the curve is smooth. -/
theorem eventually_cusp_slice_length_lt (H : HyperbolicCusp) {γ : ℝ → Torus}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) torusModel ∞ γ) (a b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∃ hR : 0 ≤ R, ∀ (r : ℝ) (hr : R ≤ r),
      metricPathELength H.metric ((cuspSlice (halfPoint r (hR.trans hr))) ∘ γ) a b < ENNReal.ofReal ε := by
  let L := (metricPathELength H.torusMetric γ a b).toReal
  have hdiv : Tendsto (fun r : ℝ => -(r / 2)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const (by norm_num : 0 < (2 : ℝ)))
  have hlim : Tendsto (fun r : ℝ => Real.exp (-(r / 2)) * L) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, zero_mul] using (Real.tendsto_exp_atBot.comp hdiv).mul_const L
  obtain ⟨R, hR⟩ := eventually_atTop.1 (hlim.eventually_lt_const hε)
  refine ⟨max R 0, le_max_right _ _, fun r hr => ?_⟩
  rw [cusp_slice_length H _ hγ]
  have hL : ENNReal.ofReal L = metricPathELength H.torusMetric γ a b :=
    ENNReal.ofReal_toReal (metricPathELength_ne_top H.torusMetric hγ a b)
  rw [← hL, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg) |>.mpr
  change Real.exp (-r / 2) * L < ε
  simpa only [neg_div] using hR r ((le_max_left _ _).trans hr)

/-- Unit-speed torus geodesics in the zero slice have ambient acceleration of
norm precisely one half in the complete hyperbolic model. A truncation can be
chosen at any prescribed depth. -/
theorem unit_horocycle_acceleration {H : FiniteVolumeHyperbolicModel} (τ : HyperbolicTruncation H)
    (j : Fin τ.count) {γ : ℝ → Torus} (hγ : ContMDiff 𝓘(ℝ, ℝ) torusModel ∞ γ)
    (hgeo : IsGeodesic (τ.cusp j).torusMetric γ) (t : ℝ)
    (hunit : (τ.cusp j).torusMetric.inner (γ t)
      (mfderiv 𝓘(ℝ, ℝ) torusModel γ t 1) (mfderiv 𝓘(ℝ, ℝ) torusModel γ t 1) = 1) :
    let β := fun s => τ.cuspMap j (γ s, halfZero)
    let acc := covDerivAlong H.metric β (fun s => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) β s 1) t
    Real.sqrt (H.metric.inner (β t) acc acc) = 1 / 2 := by
  dsimp only
  rw [GC.LongTime.horocycle_acceleration_CV hγ hgeo]
  let e := fun x : Torus => τ.cuspMap j (cuspSlice halfZero x)
  have hc : ContMDiff torusModel (𝓡 3) ∞ e :=
    (τ.cuspEmbedding j).contMDiff.comp (cuspSlice_contMDiff halfZero)
  have he : ∀ v : TangentSpace torusModel (γ t),
      H.metric.inner (e (γ t)) (mfderiv torusModel (𝓡 3) e (γ t) v)
        (mfderiv torusModel (𝓡 3) e (γ t) v) = (τ.cusp j).torusMetric.inner (γ t) v v := by
    intro v
    dsimp only [e]
    rw [show (fun x : Torus => τ.cuspMap j (cuspSlice halfZero x)) = (τ.cuspMap j) ∘
      (cuspSlice halfZero) from rfl, mfderiv_comp _ ((τ.cuspEmbedding j).contMDiff.mdifferentiable
      (by simp) _) ((cuspSlice_contMDiff halfZero).mdifferentiable (by simp) _)]
    simp only [ContinuousLinearMap.comp_apply]
    rw [τ.cuspIsometry, (τ.cusp j).cuspSlice_inner]
    have hz : halfZero.val 0 = 0 := rfl
    simp [hz]
  change 1 / 2 * H.metric.inner (e (γ t))
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (e ∘ γ) t 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (e ∘ γ) t 1) = _
  rw [mfderiv_comp t (hc.mdifferentiable (by simp) _) (hγ.mdifferentiable (by simp) t)]
  simp only [ContinuousLinearMap.comp_apply, he, hunit, mul_one]

end RicciFlow.Geometrization.HamiltonCuspDisk

set_option autoImplicit false
noncomputable section
open Set Filter Function TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.MinimalSurface DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology GC.Endpoint GC.LongTime GC.LongTime.CuspP1
open scoped ContDiff Manifold Topology

namespace RicciFlow.Geometrization.HamiltonCuspDisk

universe u
variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : GC.Interface.RawSurgery P g} {K : ℕ}
  {cores : PersistentHyperbolicCores F K}

/-- The least area of actual spanning disks in the prescribed exterior at time
`t`, using the post-surgery metric and the transported rim on that slice. -/
def meridianArea (M : PrescribedCuspMeridianTop_CPQ cores) (t : ℝ) : ℝ :=
  morreyAreaS F.observation M.exterior.region M.exterior.start M.transported t

/-- Starting sufficiently late, the genuine prescribed meridian has touching
area competitors on every regular window. The Plateau disk, the two boundary
estimates, the comparison-map velocity, the scalar lower bound, and the
Ricci evolution of the window metric are obtained from the native geometry. -/
theorem eventually_meridian_area_support {δ : ℝ → ℝ} (profile : AnalyticSurgeryProfile F δ)
    (M : PrescribedCuspMeridianTop_CPQ cores) :
    ∃ T : ℝ, M.exterior.start < T ∧ 1 ≤ T ∧ ∀ t, T ≤ t → t ∉ F.observation.eventTimes →
      ∃ (B : ℝ → ℝ) (v : ℝ), B t = meridianArea M t ∧
        meridianArea M ≤ᶠ[𝓝[>] t] B ∧ HasDerivAt B v t ∧
        v < 3 * meridianArea M t / (4 * (t + profile.scalarShift)) - Real.pi := by
  obtain ⟨T₁, -, hflux⟩ := M.boundary_sub_flux_lt_pi_CV
  obtain ⟨a, ha, T₂, h₂, -, h₂pos, hPlateau⟩ := M.exists_eventual_confined_morrey_disk_HC2 0
  let T := max (max T₁ T₂) (M.exterior.start + 1)
  have h₁T : T₁ ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have h₂T : T₂ ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have hstart : M.exterior.start < T := (lt_add_one _).trans_le (le_max_right _ _)
  refine ⟨T, hstart, h₂pos.trans h₂T, ?_⟩
  intro t hTt hevent
  have ht := hstart.trans_le hTt
  obtain ⟨I, D, G, Φ, hI, htI, hG, hD, hG₀, hRic, hΦ, hΦ₀, hspeed, hmaps⟩ :=
    window_data_flux_of_no_event_ST2 cores M.exterior M.model M.port M.loop M.transported
      M.prescribed ht hevent
  obtain ⟨ρ, hρ, hreg, -, -, γU, q, hrim, hemb, hMorrey, hrange, -, -, -, -, hloc⟩ :=
    hPlateau T h₂T t hTt
  have hbar := morreyAreaS_barrier_of_confined_morrey_HC_conf_DV profile M.exterior.region
    M.exterior.start M.transported ht.le (by linarith [h₂pos.trans (h₂T.trans hTt)])
    hI htI hG hD hG₀ hΦ hΦ₀ (fun r hr hrstart => by
      obtain ⟨ι, hi, hγ, hW⟩ := hmaps r hr hrstart
      exact ⟨ι, hi, hγ, mapsTo_iff_image_subset.mpr hW.subset⟩)
    (hRic t htI) a ha ρ hρ hreg γU q hrim hemb hMorrey hrange hloc
  obtain ⟨V, B, v, hV, htV, hd, heq, hmajor, hv⟩ := hbar (by
    intro w Q φ _ hext hφ hm hdeg htrace hconf
    obtain ⟨-, N, hN, hDN, hQ⟩ := hext
    exact hflux t ht.le (h₁T.trans hTt) G Φ hG₀ hspeed _ γU Q φ N hN hDN
      (contMDiff_subtype_val.comp_contMDiffOn hQ) hrim hφ hm hdeg htrace hconf)
  refine ⟨B, v, heq, ?_, hd, hv⟩
  filter_upwards [nhdsWithin_le_nhds (hV.mem_nhds htV), self_mem_nhdsWithin] with s hVs hts
  exact hmajor s ⟨hVs, ht.le.trans (show t < s from hts).le⟩

end RicciFlow.Geometrization.HamiltonCuspDisk

set_option autoImplicit false
noncomputable section
open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.MinimalSurface
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology GC.Endpoint GC.LongTime GC.LongTime.CuspP1
open scoped ContDiff Manifold Topology

namespace RicciFlow.Geometrization.HamiltonCuspDisk

universe u
variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : GC.Interface.RawSurgery P g}
  {K : ℕ} {cores : PersistentHyperbolicCores F K}

/-- One minimizing disk sits inside an open patch on which the stage map carries
its prescribed boundary and has the indicated quadratic metric bound. Before
surgery this is a substantive geometric confinement assertion. -/
def RetainsMeridianDisk (M : PrescribedCuspMeridianTop_CPQ cores)
    {s t : ℝ} (hs : M.exterior.start ≤ s) (ht : M.exterior.start ≤ t) (ε : ℝ) : Prop :=
  ∃ (v : C(closedDisk, (postStage F.observation s).Carrier)) (U : Set (postStage F.observation s).Carrier)
    (φ : (postStage F.observation s).Carrier → (postStage F.observation t).Carrier),
    DiskSmoothUpToBoundary (E := EuclideanSpace ℝ (Fin 3)) v ∧ DiskWeakJordanTrace (M.transported s hs) v ∧
    range v ⊆ M.exterior.region s ∧ riemannianDiskArea (postMetric F.observation s) v ≤ meridianArea M s ∧
    range v ⊆ U ∧ IsOpen U ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ U ∧
    MapsTo φ (U ∩ M.exterior.region s) (M.exterior.region t) ∧
    (∀ θ, φ (M.transported s hs θ) = M.transported t ht θ) ∧
    ∀ p ∈ U, ∀ w : TangentSpace (𝓡 3) p, (postMetric F.observation t).inner (φ p)
      (mfderiv (𝓡 3) (𝓡 3) φ p w) (mfderiv (𝓡 3) (𝓡 3) φ p w) ≤
      Real.exp ε * (postMetric F.observation s).inner p w w

theorem RetainsMeridianDisk.area_le {M : PrescribedCuspMeridianTop_CPQ cores}
    {s t ε : ℝ} {hs : M.exterior.start ≤ s} {ht : M.exterior.start ≤ t}
    (h : RetainsMeridianDisk M hs ht ε) :
    meridianArea M t ≤ Real.exp ε * meridianArea M s := by
  obtain ⟨v, U, φ, hv, htrace, hW, hA, hU, hopen, hφ, hmaps, hrim, hg⟩ := h
  exact le_mul_of_smoothTransport_IF F.observation M.exterior.region M.exterior.start M.transported
    (meridianArea M) hs ht (fun _ hv htr hW => morreyAreaS_le F.observation M.exterior.region M.exterior.start
    M.transported t ht hv htr hW) (Real.exp_pos _) v hv htrace hW hA φ hopen hU hφ hmaps hrim hg

private theorem meridianArea_rebase (M : PrescribedCuspMeridianTop_CPQ cores)
    {T s : ℝ} (hT : M.exterior.start ≤ T) (hs : T ≤ s) :
    morreyAreaS F.observation M.exterior.region T (fun t ht => M.transported t (hT.trans ht)) s =
      meridianArea M s := by
  rw [meridianArea, morreyAreaS_eq _ _ _ _ _ hs, morreyAreaS_eq _ _ _ _ _ (hT.trans hs)]

/-- After a late starting time the surgery rule is needed only on the incoming
side of an event. On regular windows and on the outgoing side we derive the
disk comparison by transporting actual minimizers through smooth stage maps. -/
theorem eventually_one_sided_disk_transport (M : PrescribedCuspMeridianTop_CPQ cores) :
    ∃ T₀ : ℝ, ∃ h₀ : M.exterior.start < T₀, ∀ (t : ℝ) (ht : T₀ < t) (ε : ℝ), 0 < ε →
      (t ∉ F.observation.eventTimes →
        ∀ᶠ s in 𝓝[<] t, ∀ hs : M.exterior.start ≤ s,
          RetainsMeridianDisk M hs (h₀.trans ht).le ε) ∧
      (∀ᶠ s in 𝓝[>] t, ∀ hs : M.exterior.start ≤ s,
        RetainsMeridianDisk M (h₀.trans ht).le hs ε) := by
  obtain ⟨Ta, ha, -, -, hmin⟩ := exists_smooth_minimizer_HC2_WA M 0
  let T₀ := max Ta (M.exterior.start + 1)
  have h₀ : M.exterior.start < T₀ := (lt_add_one _).trans_le (le_max_right _ _)
  have ha₀ : Ta ≤ T₀ := le_max_left _ _
  let γ : (t : ℝ) → T₀ ≤ t → freeLoop (postStage F.observation t).Carrier :=
    fun t ht => M.transported t (h₀.le.trans ht)
  have hmin' : ∀ s (hs : T₀ ≤ s), ∃ v : C(closedDisk, (postStage F.observation s).Carrier),
      DiskSmoothUpToBoundary (E := EuclideanSpace ℝ (Fin 3)) v ∧ DiskWeakJordanTrace (γ s hs) v ∧
      range v ⊆ M.exterior.region s ∧ riemannianDiskArea (postMetric F.observation s) v ≤
        morreyAreaS F.observation M.exterior.region T₀ γ s := by
    intro s hs
    obtain ⟨v, hsm, htr, hW, hA⟩ := hmin T₀ ha₀ s hs
    exact ⟨v, hsm, htr, hW, hA.le⟩
  refine ⟨T₀, h₀, ?_⟩
  intro t ht ε hε
  have hstart := h₀.trans ht
  constructor
  · intro hregular
    obtain ⟨I, D, G, Φ, hI, htI, hG, hD, hG₀, -, hΦ, hΦ₀, hi⟩ :=
      window_data_of_no_event_ST cores M.exterior M.model M.port M.loop M.transported
        M.prescribed hstart hregular
    have hopen := hI.inter D.regular_isOpen
    have htJ : t ∈ I ∩ D.regular := ⟨htI, mem_of_mem_nhds hD⟩
    have hcmp (e : ℝ) (he : 0 < e) := eventually_comparison_of_window_WA G D hG hopen.uniqueDiffOn
      (fun r hr => D.regular_subset hr.2) htJ (fun p => Φ p.1 p.2)
      (hΦ.mono (prod_mono inter_subset_left subset_rfl)) (fun x => by rw [hΦ₀]; rfl) he
    have hc := ht_left_of_window_WA F.observation M.exterior.region T₀ γ ht.le hmin' hI htI hG₀
      (fun r hr hr₀ => hi r hr (h₀.le.trans hr₀)) (fun e he => by
        have hc := hcmp e he
        rw [hopen.nhdsWithin_eq htJ] at hc
        exact hc.mono fun _ hh p w => (hh p w).1) ε hε
    obtain ⟨δ, hδ, hmove⟩ := hc
    filter_upwards [Ioo_mem_nhdsLT ht, Ioo_mem_nhdsLT (show t - δ < t by linarith)] with s hs hs'
    intro hss
    obtain ⟨v, U, φ, hsm, htr, hW, hA, hrest⟩ := hmove s hs.1.le hs'.1 hs.2
    exact ⟨v, U, φ, hsm, htr, hW, hA.trans_eq (meridianArea_rebase M h₀.le hs.1.le), hrest⟩
  · obtain ⟨v, hsm, htr, hW, hA⟩ := hmin' t ht.le
    obtain ⟨b₁, htb₁, hreg⟩ := exists_noEvent_right_interval_ST F.observation t
    obtain ⟨b, D, G, Φ, htb, -, hG, hI, -, hG₀, -, -, hΦ, hΦ₀, hi⟩ :=
      window_data_right_of_no_event_ST cores M.exterior M.model M.port M.loop M.transported
        M.prescribed hstart htb₁ hreg
    have hcmp := eventually_comparison_of_window_WA G D hG (uniqueDiffOn_Ico t b) hI
      (left_mem_Ico.2 htb) (fun p => Φ p.1 p.2) hΦ (fun x => by rw [hΦ₀]; rfl) hε
    have hfilter : 𝓝[>] t ≤ 𝓝[Ico t b] t := nhdsWithin_le_of_mem (Ico_mem_nhdsGT htb)
    have hcmp' := hcmp.filter_mono hfilter
    filter_upwards [hcmp', Ioo_mem_nhdsGT htb] with s hs hsI
    intro hss
    obtain ⟨ι, hι, hrim, hregion⟩ := hi s ⟨hsI.1.le, hsI.2⟩ hss
    refine ⟨v, univ, (Φ s).trans ι, hsm, htr, hW, hA.trans_eq (meridianArea_rebase M h₀.le ht.le),
      subset_univ _, isOpen_univ, ((Φ s).trans ι).contMDiff.contMDiffOn,
      fun p hp => hregion.subset ⟨p, hp.2, rfl⟩, hrim, ?_⟩
    intro p _ w
    have hmetric := (hs p w).2
    rw [hι, hG₀] at hmetric
    rw [← pullbackMetricCross_trans_inner_WA, Diffeomorph.pullbackMetricCross_inner] at hmetric
    exact hmetric

end RicciFlow.Geometrization.HamiltonCuspDisk

set_option autoImplicit false
noncomputable section
open Set Filter
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology GC.LongTime GC.LongTime.CuspP1
open scoped Topology

namespace RicciFlow.Geometrization.HamiltonCuspDisk

universe u
variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : GC.Interface.RawSurgery P g}
  {K : ℕ} {cores : PersistentHyperbolicCores F K}

/-- Once the incoming disk stays in a retained patch at each intervening
surgery, its nonnegative area at `H` forces an explicit bound on `H`.
No Plateau, chart velocity, local differential inequality, comparison of areas,
or differentiability of the infimum is assumed. In particular, the initial
area at `T` is computed on that slice of the same flow. -/
theorem fixed_meridian_time_bound {δ : ℝ → ℝ} (profile : AnalyticSurgeryProfile F δ)
    (M : PrescribedCuspMeridianTop_CPQ cores) :
    ∃ T₀ : ℝ, M.exterior.start < T₀ ∧
      ∀ {T H : ℝ}, T₀ ≤ T → T ≤ H →
      (∀ t ∈ Ioc T H ∩ F.observation.eventTimes, ∀ ht : M.exterior.start ≤ t,
        ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝[<] t, ∀ hs : M.exterior.start ≤ s, RetainsMeridianDisk M hs ht ε) →
      H + profile.scalarShift ≤ ((T + profile.scalarShift) ^ (1 / 4 : ℝ) +
        ((T + profile.scalarShift) ^ (-(3 / 4) : ℝ) * meridianArea M T) / (4 * Real.pi)) ^ (4 : ℕ) := by
  obtain ⟨Ta, hMa, h1, hsupp⟩ := eventually_meridian_area_support profile M
  obtain ⟨Tb, hMb, htrans⟩ := eventually_one_sided_disk_transport M
  let T₀ := max Ta (Tb + 1)
  have ha : Ta ≤ T₀ := le_max_left _ _
  have hb : Tb < T₀ := (lt_add_one _).trans_le (le_max_right _ _)
  refine ⟨T₀, hMa.trans_le ha, ?_⟩
  intro T H hT hTH hbefore
  have hTpos : 0 < T + profile.scalarShift := by linarith [h1.trans (ha.trans hT), profile.scalarShift_pos]
  apply disk_time_bound hTpos hTH Real.pi_pos (morreyAreaS_nonneg _ _ _ _ H)
  apply compensatedArea_le_of_surgery_comparisons (countable_eventTimes_WA F.observation) hTpos hTH
  · intro t ht ε hε
    have hbt := hb.trans_le (hT.trans ht.1.le)
    have hstart := hMb.trans hbt
    have hmove : ∀ᶠ s in 𝓝[<] t, ∀ hs : M.exterior.start ≤ s, RetainsMeridianDisk M hs hstart.le ε := by
      by_cases hE : t ∈ F.observation.eventTimes
      · exact hbefore t ⟨ht, hE⟩ hstart.le ε hε
      · exact (htrans t hbt ε hε).1 hE
    filter_upwards [hmove, Ioo_mem_nhdsLT hstart] with s hs hst
    exact (hs hst.1.le).area_le
  · intro t ht ε hε
    have hbt := hb.trans_le (hT.trans ht.1.1)
    filter_upwards [(htrans t hbt ε hε).2, self_mem_nhdsWithin] with s hs hst
    exact (hs ((hMb.trans hbt).le.trans (show t < s from hst).le)).area_le
  · intro t ht
    obtain ⟨B, v, he, hm, hd, hv⟩ := hsupp t (ha.trans (hT.trans ht.1.1)) ht.2
    exact ⟨B, v, he, hm, hd, hv.le⟩

end RicciFlow.Geometrization.HamiltonCuspDisk

set_option autoImplicit false
noncomputable section
open Set Filter Function Manifold TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.MinimalSurface
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology GC.Endpoint GC.LongTime GC.LongTime.CuspP1
open scoped ContDiff Manifold Topology ENNReal

namespace RicciFlow.Geometrization.HamiltonCuspDisk
universe u
variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : GC.Interface.RawSurgery P g}

/-- Every recorded retained sphere in a sufficiently accurate surgery is
disjoint from an immersed Morrey disk with negative scalar curvature on its
rim, throughout a left neighborhood of the event. The band and its curvature,
scale, gradient and distance estimates are obtained from the cutoff record. -/
theorem negative_rim_disk_misses_recorded_necks
    (N : ℕ) (i : Fin (F.observation.history N).eventCount) {p : CutoffParameters}
    (R : GeometricCutoffRecord (F.observation.history N) i p)
    (hδ : ∀ b : ((F.observation.history N).event i).RetainedBoundaryIndex,
      R.delta b.1.1 ≤ 1 / 40000) :
    ∃ d : ℝ, 0 < d ∧ ∀ (s : ℝ) (hs0 : 0 ≤ s) (hsh : s ≤ (F.observation.history N).horizon)
      (hact : (F.observation.history N).activeStage ⟨s, hs0, hsh⟩ = i.castSucc),
      (F.observation.history N).time i.succ - d ≤ s → s < (F.observation.history N).time i.succ →
      ∀ (b : ((F.observation.history N).event i).RetainedBoundaryIndex)
        (U : Opens (postStage F.observation s).Carrier) (G : SmoothRiemannianMetric (𝓡 3) U)
        (γ : freeLoop U) (q : C(closedDisk, U)),
        IsSmoothEmbeddedLoop (E := EuclideanSpace ℝ (Fin 3)) γ → IsMorreyDisk G γ q →
        (∀ z : closedDisk, ∀ᶠ y : U in 𝓝 (q z),
          G.inner y = ((postMetric F.observation s).restrictOpen U).inner y) →
        (∀ Q : ℂ → U, SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) q Q →
          ∀ z ∈ Metric.ball (0 : ℂ) 1, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) Q z)) →
        let w := (⟨Subtype.val, continuous_subtype_val⟩ : C(U, (postStage F.observation s).Carrier)).comp q
        (∀ θ : loopCircle, metricScalarAt (postMetric F.observation s) (diskTrace w θ) < 0) →
        Disjoint (range w) (sliceHomeo_SG2 F.observation N i s hs0 hsh hact '' neckSlab_SG2 R b {50}) := by
  obtain ⟨d, hd, hbands⟩ := retained_band_data_WA2 N i R hδ
  refine ⟨d, hd, ?_⟩
  intro s hs0 hsh hact hlow hhi b U G γ q hγ hMor hloc himm w hnegative
  obtain ⟨Nb, Z, c, hc, hN, hZ, hcl, hdZ, hR, hseam⟩ := hbands s hs0 hsh hact hlow hhi b
  let gs := scaleMetric c hc (postMetric F.observation s)
  let band := {p | p ∈ Nb ∧ |Z p| < 20}
  have hclosed : IsClosed {p | 0 ≤ metricScalarAt gs p} :=
    isClosed_le continuous_const (metricScalar_smooth gs).continuous
  have hband : closure band ⊆ {p | 0 ≤ metricScalarAt gs p} :=
    closure_minimal (fun x hx => (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (hR x hx.1 hx.2)) hclosed
  have htrace (θ : loopCircle) : diskTrace w θ ∉ closure band := by
    intro hx
    have hp : 0 ≤ metricScalarAt gs (diskTrace w θ) := hband hx
    rw [show gs = scaleMetric c hc (postMetric F.observation s) from rfl,
      metricScalarAt_scaleMetric] at hp
    exact (not_lt_of_ge hp) (mul_neg_of_pos_of_neg (inv_pos.mpr hc) (hnegative θ))
  have hstable := fun (σ : ℝ) (hσ : 0 < σ) =>
    ims05_radius_bound_HC2_closed_IM6 s U G γ q Set.univ hγ hMor hloc (subset_univ _)
      (by simp) himm hσ
  have hno := not_mem_middle_sphere_of_stability_bound_NK gs
    (diskSmoothInterior_comp_val_IM6 (E := EuclideanSpace ℝ (Fin 3)) hMor.smoothInterior)
    hN hZ hcl hdZ hR htrace (ims05_radius_bound_scale_IM6 c hc (postMetric F.observation s)
      hstable (σ := 1 / 2) (by norm_num))
  rw [Set.disjoint_left]
  rintro z ⟨a, rfl⟩ hmiddle
  exact hno a (hseam hmiddle)

end RicciFlow.Geometrization.HamiltonCuspDisk

set_option autoImplicit false
noncomputable section
open Set Filter Function TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.MinimalSurface
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology GC.LongTime GC.LongTime.CuspP1
open scoped Topology Manifold ContDiff

namespace RicciFlow.Geometrization.HamiltonCuspDisk
universe u
variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : GC.Interface.RawSurgery P g}
  {K : ℕ} {cores : PersistentHyperbolicCores F K}

/-- The incoming cutoff comparison is a theorem for the actual analytically
admissible surgery with decaying accuracy. All area estimates use its own stages. -/
theorem eventually_incoming_meridian_disk {δ : ℝ → ℝ} (profile : AnalyticSurgeryProfile F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (M : PrescribedCuspMeridianTop_CPQ cores) :
    ∃ T : ℝ, M.exterior.start ≤ T ∧ ∀ (t : ℝ), T < t → t ∈ F.observation.eventTimes →
      ∀ htstart : M.exterior.start ≤ t, ∀ ε > (0 : ℝ),
        ∀ᶠ s in 𝓝[<] t, ∀ hs : M.exterior.start ≤ s, RetainsMeridianDisk M hs htstart ε := by
  obtain ⟨Bc, hcollar⟩ := exists_late_collar_SG profile hdec
  obtain ⟨Bδ, hδ⟩ := hdec (1 / 40000) (by norm_num)
  obtain ⟨Bneg, hnegative⟩ := cores.accuracy_decay (1 / 2000) (by norm_num)
  obtain ⟨Bstable, hstable⟩ := h6_of_HC2_closed_IM6 M
  obtain ⟨d, hd, Bdisk, hstartDisk, -, -, hPlateau⟩ :=
    M.exists_eventual_confined_morrey_disk_interior_immersion_HC_KP M.exterior.start
  let T := max (max Bc Bδ) (max Bneg (max Bstable Bdisk))
  have hBc : Bc ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have hBδ : Bδ ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have hBneg : Bneg ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hBstable : Bstable ≤ T := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hBdisk : Bdisk ≤ T := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨T, hstartDisk.trans hBdisk, ?_⟩
  intro t₀ ht₀ hE hstart ε hε
  have hlate := (hstartDisk.trans hBdisk).trans_lt ht₀
  obtain ⟨N, Fs, Ls, hFL, J, hJh, hst, htJ, a, b, hJab, htab, hEab, Φ, C, ha,
    -, hJo, ⟨w₀⟩, -, -, -, -, -, hleft, hright, hrim, htransport⟩ :=
    exists_tpw_Top_range_WA2 cores M hlate
  obtain ⟨i, hi, rfl, rfl⟩ :=
    window_event_stages_SG2 F.observation N hE hJo hJh htJ hleft hright
  have hcol : ∀ j : ((F.observation.history N).event i).RetainedBoundaryIndex,
      100 < (((profile.records N i).static j).delta)⁻¹ := fun j =>
    hcollar N i j (by change Bc < (F.observation.history N).time i.succ; rw [hi]; exact hBc.trans_lt ht₀)
  have hsmall : ∀ j : ((F.observation.history N).event i).RetainedBoundaryIndex,
      (profile.records N i).delta j.1.1 ≤ 1 / 40000 := by
    intro j
    have h := (profile.records N i).delta_le j.1.1
    rw [profile.accuracy_eq] at h
    exact h.trans (hδ _ (by change Bδ < (F.observation.history N).time i.succ; rw [hi]; exact hBδ.trans_lt ht₀)).le
  obtain ⟨KD, hcompact, hconf⟩ :=
    exists_retained_confinement_WA2 M N i (profile.records N i) hcol hFL J hJh hst
  obtain ⟨d₁, hd₁, hslab⟩ :=
    scalar_nonneg_on_retained_slab_NK2 F.observation N i (profile.records N i) hsmall
  obtain ⟨d₂, hd₂, hband⟩ := retained_band_data_WA2 N i (profile.records N i) hsmall
  obtain ⟨η, hη, hmetric⟩ := htransport KD hcompact ε hε
  filter_upwards [Ioo_mem_nhdsLT ht₀, Ioo_mem_nhdsLT ha,
      Ioo_mem_nhdsLT (show t₀ - d₁ < t₀ by linarith),
      Ioo_mem_nhdsLT (show t₀ - d₂ < t₀ by linarith),
      Ioo_mem_nhdsLT (show t₀ - η < t₀ by linarith)] with s hsT hsa hs₁ hs₂ hsη
  intro hs
  have hsab : s ∈ Icc a b := ⟨hsa.1.le, hsT.2.le.trans htab.2⟩
  have hsJ := hJab hsab
  have hact := hleft s (hJh s hsJ).1 (hJh s hsJ).2 hsJ hsT.2
  obtain ⟨hopen, hsmooth, hmaps, htrace, hmetric'⟩ :=
    hmetric s hsab hsT.2 (abs_lt.mpr ⟨by linarith [hsη.1], by linarith [hsT.2]⟩) w₀
  have hs₁' : (F.observation.history N).time i.succ - d₁ ≤ s := by rw [hi]; exact hs₁.1.le
  have hs₂' : (F.observation.history N).time i.succ - d₂ ≤ s := by rw [hi]; exact hs₂.1.le
  have hs' : s < (F.observation.history N).time i.succ := by rw [hi]; exact hsT.2
  have hsDisk := hBdisk.trans hsT.1.le
  obtain ⟨ρ, hρ, hregion, -, -, γU, q, hγ, hsm, hm, hW, hint, -, -, hweak, hloc,
    ⟨Q, hQ⟩, himm⟩ := hPlateau Bdisk le_rfl s hsDisk
  have hkept := hconf s hs hsJ hact (hrim s hsab)
    (cores.scalar_neg_on_collar_of_accuracy_HN M.model (M.exterior.after_cores.trans hs)
      (hnegative s (hBneg.trans hsT.1.le)).le)
    (hslab s (hJh s hsJ).1 (hJh s hsJ).2 hact hs₁' hs')
    (hband s (hJh s hsJ).1 (hJh s hsJ).2 hact hs₂' hs')
    (hstable s hs (hBstable.trans hsT.1.le)) _ _ γU q hsm hm
    (fun z => (hloc z).mono fun y hy => hy.1) hweak hW hint himm
  have hA := morreyAreaS_eq_area_HC_AT F.observation M.exterior.region Bdisk
    (fun t ht => M.transported t (hstartDisk.trans ht)) s hsDisk d hd ρ hρ hregion γU q hγ hsm hm hW
  refine ⟨_, _, _, (hQ.comp ⟨Subtype.val, continuous_subtype_val⟩ contMDiff_subtype_val).smoothUpToBoundary,
    hweak, hW, hA.symm.le.trans_eq (meridianArea_rebase M hstartDisk hsDisk), hkept,
    hopen, hsmooth, hmaps, htrace, fun p hp w => hmetric' p (image_mono interior_subset hp) w⟩

/-- If a primitive compressing meridian persisted in the exterior, the same
finite time would bound every sufficiently late slice. -/
theorem no_persistent_compressing_meridian {δ : ℝ → ℝ} (profile : AnalyticSurgeryProfile F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) :
    IsEmpty (PrescribedCuspMeridianTop_CPQ cores) := by
  refine ⟨fun M => ?_⟩
  obtain ⟨T₀, -, hend⟩ := fixed_meridian_time_bound profile M
  obtain ⟨Tb, -, hin⟩ := eventually_incoming_meridian_disk profile hdec M
  let T := max T₀ Tb
  let B := ((T + profile.scalarShift) ^ (1 / 4 : ℝ) +
    ((T + profile.scalarShift) ^ (-(3 / 4) : ℝ) * meridianArea M T) / (4 * Real.pi)) ^ (4 : ℕ)
  let H := max T (B - profile.scalarShift + 1)
  have hH := hend (le_max_left _ _ : T₀ ≤ T) (le_max_left _ _ : T ≤ H)
    (fun t ht hstart => hin t ((le_max_right _ _ : Tb ≤ T).trans_lt ht.1.1) ht.2 hstart)
  change H + profile.scalarShift ≤ B at hH
  have hHigh : B - profile.scalarShift + 1 ≤ H := le_max_right _ _
  linarith

/-- The peripheral torus injects into its reconstructed slice component. If there were a
kernel, the native persistence theorem would supply the prescribed compressing
meridian eliminated by the disk-area argument. -/
theorem cusp_incompressible_via_fixed_meridian (hK : lateDerivativeOrder ≤ K)
    {δ : ℝ → ℝ} (profile : AnalyticSurgeryProfile F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    {slices : ℕ → RegularSlice F.observation} (L : LateCutFamily F K slices)
    (j : ℕ) (hj : L.first ≤ j) (C : ConnectedComponents (slices j).stage.Carrier)
    (s : Fin (L.decomposition j C).boundary.count) (x : GC.Endpoint.Torus) :
    Function.Injective (FundamentalGroup.map ((L.decomposition j C).reconstructionAtlas.torusInPrime
      (L.decomposition j C).reconstruction s) x) := by
  by_contra h
  obtain ⟨M⟩ := exists_primitive_meridian_top_CPA3 K hK δ ⟨profile⟩ hdec L j hj C s x h
  exact (no_persistent_compressing_meridian (cores := L.cores) profile hdec).false M

end RicciFlow.Geometrization.HamiltonCuspDisk

open RicciFlow.Geometrization.HamiltonCuspDisk

/-
Portions of the cutoff-window comparison adapt the proof of
GC.LongTime.CuspP1.hpkt_of_leaves_WA2 in DifferentialGeometry:
Copyright 2026 The DifferentialGeometry contributors.
Upstream file: DifferentialGeometry/Geometry/Flow/RicciFlow/LongTime/CuspP1/HtLeftPacketLeavesWA2.lean
Revision: bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
The book proves its direct left-filter conclusion for a specific minimizing
disk, uses the collar accuracy on the marked model, and integrates the result
to an explicit deadline and a based fundamental-group statement.
The license of the upstream material follows.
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
end

section
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow
open Integral.Measure

section CompactVolume
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- An actual nonempty compact Riemannian manifold has positive normalized
volume at every positive age. This holds in every dimension. -/
theorem normalizedVolume_pos_of_nonempty (g : SmoothRiemannianMetric I M) {age : ℝ}
    (hAge : 0 < age) [Nonempty M] : 0 < normalizedVolume g age := by
  let μ := riemannianVolumeMeasure I M g
  let _ : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  let _ : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hpos : 0 < μ univ := isOpen_univ.measure_pos μ Set.univ_nonempty
  have hreal : 0 < (μ univ).toReal := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  exact mul_pos (Real.rpow_pos_of_pos hAge _) hreal

/-- At a strictly positive age, zero normalized volume detects an empty
compact stage. -/
theorem normalizedVolume_eq_zero_iff_isEmpty (g : SmoothRiemannianMetric I M) {age : ℝ}
    (hAge : 0 < age) : normalizedVolume g age = 0 ↔ IsEmpty M := by
  constructor
  · intro hzero
    apply not_nonempty_iff.mp
    intro hM
    let _ := hM
    exact (normalizedVolume_pos_of_nonempty g hAge).ne' hzero
  · intro hM
    have hu : (Set.univ : Set M) = ∅ := Set.univ_eq_empty_iff.mpr hM
    simp [normalizedVolume, hu]

/-- A fixed metric in positive dimension has normalized volume tending to
zero at infinite age. Its volume is computed with the original metric. -/
theorem tendsto_normalizedVolume_of_fixed_metric (g : SmoothRiemannianMetric I M)
    (hn : 0 < Module.finrank ℝ E) : Tendsto (normalizedVolume g) atTop (𝓝 0) := by
  have he : 0 < (Module.finrank ℝ E : ℝ) / 2 := by positivity
  have h := (tendsto_rpow_neg_atTop he).mul_const ((riemannianVolumeMeasure I M g univ).toReal)
  change Tendsto (fun u : ℝ => u ^ (-(Module.finrank ℝ E : ℝ) / 2) * _) atTop (𝓝 0)
  simpa only [neg_div, zero_mul] using h

end CompactVolume
end DifferentialGeometry.PDE.RicciFlow

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
universe u
namespace ObservationTower
variable {P : OrientedThreeStage.{u}} {g : P.Metric}

/-- The normalized volume detects emptiness at every nonnegative observation
time. The slicing convention uses the surgery output at an event. -/
theorem normalizedVolumeCurve_eq_zero_iff_stage_empty (T : ObservationTower P g) {c t : ℝ}
    (hc : 0 < c) (ht : 0 ≤ t) :
    let H := T.observe t ht
    T.normalizedVolumeCurve c t = 0 ↔ IsEmpty (H.stage (Fin.last H.eventCount)).Carrier := by
  rw [T.normalizedVolumeCurve_of_nonneg c ht]
  exact normalizedVolume_eq_zero_iff_isEmpty _ (add_pos_of_nonneg_of_pos ht hc)

/-- Once a compatible observation is empty, every later observed stage is
empty and the number of recorded surgeries stays fixed. Only the topology
of the record enters: a surgery must have nonempty source. -/
theorem empty_stage_persists_without_further_events (T : ObservationTower P g) {s : ℝ}
    (hs : 0 ≤ s) :
    let J := T.observe s hs
    IsEmpty (J.stage (Fin.last J.eventCount)).Carrier →
      ∀ b (hsb : s ≤ b),
        let H := T.observe b (hs.trans hsb)
        IsEmpty (H.stage (Fin.last H.eventCount)).Carrier ∧ H.eventCount = J.eventCount := by
  intro J hEmpty b hsb H
  let u : Icc (0 : ℝ) H.horizon := ⟨s, hs, hsb⟩
  let v : Icc (0 : ℝ) J.horizon := ⟨s, hs, le_rfl⟩
  have he := T.observe_slice_stage s b hs (hs.trans hsb) hsb v
  change J.stage (J.activeStage v) = H.stage (H.activeStage u) at he
  have hlast : J.activeStage v = Fin.last J.eventCount := J.activeStage_at_horizon
  rw [hlast] at he
  have hi : IsEmpty (H.stage (H.activeStage u)).Carrier := he ▸ hEmpty
  have hfinal := @ObservedHistory.empty_stage_is_last H (H.activeStage u) hi
  refine ⟨hfinal ▸ hi, ?_⟩
  have hc := (T.observe_restrict s b hs (hs.trans hsb) hsb).count_eq
  change (H.restrict u).eventCount = J.eventCount at hc
  rwa [ObservedHistory.restrict_eventCount, hfinal, Fin.val_last] at hc

/-- Vanishing is absorbing at all real observation horizons, including surgery
times. No component can reappear after any empty observed slice. -/
theorem all_later_stages_empty_of_empty (T : ObservationTower P g) {c s : ℝ} (hc : 0 < c)
    (hs : 0 ≤ s) (hmono : Antitone (T.normalizedVolumeCurve c)) :
    let J := T.observe s hs
    IsEmpty (J.stage (Fin.last J.eventCount)).Carrier →
      ∀ b (hsb : s ≤ b),
        let H := T.observe b (hs.trans hsb)
        IsEmpty (H.stage (Fin.last H.eventCount)).Carrier := by
  intro J hEmpty b hsb H
  have Hs := (T.normalizedVolumeCurve_eq_zero_iff_stage_empty hc hs).2 hEmpty
  have Hb : T.normalizedVolumeCurve c b = 0 :=
    le_antisymm ((hmono hsb).trans_eq Hs) (T.normalizedVolumeCurve_nonneg hc.le b)
  exact (T.normalizedVolumeCurve_eq_zero_iff_stage_empty hc (hs.trans hsb)).1 Hb

/-- For a compatible surgery flow, the initial scalar lower barrier, geometric
cutoff records and eventwise cap-volume comparison imply that every stage
after the first observed empty slice is empty. -/
theorem all_later_stages_empty_of_geometric_cutoff (T : ObservationTower P g)
    {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s) (h0 : InitialScalarBarrier g c)
    {params : ℝ → CutoffParameters}
    (cutoff : ∀ b (hb : 0 < b), ∀ i, GeometricCutoffRecord (T.observe b hb.le) i (params b))
    (hcap : ∀ b (hb : 0 < b), (T.observe b hb.le).HasCompactCapVolumeBound) :
    let J := T.observe s hs
    IsEmpty (J.stage (Fin.last J.eventCount)).Carrier →
      ∀ b (hsb : s ≤ b),
        let H := T.observe b (hs.trans hsb)
        IsEmpty (H.stage (Fin.last H.eventCount)).Carrier := by
  apply T.all_later_stages_empty_of_empty hc hs
  exact T.normalizedVolumeCurve_antitone hc h0 cutoff hcap

/-- If an empty slice occurs, the infimum of the nonnegative normalized-volume
curve is zero, without using a converse about collapsed nonempty solutions. -/
theorem infimum_normalizedVolumeCurve_of_empty (T : ObservationTower P g) {c s : ℝ}
    (hc : 0 < c) (hs : 0 ≤ s) :
    let J := T.observe s hs
    IsEmpty (J.stage (Fin.last J.eventCount)).Carrier →
      (⨅ t : ℝ, T.normalizedVolumeCurve c t) = 0 := by
  intro J hEmpty
  have hz := (T.normalizedVolumeCurve_eq_zero_iff_stage_empty hc hs).2 hEmpty
  have hb : BddBelow (range (T.normalizedVolumeCurve c)) :=
    ⟨0, fun _ ⟨t, ht⟩ => ht ▸ T.normalizedVolumeCurve_nonneg hc.le t⟩
  exact le_antisymm ((ciInf_le hb s).trans_eq hz)
    (le_ciInf (fun t => T.normalizedVolumeCurve_nonneg hc.le t))

end ObservationTower
end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end

section
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open GC.LongTime
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlowStacksProject
universe u
variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : GC.Interface.RawSurgery P g} {K : ℕ}

private local instance (P : OrientedThreeStage.{u}) : MeasurableSpace P.Carrier := borel P.Carrier
private local instance (P : OrientedThreeStage.{u}) : BorelSpace P.Carrier := ⟨rfl⟩
private local instance (Y : FiniteVolumeHyperbolicModel.{u}) : MeasurableSpace Y.Carrier := borel Y.Carrier
private local instance (Y : FiniteVolumeHyperbolicModel.{u}) : BorelSpace Y.Carrier := ⟨rfl⟩

/-- At positive time the library's post-stage convention and the actual
observed horizon describe exactly the same rescaled Riemannian volume. -/
theorem postMetric_volume_eq_rescaled (T : ObservationTower P g) (t : Ioi (0 : ℝ)) :
    (riemannianVolumeMeasure ThreeModel (postStage T t).Carrier
      (scaleMetric (t : ℝ)⁻¹ (inv_pos.mpr t.2) (postMetric T t)) univ).toReal =
        T.rescaledSliceVolume t := by
  let f (a : {v : ℝ // 0 ≤ v}) : ℝ :=
    let J := T.observe a a.2
    let i := Fin.last J.eventCount
    (riemannianVolumeMeasure ThreeModel (J.stage i).Carrier
      (scaleMetric (t : ℝ)⁻¹ (inv_pos.mpr t.2) (J.stageMetric i a)) univ).toReal
  have h : (⟨max (t : ℝ) 0, le_max_right (t : ℝ) 0⟩ : {v : ℝ // 0 ≤ v}) =
      (⟨(t : ℝ), le_of_lt t.property⟩ : {v : ℝ // 0 ≤ v}) :=
    Subtype.ext (max_eq_left t.2.le)
  calc
    _ = f ⟨max (t : ℝ) 0, le_max_right (t : ℝ) 0⟩ := rfl
    _ = f ⟨(t : ℝ), le_of_lt t.property⟩ := congrArg f h
    _ = _ := rfl

/-- The unit ball about the marked point of a finite-volume hyperbolic
manifold has a strictly positive, finite real volume. -/
theorem hyperbolic_base_ball_positive (Y : FiniteVolumeHyperbolicModel.{u}) :
    0 < (ballVolume Y.metric Y.basepoint 1).toReal := by
  let μ := riemannianVolumeMeasure ThreeModel Y.Carrier Y.metric
  let _ : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure Y.metric
  have hx : Y.basepoint ∈ riemannianBallOf Y.metric Y.basepoint 1 := by
    change riemannianEDistOf _ _ _ < ENNReal.ofReal 1
    rw [riemannianEDistOf_self]
    norm_num
  have hp := (isOpen_riemannianBallOf Y.metric Y.basepoint 1).measure_pos μ ⟨_, hx⟩
  exact ENNReal.toReal_pos hp.ne'
    (ne_top_of_le_ne_top Y.finite_volume.ne (measure_mono (subset_univ _)))

/-- The embedded image of the model unit ball occupies at least two-thirds
of its model volume as soon as the core chart has accuracy at most 1/16. -/
theorem persistent_core_unit_ball_image (C : PersistentHyperbolicCores F K) (i : Fin C.count)
    {t : ℝ} (ht : C.start ≤ t) (hacc : C.accuracy t ≤ 1 / 16) :
    ENNReal.ofReal (2 / 3) * ballVolume (C.model i).metric (C.model i).basepoint 1 ≤
      riemannianVolumeMeasure ThreeModel (postStage F.observation t).Carrier
        (scaleMetric t⁻¹ (inv_pos.mpr (C.start_pos.trans_le ht)) (postMetric F.observation t))
        (C.map i t ht '' riemannianBallOf (C.model i).metric (C.model i).basepoint 1) := by
  let Y := C.model i
  let U := C.ballOpen_BD i t
  have ha := C.accuracy_pos t ht
  have hr : (16 : ℝ) ≤ (C.accuracy t)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) ha]
    simpa using hacc
  have hin : riemannianBallOf Y.metric Y.basepoint (2 * (1 / 8 : ℝ)⁻¹) ⊆ (U : Set Y.Carrier) :=
    riemannianBallOf_mono _ _ (by norm_num; exact hr)
  have hinj : Function.Injective (fun x : U => C.map i t ht x.val) := by
    intro x y hxy
    let ex : C.domain i t := ⟨x.val, C.advertised_ball i t ht x.2⟩
    let ey : C.domain i t := ⟨y.val, C.advertised_ball i t ht y.2⟩
    have h : ex = ey := (C.embedding i t ht).isEmbedding.injective hxy
    have hv : ex.val = ey.val := congrArg (fun z : C.domain i t => z.val) h
    exact Subtype.ext hv
  have hk2 : 2 ≤ ⌈(C.accuracy t)⁻¹⌉₊ := by
    have hceil : (2 : ℝ) ≤ (⌈(C.accuracy t)⁻¹⌉₊ : ℝ) :=
      (show (2 : ℝ) ≤ (C.accuracy t)⁻¹ by linarith).trans (Nat.le_ceil _)
    exact_mod_cast hceil
  apply Ch12.image_volume_lower_single_O81 (F := F) (U := U) (Hm := Y) (δ := 1 / 8)
    (y := Y.basepoint) (R := 1) (S := riemannianBallOf Y.metric Y.basepoint 1)
    (C.start_pos.trans_le ht) ((C.smooth i t ht).mono (C.advertised_ball i t ht))
    ⟨C.isLocalDiffeomorph_mapBall_BD i t ht (by linarith), hinj⟩ hin
  · intro k hk x hx
    exact (C.metric_error i t ht k (hk.trans (hk2.trans (le_max_right _ _))) x (hin hx)).trans_le
      (by linarith)
  · norm_num
  · change riemannianEDistOf _ _ _ < ENNReal.ofReal (1 / 8 : ℝ)⁻¹
    rw [riemannianEDistOf_self]
    norm_num
  · norm_num
  · norm_num
  · exact isOpen_riemannianBallOf _ _ _
  · intro x hx
    exact (show riemannianEDistOf _ _ _ < ENNReal.ofReal 1 from hx).le

/-- A persistent core forces a positive contribution to the limiting
total normalized volume of this very flow. -/
theorem persistent_core_volume_floor (C : PersistentHyperbolicCores F K) (i : Fin C.count)
    {V : ℝ} (h : Tendsto F.observation.rescaledSliceVolume atTop (𝓝 V)) :
    (2 / 3 : ℝ) * (ballVolume (C.model i).metric (C.model i).basepoint 1).toReal ≤ V := by
  obtain ⟨B, hB⟩ := C.accuracy_decay (1 / 16) (by norm_num)
  let T : Ioi (0 : ℝ) := ⟨max C.start B, C.start_pos.trans_le (le_max_left _ _)⟩
  apply ge_of_tendsto h
  filter_upwards [eventually_ge_atTop T] with t ht
  have hs : C.start ≤ (t : ℝ) := (le_max_left _ _).trans ht
  have hBt : B ≤ (t : ℝ) := (le_max_right _ _).trans ht
  have himg := persistent_core_unit_ball_image C i hs (hB t hBt).le
  let b := scaleMetric (t : ℝ)⁻¹ (inv_pos.mpr t.2) (postMetric F.observation t)
  let μ := riemannianVolumeMeasure ThreeModel (postStage F.observation t).Carrier b
  let _ : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace b
  have htot : ENNReal.ofReal (2 / 3) * ballVolume (C.model i).metric (C.model i).basepoint 1 ≤ μ univ :=
    himg.trans (measure_mono (subset_univ _))
  rw [← postMetric_volume_eq_rescaled F.observation t]
  have hreal := ENNReal.toReal_mono (measure_ne_top μ univ) htot
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2 / 3)] using hreal

/-- If total rescaled volume tends to zero, the actual persistent family has
no hyperbolic model. -/
theorem persistent_cores_empty_of_zero_limit (C : PersistentHyperbolicCores F K)
    (h : Tendsto F.observation.rescaledSliceVolume atTop (𝓝 0)) : C.count = 0 := by
  by_contra hn
  let i : Fin C.count := ⟨0, Nat.pos_of_ne_zero hn⟩
  have hv := persistent_core_volume_floor C i h
  exact (not_le_of_gt (mul_pos (by norm_num : (0 : ℝ) < 2 / 3)
    (hyperbolic_base_ball_positive (C.model i)))) hv

/-- With no persistent hyperbolic core, the coverage of late thick points
forces every finite curvature-radius ball on every sufficiently late output
slice to have the stated small volume ratio. Event times are included. -/
theorem zero_limit_forces_all_finite_curvature_radii_thin (C : PersistentHyperbolicCores F K)
    (h : Tendsto F.observation.rescaledSliceVolume atTop (𝓝 0)) {w : ℝ} (hw : 0 < w) :
    ∃ B : ℝ, ∃ hB : C.start ≤ B, ∀ t (ht : B ≤ t),
      let b := scaleMetric t⁻¹ (inv_pos.mpr (C.start_pos.trans_le (hB.trans ht)))
        (postMetric F.observation t)
      ∀ (x : (postStage F.observation t).Carrier) (r : ℝ), 0 < r →
        curvatureRadius b x = ENNReal.ofReal r → ballVolume b x r < ENNReal.ofReal (w * r ^ 3) := by
  obtain ⟨B, hB⟩ := C.accuracy_decay w hw
  have hempty := persistent_cores_empty_of_zero_limit C h
  refine ⟨max C.start B, le_max_left _ _, ?_⟩
  intro t ht b x r hr hR
  by_contra! hvol
  have hs := (le_max_left C.start B).trans ht
  have ha := (hB t ((le_max_right C.start B).trans ht)).le
  have hm : ENNReal.ofReal (C.accuracy t * r ^ 3) ≤ ballVolume b x r :=
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ha (pow_nonneg hr.le 3))).trans hvol
  obtain ⟨i, _⟩ := C.thick_covered t hs x r hr hR hm
  exact Fin.elim0 (Fin.cast hempty i)

/-- The late cut family pairs precisely its cut tori with model cusp
boundaries. A zero limiting total volume leaves that list empty on every
sufficiently late component. -/
theorem zero_limit_leaves_no_cusp_tori {slices : ℕ → RegularSlice F.observation}
    (L : LateCutFamily F K slices) (h : Tendsto F.observation.rescaledSliceVolume atTop (𝓝 0))
    (j : ℕ) (hj : L.first ≤ j) (C : ConnectedComponents (slices j).stage.Carrier) :
    (L.decomposition j C).boundary.count = 0 := by
  have hempty := persistent_cores_empty_of_zero_limit L.cores h
  by_contra hn
  let i : Fin (L.decomposition j C).boundary.count := ⟨0, Nat.pos_of_ne_zero hn⟩
  exact Fin.elim0 (Fin.cast hempty (L.port j hj ⟨C, i⟩).1)

end RicciFlowStacksProject
end

section
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open GC.LongTime
open scoped Manifold ContDiff Topology ENNReal BigOperators

namespace RicciFlowStacksProject
universe u
variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : GC.Interface.RawSurgery P g} {K : ℕ}

private local instance (P : OrientedThreeStage.{u}) : MeasurableSpace P.Carrier := borel P.Carrier
private local instance (P : OrientedThreeStage.{u}) : BorelSpace P.Carrier := ⟨rfl⟩
private local instance (Y : FiniteVolumeHyperbolicModel.{u}) : MeasurableSpace Y.Carrier := borel Y.Carrier
private local instance (Y : FiniteVolumeHyperbolicModel.{u}) : BorelSpace Y.Carrier := ⟨rfl⟩

/-- The density factor from the inverse lower quadratic-form comparison in
dimension three. It tends to one as the metric error goes to zero. -/
def coreDensityFactor (a : ℝ) : ℝ := Real.sqrt (((1 - a)⁻¹) ^ (3 : ℕ))

private theorem persistent_mapBall_injective (C : PersistentHyperbolicCores F K) (i : Fin C.count)
    {t : ℝ} (ht : C.start ≤ t) : Function.Injective (C.mapBall_BD i t ht) := by
  intro x y hxy
  let ex : C.domain i t := ⟨x.val, C.advertised_ball i t ht x.2⟩
  let ey : C.domain i t := ⟨y.val, C.advertised_ball i t ht y.2⟩
  have he : ex = ey := (C.embedding i t ht).isEmbedding.injective hxy
  have hv : ex.val = ey.val := congrArg (fun z : C.domain i t => z.val) he
  exact Subtype.ext hv

/-- A measurable region in an advertised model ball has volume at most the
chart density factor times the volume of its actual transported image. -/
theorem persistent_region_volume_le (C : PersistentHyperbolicCores F K) (i : Fin C.count)
    {t : ℝ} (ht : C.start ≤ t) (ha : C.accuracy t < 1)
    (S : Set (C.model i).Carrier) (hS : MeasurableSet S)
    (hin : S ⊆ (C.ballOpen_BD i t : Set (C.model i).Carrier)) :
    riemannianVolumeMeasure ThreeModel (C.model i).Carrier (C.model i).metric S ≤
      ENNReal.ofReal (coreDensityFactor (C.accuracy t)) *
        riemannianVolumeMeasure ThreeModel (postStage F.observation t).Carrier
          (scaleMetric t⁻¹ (inv_pos.mpr (C.start_pos.trans_le ht)) (postMetric F.observation t))
          (C.map i t ht '' S) := by
  let U := C.ballOpen_BD i t
  let _ : MeasurableSpace U := borel U
  let _ : BorelSpace U := ⟨rfl⟩
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen ThreeModel U.isOpen)
  let b := scaleMetric t⁻¹ (inv_pos.mpr (C.start_pos.trans_le ht)) (postMetric F.observation t)
  let φ := C.mapBall_BD i t ht
  let p := C.pulledMetric_BD i t ht ha
  let A : Set U := Subtype.val ⁻¹' S
  have hA : MeasurableSet A := hS.preimage continuous_subtype_val.measurable
  have hφ (x : U) (v w : TangentSpace ThreeModel x) :
      p.inner x v w = b.inner (φ x) (mfderiv ThreeModel ThreeModel φ x v)
        (mfderiv ThreeModel ThreeModel φ x w) := by
    change _ = t⁻¹ * (postMetric F.observation t).inner (φ x) _ _
    rw [C.pulledMetric_inner_BD, C.mfderiv_mapBall_apply_BD, C.mfderiv_mapBall_apply_BD]
    rfl
  have himg : φ '' A = C.map i t ht '' S := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.val,hx,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hin hx⟩,hx,rfl⟩
  have hvol := Geometry.Measure.riemannianVolumeMeasure_image_eq_of_injective_local_isometry
    p b φ (C.isLocalDiffeomorph_mapBall_BD i t ht ha) (persistent_mapBall_injective C i ht) hφ hA
  rw [himg] at hvol
  have hmodel := Geometry.Measure.riemannianVolumeMeasure_restrictOpen_preimage_of_subset
    (C.model i).metric U hS hin
  have hpos : 0 < 1 - C.accuracy t := sub_pos.mpr ha
  have hcomp (x : U) (_ : x ∈ A) (v : TangentSpace ThreeModel x) :
      (C.refMetric_BD i t).inner x v v ≤ (1 - C.accuracy t)⁻¹ * p.inner x v v := by
    rw [inv_mul_eq_div, le_div_iff₀ hpos, mul_comm]
    exact (C.pulledMetric_comparison_BD i t ht ha x v).1
  have hcompare := PDE.RicciFlow.Perelman.KappaSolutions.riemannianVolumeMeasure_le_on
    p (C.refMetric_BD i t) hA (inv_pos.mpr hpos) hcomp
  apply le_trans hmodel.symm.le
  simpa only [hvol, finrank_euclideanSpace_fin, coreDensityFactor] using hcompare

/-- All model balls of the same finite radius have pairwise disjoint
images in the one observed metric. The common density factor multiplies
the observed total just once. -/
theorem sum_model_balls_le_scaled_slice (C : PersistentHyperbolicCores F K) (t : Ioi (0 : ℝ))
    (ht : C.start ≤ (t : ℝ)) (ha : C.accuracy t < 1) {R : ℝ}
    (hR : R ≤ (C.accuracy t)⁻¹) :
    ∑ i : Fin C.count, ballVolume (C.model i).metric (C.model i).basepoint R ≤
      ENNReal.ofReal (coreDensityFactor (C.accuracy t) * F.observation.rescaledSliceVolume t) := by
  classical
  let S := fun i : Fin C.count => riemannianBallOf (C.model i).metric (C.model i).basepoint R
  let images := fun i : Fin C.count => C.map i t ht '' S i
  let b := scaleMetric (t : ℝ)⁻¹ (inv_pos.mpr t.2) (postMetric F.observation t)
  let μ := riemannianVolumeMeasure ThreeModel (postStage F.observation t).Carrier b
  let _ : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace b
  have hin (i : Fin C.count) : S i ⊆ (C.ballOpen_BD i t : Set _) := riemannianBallOf_mono _ _ hR
  have hdis : ((Finset.univ : Finset (Fin C.count)) : Set (Fin C.count)).PairwiseDisjoint images := by
    intro i _ j _ hij
    exact (C.disjoint t ht hij).mono
      (image_mono ((hin i).trans (C.advertised_ball i t ht)))
      (image_mono ((hin j).trans (C.advertised_ball j t ht)))
  have hmeas (i : Fin C.count) (_ : i ∈ (Finset.univ : Finset (Fin C.count))) :
      MeasurableSet (images i) := by
    let U := C.ballOpen_BD i t
    let A : Set U := Subtype.val ⁻¹' S i
    have hA : IsOpen A := (isOpen_riemannianBallOf _ _ _).preimage continuous_subtype_val
    have hEq : C.mapBall_BD i t ht '' A = images i := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨x.val,hx,rfl⟩
      · rintro ⟨x,hx,rfl⟩
        exact ⟨⟨x,hin i hx⟩,hx,rfl⟩
    rw [← hEq]
    exact ((C.isLocalDiffeomorph_mapBall_BD i t ht ha).isOpenMap A hA).measurableSet
  have hsum : ∑ i, μ (images i) ≤ μ univ := by
    rw [← measure_biUnion_finset hdis hmeas]
    exact measure_mono (subset_univ _)
  have htot : μ univ = ENNReal.ofReal (F.observation.rescaledSliceVolume t) := by
    rw [← postMetric_volume_eq_rescaled F.observation t, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  calc
    _ ≤ ∑ i : Fin C.count, ENNReal.ofReal (coreDensityFactor (C.accuracy t)) * μ (images i) := by
      exact Finset.sum_le_sum fun i _ => persistent_region_volume_le C i ht ha (S i)
        (isOpen_riemannianBallOf _ _ _).measurableSet (hin i)
    _ = ENNReal.ofReal (coreDensityFactor (C.accuracy t)) * ∑ i, μ (images i) := by
      rw [Finset.mul_sum]
    _ ≤ ENNReal.ofReal (coreDensityFactor (C.accuracy t)) * μ univ := by gcongr
    _ = _ := by rw [htot, ENNReal.ofReal_mul (show 0 ≤ coreDensityFactor _ from Real.sqrt_nonneg _)]


/-- The chart accuracy of the actual persistent family tends to zero as
the positive time of the observation tends to infinity. -/
theorem persistent_accuracy_tendsto_zero (C : PersistentHyperbolicCores F K) :
    Tendsto (fun t : Ioi (0 : ℝ) => C.accuracy t) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [eventually_ge_atTop (⟨C.start,C.start_pos⟩ : Ioi (0 : ℝ))] with t ht
    exact ha.trans (C.accuracy_pos t ht)
  · intro b hb
    obtain ⟨B,hB⟩ := C.accuracy_decay b hb
    let T : Ioi (0 : ℝ) := ⟨max C.start B, C.start_pos.trans_le (le_max_left _ _)⟩
    filter_upwards [eventually_ge_atTop T] with t ht
    exact hB t ((le_max_right _ _).trans ht)

/-- At any fixed positive radius the total volume of all the model balls
is bounded by the limiting volume of the rescaled flow. -/
theorem sum_model_balls_le_limit (C : PersistentHyperbolicCores F K) {V : ℝ}
    (h : Tendsto F.observation.rescaledSliceVolume atTop (𝓝 V)) (R : ℝ) :
    ∑ i : Fin C.count, ballVolume (C.model i).metric (C.model i).basepoint R ≤ ENNReal.ofReal V := by
  have hz := persistent_accuracy_tendsto_zero C
  have hfac : Tendsto (fun t : Ioi (0 : ℝ) => coreDensityFactor (C.accuracy t)) atTop (𝓝 1) := by
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hz
    have hi := hsub.inv₀ (by norm_num)
    have hp := hi.pow 3
    simpa only [Function.comp_apply, sub_zero, inv_one, one_pow, Real.sqrt_one, coreDensityFactor] using
      hp.sqrt
  have hlim : Tendsto (fun t : Ioi (0 : ℝ) =>
      ENNReal.ofReal (coreDensityFactor (C.accuracy t) * F.observation.rescaledSliceVolume t))
      atTop (𝓝 (ENNReal.ofReal V)) := by
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (by simpa using hfac.mul h)
  apply ge_of_tendsto hlim
  let A : ℝ := max R 1 + 1
  have hA : 1 < A := by dsimp [A]; linarith [le_max_right R 1]
  have hstart := eventually_ge_atTop (⟨C.start,C.start_pos⟩ : Ioi (0 : ℝ))
  have hsmall := (tendsto_order.mp hz).2 A⁻¹ (inv_pos.mpr (by linarith))
  filter_upwards [hstart, hsmall] with t ht ha
  have hx : A ≤ (C.accuracy t)⁻¹ := (le_inv_comm₀ (by linarith) (C.accuracy_pos t ht)).2 ha.le
  apply sum_model_balls_le_scaled_slice C t ht
  · exact ha.trans (inv_lt_one_of_one_lt₀ hA)
  · exact (show R ≤ A by dsimp [A]; linarith [le_max_left R 1]).trans hx

/-- Integer balls centered at a model's marked point exhaust its true
Riemannian volume. Connectedness gives finite intrinsic distance to the mark. -/
theorem hyperbolic_model_ball_exhaustion (Y : FiniteVolumeHyperbolicModel.{u}) :
    Tendsto (fun n : ℕ => ballVolume Y.metric Y.basepoint n) atTop
      (𝓝 (riemannianVolumeMeasure ThreeModel Y.Carrier Y.metric univ)) := by
  let _ : TopologicalSpace.MetrizableSpace Y.Carrier := Manifold.metrizableSpace ThreeModel Y.Carrier
  let μ := riemannianVolumeMeasure ThreeModel Y.Carrier Y.metric
  let B := fun n : ℕ => riemannianBallOf Y.metric Y.basepoint n
  have hm : Monotone B := fun i j hij => riemannianBallOf_mono _ _ (by exact_mod_cast hij)
  have he : (⋃ n, B n) = univ := by
    apply Set.eq_univ_of_forall
    intro y
    let d := riemannianEDistOf Y.metric Y.basepoint y
    have hd : d ≠ ⊤ := riemannianEDistOf_ne_top_of_preconnected Y.metric _ _
    obtain ⟨n, hn⟩ := exists_nat_gt d.toReal
    apply Set.mem_iUnion.mpr ⟨n, ?_⟩
    change d < ENNReal.ofReal n
    rw [← ENNReal.ofReal_toReal hd]
    exact ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt hn) |>.mpr hn
  have h := tendsto_measure_iUnion_atTop (μ := μ) hm
  rwa [he] at h

/-- The total volume of the entire persistent hyperbolic models, including
all their cusp ends, is at most the limiting total rescaled volume of the
same flow. -/
theorem sum_persistent_model_volumes_le (C : PersistentHyperbolicCores F K) {V : ℝ}
    (h : Tendsto F.observation.rescaledSliceVolume atTop (𝓝 V)) :
    ∑ i : Fin C.count, riemannianVolumeMeasure ThreeModel (C.model i).Carrier
      (C.model i).metric univ ≤ ENNReal.ofReal V := by
  exact le_of_tendsto' (tendsto_finsetSum Finset.univ
    (fun i _ => hyperbolic_model_ball_exhaustion (C.model i))) (fun n => sum_model_balls_le_limit C h n)

/-- The two distinct persistent models in the two-observer picture are
both charged to the same limiting rescaled volume. Other cores may occur. -/
theorem two_persistent_model_volumes_le (C : PersistentHyperbolicCores F K)
    (i j : Fin C.count) (hij : i ≠ j) {V : ℝ}
    (h : Tendsto F.observation.rescaledSliceVolume atTop (𝓝 V)) :
    riemannianVolumeMeasure ThreeModel (C.model i).Carrier (C.model i).metric univ +
      riemannianVolumeMeasure ThreeModel (C.model j).Carrier (C.model j).metric univ ≤
      ENNReal.ofReal V := by
  classical
  let m := fun k : Fin C.count =>
    riemannianVolumeMeasure ThreeModel (C.model k).Carrier (C.model k).metric univ
  calc
    m i + m j = ∑ k ∈ ({i, j} : Finset (Fin C.count)), m k := by simp [hij]
    _ ≤ ∑ k : Fin C.count, m k := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ _ := sum_persistent_model_volumes_le C h

/-- A common positive model volume gives an explicit integer bound on
the number of persistent models in this family. -/
theorem persistent_core_count_le_floor (C : PersistentHyperbolicCores F K) {V c : ℝ}
    (h : Tendsto F.observation.rescaledSliceVolume atTop (𝓝 V)) (hc : 0 < c)
    (hfloor : ∀ i : Fin C.count, ENNReal.ofReal c ≤ riemannianVolumeMeasure ThreeModel
      (C.model i).Carrier (C.model i).metric univ) : C.count ≤ ⌊V / c⌋₊ := by
  have hv : 0 ≤ V := ge_of_tendsto h (Eventually.of_forall (fun _ => ENNReal.toReal_nonneg))
  have hsum := (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin C.count)))
    (fun i _ => hfloor i)).trans (sum_persistent_model_volumes_le C h)
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hc.le, ENNReal.toReal_ofReal hv] at hreal
  exact (Nat.le_floor_iff (div_nonneg hv hc.le)).2 ((le_div_iff₀ hc).2 hreal)

/-- A single positive constant works for every persistent family of every
such flow. The geometric input producing the constant is the dimension-three
Margulis theorem at sectional curvature −1/4. -/
theorem uniform_persistent_core_count :
    ∃ c : ℝ, 0 < c ∧ ∀ {P : OrientedThreeStage.{u}} {g : P.Metric}
      {F : GC.Interface.RawSurgery P g} {K : ℕ} (C : PersistentHyperbolicCores F K) {V : ℝ},
      Tendsto F.observation.rescaledSliceVolume atTop (𝓝 V) → C.count ≤ ⌊V / c⌋₊ := by
  obtain ⟨a,c,ha,hc,hfloor⟩ := Ch11.External.exists_thick_ball_volume_lower_C12X.{u}
  refine ⟨c, hc, ?_⟩
  intro P g F K C V h
  apply persistent_core_count_le_floor C h hc
  intro i
  obtain ⟨x,hx⟩ := hfloor (C.model i)
  have hself : x ∈ riemannianBallOf (C.model i).metric x a := by
    change riemannianEDistOf _ _ _ < ENNReal.ofReal a
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr ha
  exact (hx x hself).trans (measure_mono (subset_univ _))

end RicciFlowStacksProject
end

section
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open DifferentialGeometry.Integral.Measure
open scoped ENNReal BigOperators
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open GC.LongTime RicciFlow.Geometrization.HamiltonCuspDisk

namespace RicciFlowStacksProject
universe u

/-- One global surgery flow starting at the prescribed metric supports the cap
volume accounting, the limiting normalized volume, and the incompressible late
cusp tori on every sequence of surviving regular slices. -/
theorem exists_surgery_with_volume_limit_and_incompressible_cusps
    (P : OrientedThreeStage.{u}) (g : P.Metric) :
    ∃ (δ : ℝ → ℝ) (F : GC.Interface.RawSurgery P g) (E : Ch11.EnhancedSurgeryProfileFull_C11F F δ),
      AntitoneOn δ (Ici 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧
      (∀ b (hb : 0 ≤ b), compactCapVolume (F.observation.observe b hb)) ∧
      (let c := E.toAnalyticSurgeryProfile.scalarShift
       Antitone (F.observation.normalizedVolumeCurve c) ∧
         Tendsto F.observation.rescaledSliceVolume atTop
           (𝓝 (⨅ t : ℝ, F.observation.normalizedVolumeCurve c t))) ∧
      ∀ (K : ℕ), lateDerivativeOrder ≤ K → ∀ slices : ℕ → RegularSlice F.observation,
        (∀ j : ℕ, (j : ℝ) < (slices j).time) → (∀ j : ℕ, Nonempty (slices j).stage.Carrier) →
        ∃ L : LateCutFamily F K slices,
          (∀ j : ℕ, L.first ≤ j → ∀ C : ConnectedComponents (slices j).stage.Carrier,
            (L.decomposition j C).reconstructionAtlas.Incompressible (L.decomposition j C).reconstruction) ∧
          (∑ i : Fin L.cores.count, riemannianVolumeMeasure ThreeModel (L.cores.model i).Carrier
            (L.cores.model i).metric univ ≤ ENNReal.ofReal
              (⨅ t : ℝ, F.observation.normalizedVolumeCurve E.toAnalyticSurgeryProfile.scalarShift t)) ∧
          ((⨅ t : ℝ, F.observation.normalizedVolumeCurve E.toAnalyticSurgeryProfile.scalarShift t) = 0 →
            L.cores.count = 0 ∧ ∀ j : ℕ, L.first ≤ j →
              ∀ C : ConnectedComponents (slices j).stage.Carrier, (L.decomposition j C).boundary.count = 0) := by
  obtain ⟨δ, F, E, ha, hd, hcap, hvol⟩ := exists_enhanced_surgery_with_cap_volume P g
  refine ⟨δ, F, E, ha, hd, hcap, hvol, ?_⟩
  intro K hK slices htimes hne
  obtain ⟨L⟩ := Ch11.exists_late_cut_family_of_enhanced_C11M F K hK δ ⟨E⟩ hd slices htimes hne
  refine ⟨L, fun j hj C s x =>
    cusp_incompressible_via_fixed_meridian hK E.toAnalyticSurgeryProfile hd L j hj C s x,
    sum_persistent_model_volumes_le L.cores hvol.2, ?_⟩
  intro hzero
  have h := hvol.2
  rw [hzero] at h
  exact ⟨persistent_cores_empty_of_zero_limit L.cores h, zero_limit_leaves_no_cusp_tori L h⟩

end RicciFlowStacksProject
end

section
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology GC.LongTime
open RicciFlow.Geometrization.HamiltonCuspDisk

namespace RicciFlowStacksProject
universe u

/-- Arbitrarily late nonempty regular slices are equivalent to nonemptiness of
every observed slice, even on the output side of a surgery event. -/
theorem arbitrarily_late_nonempty_iff_all_observations {P : OrientedThreeStage.{u}} {g : P.Metric}
    (T : ObservationTower P g) :
    hasArbitrarilyLateNonemptySlices T ↔
      ∀ t (ht : 0 ≤ t),
        let H := T.observe t ht
        Nonempty (H.stage (Fin.last H.eventCount)).Carrier := by
  constructor
  · intro h t ht H
    by_contra hn
    obtain ⟨s, hts, hs⟩ := h t
    have hempty := (T.empty_stage_persists_without_further_events ht
      (not_nonempty_iff.mp hn) s.time hts.le).1
    exact not_nonempty_iff.mpr hempty hs
  · intro h B
    obtain ⟨s, hBs⟩ := exists_regular_slice_after T B
    exact ⟨s, hBs, h s.time s.positive.le⟩

/-- The extinction and survival routes can be selected on the very same
enhanced flow. In the first branch all later observed stages are empty.
In the second the chosen sequence actually exists and each sufficiently
late component has the stated torus inclusions. -/
theorem empty_tail_or_late_incompressible_cusps {P : OrientedThreeStage.{u}} {g : P.Metric}
    {δ : ℝ → ℝ} {F : GC.Interface.RawSurgery P g} (E : Ch11.EnhancedSurgeryProfileFull_C11F F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (K : ℕ) (hK : lateDerivativeOrder ≤ K) :
    (∃ s : RegularSlice F.observation, IsEmpty s.stage.Carrier ∧
      (∀ b (hsb : s.time ≤ b),
        let H := F.observation.observe b (s.positive.le.trans hsb)
        IsEmpty (H.stage (Fin.last H.eventCount)).Carrier ∧
          H.eventCount = (F.observation.observe s.time s.positive.le).eventCount) ∧
      (⨅ t : ℝ, F.observation.normalizedVolumeCurve E.toAnalyticSurgeryProfile.scalarShift t) = 0) ∨
    (∀ t (ht : 0 ≤ t),
      let H := F.observation.observe t ht
      Nonempty (H.stage (Fin.last H.eventCount)).Carrier) ∧
    ∃ slices : ℕ → RegularSlice F.observation, (∀ j : ℕ, (j : ℝ) < (slices j).time) ∧
      (∀ j : ℕ, Nonempty (slices j).stage.Carrier) ∧
      ∃ L : LateCutFamily F K slices, ∀ j : ℕ, L.first ≤ j →
        ∀ C : ConnectedComponents (slices j).stage.Carrier,
          (L.decomposition j C).reconstructionAtlas.Incompressible (L.decomposition j C).reconstruction := by
  rcases empty_slice_or_arbitrarily_late F.observation with ⟨s, hs⟩ | hlate
  · exact Or.inl ⟨s, hs, F.observation.empty_stage_persists_without_further_events s.positive.le hs,
      F.observation.infimum_normalizedVolumeCurve_of_empty E.toAnalyticSurgeryProfile.scalarShift_pos
        s.positive.le hs⟩
  · choose slices ht hne using fun j : ℕ => hlate (j : ℝ)
    obtain ⟨L⟩ := Ch11.exists_late_cut_family_of_enhanced_C11M F K hK δ ⟨E⟩ hdec slices ht hne
    exact Or.inr ⟨(arbitrarily_late_nonempty_iff_all_observations F.observation).1 hlate,
      slices, ht, hne, L, fun j hj C s x =>
      cusp_incompressible_via_fixed_meridian hK E.toAnalyticSurgeryProfile hdec L j hj C s x⟩

end RicciFlowStacksProject
end

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open GC.LongTime
open scoped Manifold ContDiff Topology ENNReal BigOperators

namespace RicciFlowStacksProject
universe u
variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : GC.Interface.RawSurgery P g} {K : ℕ}

private local instance (P : OrientedThreeStage.{u}) : MeasurableSpace P.Carrier := borel P.Carrier
private local instance (P : OrientedThreeStage.{u}) : BorelSpace P.Carrier := ⟨rfl⟩
private local instance (Y : FiniteVolumeHyperbolicModel.{u}) : MeasurableSpace Y.Carrier := borel Y.Carrier
private local instance (Y : FiniteVolumeHyperbolicModel.{u}) : BorelSpace Y.Carrier := ⟨rfl⟩

/-- The actual measure of the observed post-stage, with metric divided by
positive time. This convention includes the output at a surgery event. -/
def rescaledPostMeasure (T : ObservationTower P g) (t : Ioi (0 : ℝ)) : Measure (postStage T t).Carrier :=
  riemannianVolumeMeasure ThreeModel (postStage T t).Carrier
    (scaleMetric (t : ℝ)⁻¹ (inv_pos.mpr t.2) (postMetric T t))

instance (T : ObservationTower P g) (t : Ioi (0 : ℝ)) : IsFiniteMeasure (rescaledPostMeasure T t) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _


private theorem eventually_chart_controls_radius (C : PersistentHyperbolicCores F K) (R : ℝ) :
    ∀ᶠ t : Ioi (0 : ℝ) in atTop,
      C.start ≤ (t : ℝ) ∧ C.accuracy t < 1 ∧ R ≤ (C.accuracy t)⁻¹ := by
  let A : ℝ := max R 1 + 1
  have hA : 1 < A := by dsimp [A]; linarith [le_max_right R 1]
  have hs := eventually_ge_atTop (⟨C.start,C.start_pos⟩ : Ioi (0 : ℝ))
  have ha := (tendsto_order.mp (persistent_accuracy_tendsto_zero C)).2 A⁻¹ (inv_pos.mpr (by linarith))
  filter_upwards [hs, ha] with t ht h
  have hx : A ≤ (C.accuracy t)⁻¹ := (le_inv_comm₀ (by linarith) (C.accuracy_pos t ht)).2 h.le
  exact ⟨ht, h.trans (inv_lt_one_of_one_lt₀ hA),
    (show R ≤ A by dsimp [A]; linarith [le_max_left R 1]).trans hx⟩

/-- The upper quadratic-form comparison gives a matching upper bound for
the volume of a measurable region's transported image. -/
theorem persistent_region_image_volume_le (C : PersistentHyperbolicCores F K) (i : Fin C.count)
    {t : ℝ} (ht : C.start ≤ t) (ha : C.accuracy t < 1)
    (S : Set (C.model i).Carrier) (hS : MeasurableSet S)
    (hin : S ⊆ (C.ballOpen_BD i t : Set (C.model i).Carrier)) :
    riemannianVolumeMeasure ThreeModel (postStage F.observation t).Carrier
      (scaleMetric t⁻¹ (inv_pos.mpr (C.start_pos.trans_le ht)) (postMetric F.observation t))
      (C.map i t ht '' S) ≤ ENNReal.ofReal (Real.sqrt ((1 + C.accuracy t) ^ (3 : ℕ))) *
        riemannianVolumeMeasure ThreeModel (C.model i).Carrier (C.model i).metric S := by
  let U := C.ballOpen_BD i t
  let _ : MeasurableSpace U := borel U
  let _ : BorelSpace U := ⟨rfl⟩
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen ThreeModel U.isOpen)
  let b := scaleMetric t⁻¹ (inv_pos.mpr (C.start_pos.trans_le ht)) (postMetric F.observation t)
  let φ := C.mapBall_BD i t ht
  let p := C.pulledMetric_BD i t ht ha
  let A : Set U := Subtype.val ⁻¹' S
  have hA : MeasurableSet A := hS.preimage continuous_subtype_val.measurable
  have hφ (x : U) (v w : TangentSpace ThreeModel x) :
      p.inner x v w = b.inner (φ x) (mfderiv ThreeModel ThreeModel φ x v)
        (mfderiv ThreeModel ThreeModel φ x w) := by
    change _ = t⁻¹ * (postMetric F.observation t).inner (φ x) _ _
    rw [C.pulledMetric_inner_BD, C.mfderiv_mapBall_apply_BD, C.mfderiv_mapBall_apply_BD]
    rfl
  have hinj : Function.Injective φ := by
    intro x y hxy
    let ex : C.domain i t := ⟨x.val, C.advertised_ball i t ht x.2⟩
    let ey : C.domain i t := ⟨y.val, C.advertised_ball i t ht y.2⟩
    have he : ex = ey := (C.embedding i t ht).isEmbedding.injective hxy
    exact Subtype.ext (congrArg (fun z : C.domain i t => z.val) he)
  have himg : φ '' A = C.map i t ht '' S := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.val,hx,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hin hx⟩,hx,rfl⟩
  have hvol := Geometry.Measure.riemannianVolumeMeasure_image_eq_of_injective_local_isometry
    p b φ (C.isLocalDiffeomorph_mapBall_BD i t ht ha) hinj hφ hA
  rw [himg] at hvol
  have hmodel := Geometry.Measure.riemannianVolumeMeasure_restrictOpen_preimage_of_subset
    (C.model i).metric U hS hin
  have hpos : 0 < 1 + C.accuracy t := by linarith [C.accuracy_pos t ht]
  have hcomp := PDE.RicciFlow.Perelman.KappaSolutions.riemannianVolumeMeasure_le_on
    (C.refMetric_BD i t) p hA hpos (fun x _ v => (C.pulledMetric_comparison_BD i t ht ha x v).2)
  rw [← hmodel]
  simpa only [hvol, finrank_euclideanSpace_fin] using hcomp


/-- Sum of the full real model volumes, including all cusp ends. -/
def persistentModelVolumeSum (C : PersistentHyperbolicCores F K) : ℝ :=
  ∑ i : Fin C.count, (riemannianVolumeMeasure ThreeModel (C.model i).Carrier
    (C.model i).metric univ).toReal


/-- The changing radius supplied in the persistent charts tends to infinity
with the observation time. -/
theorem advertised_radius_tendsto_atTop (C : PersistentHyperbolicCores F K) :
    Tendsto (fun t : Ioi (0 : ℝ) => (C.accuracy t)⁻¹) atTop atTop :=
  tendsto_atTop.mpr (fun R => (eventually_chart_controls_radius C R).mono (fun _ ht => ht.2.2))


end RicciFlowStacksProject
end

/-
The eight declarations ending in `_with_buffered_cusp_levels` adapt proofs from
https://github.com/qinz1yang/differential-geometry at commit
bafefb7ce5ce7e40417641d67e6e95727b7bba1f. Their original declarations,
relative to DifferentialGeometry/Geometry/Flow/RicciFlow/LongTime/, are:
  Ch12/LateCutAssemblyReal_S31.lean, exists_late_cut_family_assembly_S31
  Ch12/LateThinSide_O17.lean, exists_late_cut_family_thin_O17
  Ch12/AmbientSliceThin_O17.lean, exists_late_cut_family_of_cores_v2_O17
  Ch12/LateCutFamilyOfCoresV3_S47.lean, exists_late_cut_family_of_cores_v3_S47
  Ch12/LateCutFamilyOfCoresV4_S59.lean, exists_late_cut_family_of_cores_v4_S59
  Ch12/LateCutFamilyOfCoresV5_S69.lean, exists_late_cut_family_of_cores_v5_S69
  Ch12/A09Final_S153.lean, A09_of_supplies_S153
  Ch11/WR/A09OfEnhancedC11M.lean, exists_late_cut_family_of_enhanced_C11M
The changes keep the chosen reference cusps, depth, lower depth bound and
inner ball witness and original buffered chart data through construction and existence. The upstream material is licensed under the Apache License, Version
2.0, reproduced in this source.
-/

/-
The strengthened construction below adapts the listed files of Ziyang Qin and the
DifferentialGeometry contributors, revision bafefb7ce5ce7e40417641d67e6e95727b7bba1f,
under the Apache License, Version 2.0. Changes by the Ricci Flow Stacks Project
contributors retain the inner balls and coherent cusp depths in that same family. The
underlying cut construction and geometric parameters are preserved.
-/

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.PDE.RicciFlow.Surgery.Topology GC.LongTime
open scoped Manifold

namespace RicciFlowStacksProject
universe u

/-- Every sufficiently late compact truncation retains the closed ball of
half the advertised chart radius. This expresses the inner containment
in the actual choice of the native cut levels. -/
def RetainsInnerHalfBalls {P : OrientedThreeStage.{u}} {g : P.Metric} {F : GC.Interface.RawSurgery P g}
    {K : ℕ} {slices : ℕ → RegularSlice F.observation} (L : LateCutFamily F K slices) : Prop :=
  ∀ j, L.first ≤ j → ∀ i : Fin L.cores.count,
    riemannianClosedBallOf (L.cores.model i).metric (L.cores.model i).basepoint
      ((L.cores.accuracy (slices j).time)⁻¹ / 2) ⊆ interior (range (L.truncation j i).inclusion)

/-- All the cuts are parallel horotori in the cusps of one fixed model
truncation per persistent core. The native construction supplies their common
depth and a quantitative lower bound in terms of the chart accuracy. -/
structure CuspCutLevels {P : OrientedThreeStage.{u}} {g : P.Metric} {F : GC.Interface.RawSurgery P g}
    {K : ℕ} {slices : ℕ → RegularSlice F.observation} (L : LateCutFamily F K slices) where
  base : ∀ i : Fin L.cores.count, DifferentialGeometry.Geometry.Hyperbolic.HyperbolicTruncation (L.cores.model i)
  depth : ℕ → ℝ
  two_le : ∀ j, 2 ≤ depth j
  radius_le : ∀ j, (L.cores.accuracy (slices j).time)⁻¹ / 2 ≤ depth j
  atLevel : ∀ j i, L.truncation j i = GC.LongTime.Ch12.truncationAtLevel_C1 (base i) (two_le j)

/-- The same chart family used to make the cuts extends over balls twice its
advertised radius, with the native derivative error bounds on that extension. -/
def HasBufferedCutCharts {P : OrientedThreeStage.{u}} {g : P.Metric} {F : GC.Interface.RawSurgery P g}
    {K : ℕ} {slices : ℕ → RegularSlice F.observation} (L : LateCutFamily F K slices) : Prop :=
  ∃ B : GC.LongTime.Ch12.BufferedPersistentCores F (K+4), B.toCores = L.cores

end RicciFlowStacksProject
end

section
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Curvature
open GC.Endpoint GC.GraphManifold DifferentialGeometry.Geometry.Hyperbolic Set
open GC.Topology GC.LongTime
open scoped Manifold ContDiff ENNReal
namespace GC.LongTime.Ch12
universe u
variable {P : OrientedThreeStage.{u}} {g : P.Metric}

theorem exists_late_cut_family_assembly_S31_with_buffered_cusp_levels {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : GC.Interface.RawSurgery P g) (K : ℕ) (_hK : lateDerivativeOrder ≤ K) (δ : ℝ → ℝ)
    (_hadm : hasAnalyticAdmissibility F δ)
    (_hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (slices : ℕ → RegularSlice F.observation)
    (htimes : ∀ j : ℕ, (j : ℝ) < (slices j).time)
    (_hnonempty : ∀ j : ℕ, Nonempty (slices j).stage.Carrier)
    (B : BufferedPersistentCores F (K + 4))
    (base : ∀ i : Fin B.count, HyperbolicTruncation (B.model i)) (level : ℕ → ℝ)
    (two_le : ∀ j, 2 ≤ level j)
    (hball : ∀ j, ⌈B.start⌉₊ ≤ j → ∀ i (q : Fin (base i).count) (p : CuspHalfSpace),
      p.2.val 0 ≤ level j + 200 →
        (base i).cuspMap q p ∈ riemannianBallOf (B.model i).metric (B.model i).basepoint
          (2 * (B.accuracy (slices j).time)⁻¹))
    (hcore : ∀ j, ⌈B.start⌉₊ ≤ j → ∀ i : Fin B.count,
      Set.range (trunc_S24 B base level two_le j i).inclusion ⊆
        riemannianBallOf (B.model i).metric (B.model i).basepoint
          (B.accuracy (slices j).time)⁻¹)
    (hlevel : ∀ j, (B.accuracy (slices j).time)⁻¹ / 2 ≤ level j)
    (hinner : ∀ j, ⌈B.start⌉₊ ≤ j → ∀ i : Fin B.count,
      riemannianClosedBallOf (B.model i).metric (B.model i).basepoint
        ((B.accuracy (slices j).time)⁻¹ / 2) ⊆
          interior (Set.range (trunc_S24 B base level two_le j i).inclusion))
    -- thin side: the blocks of the real cut that avoid every core
    (thin : ∀ j (C : ConnectedComponents (slices j).stage.Carrier),
      Fin (realDec_S31 B base level two_le slices htimes hball j C).components.count → Prop)
    (hfin : ∀ j, ⌈B.start⌉₊ ≤ j → ∀ C i, thin j C i → ∀ p,
      curvatureRadius (cutMetric_S25 ((slices j).componentMetric C)
        (realDec_S31 B base level two_le slices htimes hball j C) i) p ≠ ⊤)
    (halt : ∀ w : ℝ, 0 < w → w < euclideanThreeUnitBallVolume →
      ∃ N : ℕ, ∀ j (hj : ⌈B.start⌉₊ ≤ j), N ≤ j →
        ∀ C (i : Fin (realDec_S31 B base level two_le slices htimes hball j C).components.count),
          (∀ c : Fin B.count,
            Disjoint
              ((fun x => (((realDec_S31 B base level two_le slices htimes hball j C).reconstruction.val
                  ((realDec_S31 B base level two_le slices htimes hball j C).boundary.quotientMap x)).val :
                    (slices j).stage.Carrier)) ''
                ((realDec_S31 B base level two_le slices htimes hball j C).carrier.pieceInterior
                  ((realDec_S31 B base level two_le slices htimes hball j C).components.piece i) :
                    Set _))
              ((fun x => sliceCast_CX4 (slices j)
                  (B.toCores.map c (slices j).time (ceil_le_time_S31 B slices htimes j hj)
                    ((trunc_S24 B base level two_le j c).inclusion x))) ''
                ((trunc_S24 B base level two_le j c).core.interior : Set _))) →
          (thin j C i ∧ hasThinVolumeGeometry
              ((realDec_S31 B base level two_le slices htimes hball j C).component i)
              (cutMetric_S25 ((slices j).componentMetric C)
                (realDec_S31 B base level two_le slices htimes hball j C) i) K w) ∨
            (¬ thin j C i ∧
              (((realDec_S31 B base level two_le slices htimes hball j C).component i).model.boundary
                  ((realDec_S31 B base level two_le slices htimes hball j C).component i).Carrier = ∅ ∧
                DifferentialGeometry.Geometry.Riemannian.SectionalBoundedBelow
                  (cutMetric_S25 ((slices j).componentMetric C)
                    (realDec_S31 B base level two_le slices htimes hball j C) i) 0))) :
    ∃ L : LateCutFamily F K slices, RicciFlowStacksProject.RetainsInnerHalfBalls L ∧ Nonempty (RicciFlowStacksProject.CuspCutLevels L) ∧ RicciFlowStacksProject.HasBufferedCutCharts L := by
  classical
  have hfirst : ∀ j, ⌈B.start⌉₊ ≤ j → B.start ≤ (slices j).time :=
    fun j hj => ceil_le_time_S31 B slices htimes j hj
  have hex : ∀ j, ∃ port : ⌈B.start⌉₊ ≤ j →
      (Σ C : ConnectedComponents (slices j).stage.Carrier,
        Fin (realDec_S31 B base level two_le slices htimes hball j C).boundary.count) ≃
          Σ i : Fin B.toCores.count, Fin (trunc_S24 B base level two_le j i).count,
      ∀ (hj : ⌈B.start⌉₊ ≤ j) C
        (b : Fin (realDec_S31 B base level two_le slices htimes hball j C).boundary.count) (x : Torus),
        sliceCast_CX4 (slices j)
          (B.toCores.map (port hj ⟨C, b⟩).1 (slices j).time (hfirst j hj)
            ((trunc_S24 B base level two_le j (port hj ⟨C, b⟩).1).cuspMap
              (port hj ⟨C, b⟩).2 (x, halfZero))) =
          ((realDec_S31 B base level two_le slices htimes hball j C).reconstructionAtlas.torusInPrime
            (realDec_S31 B base level two_le slices htimes hball j C).reconstruction b x).val := by
    intro j
    by_cases hj : ⌈B.start⌉₊ ≤ j
    · obtain ⟨port, hport⟩ := sliceDecompReal_S31
        (TruncatedCutData_IF4.ofBuffered_S19 B (hfirst j hj) base (level j) (two_le j) (hball j hj))
        (hfirst j hj) (slices j).stage (postStage_eq_sliceStage_CX4 (slices j))
        (realDec_S31 B base level two_le slices htimes hball j)
        (realDec_eq_S31 B base level two_le slices htimes hball j hj)
      exact ⟨fun _ => port, fun _ C b x => hport C b x⟩
    · exact ⟨fun h => absurd h hj, fun h => absurd h hj⟩
  choose port hport using hex
  refine ⟨{
    cores := B.toCores
    decomposition := realDec_S31 B base level two_le slices htimes hball
    metric := fun j C i => cutMetric_S25 ((slices j).componentMetric C)
      (realDec_S31 B base level two_le slices htimes hball j C) i
    induced := fun j C i => isInducedCutMetric_cutMetric_S25 ((slices j).componentMetric C)
      (realDec_S31 B base level two_le slices htimes hball j C) i
    thin := fun j C i => ∃ hj : ⌈B.start⌉₊ ≤ j, thin j C i ∧
      (∀ c : Fin B.count,
        Disjoint
          ((fun x => (((realDec_S31 B base level two_le slices htimes hball j C).reconstruction.val
              ((realDec_S31 B base level two_le slices htimes hball j C).boundary.quotientMap x)).val :
                (slices j).stage.Carrier)) ''
            ((realDec_S31 B base level two_le slices htimes hball j C).carrier.pieceInterior
              ((realDec_S31 B base level two_le slices htimes hball j C).components.piece i) :
                Set _))
          ((fun x => sliceCast_CX4 (slices j)
              (B.toCores.map c (slices j).time (ceil_le_time_S31 B slices htimes j hj)
                ((trunc_S24 B base level two_le j c).inclusion x))) ''
            ((trunc_S24 B base level two_le j c).core.interior : Set _)))
    first := ⌈B.start⌉₊
    time_late := hfirst
    truncation := fun j i => trunc_S24 B base level two_le j i
    port := port
    core_in_ball := hcore
    seam_image := ?_
    finite_scales := fun j C i hi => hfin j hi.1 C i hi.2.1
    alternatives := ?_ }, hinner, ⟨⟨base, level, two_le, hlevel, fun _ _ => rfl⟩⟩, ⟨B, rfl⟩⟩
  · exact seamImageFamily_of_pointwise_CX4 slices B.toCores
      (realDec_S31 B base level two_le slices htimes hball) ⌈B.start⌉₊ hfirst
      (fun j i => trunc_S24 B base level two_le j i) port (fun _ _ _ _ => Equiv.refl Torus)
      (fun j hj C b x => hport j hj C b x)
  · intro w hw hwc
    obtain ⟨N0, hN0⟩ := halt w hw hwc
    refine ⟨max N0 ⌈B.start⌉₊, fun j hj C => ?_⟩
    have hj0 : N0 ≤ j := (le_max_left _ _).trans hj
    have hj1 : ⌈B.start⌉₊ ≤ j := (le_max_right _ _).trans hj
    refine ⟨fun i => Classical.choice ?_⟩
    by_cases hnc : (∀ c : Fin B.count,
        Disjoint
          ((fun x => (((realDec_S31 B base level two_le slices htimes hball j C).reconstruction.val
              ((realDec_S31 B base level two_le slices htimes hball j C).boundary.quotientMap x)).val :
                (slices j).stage.Carrier)) ''
            ((realDec_S31 B base level two_le slices htimes hball j C).carrier.pieceInterior
              ((realDec_S31 B base level two_le slices htimes hball j C).components.piece i) :
                Set _))
          ((fun x => sliceCast_CX4 (slices j)
              (B.toCores.map c (slices j).time (ceil_le_time_S31 B slices htimes j hj1)
                ((trunc_S24 B base level two_le j c).inclusion x))) ''
            ((trunc_S24 B base level two_le j c).core.interior : Set _)))
    · rcases hN0 j hj1 hj0 C i hnc with ⟨hth, hgeo⟩ | ⟨hnot, hclosed, hcurv⟩
      · exact ⟨.thin ⟨hj1, hth, hnc⟩ hgeo⟩
      · exact ⟨.nonnegative (fun h => hnot h.2.1) hclosed hcurv⟩
    · rcases realBlock_dichotomy_S31
        (TruncatedCutData_IF4.ofBuffered_S19 B (hfirst j hj1) base (level j) (two_le j) (hball j hj1))
        (hfirst j hj1) (hdom_ofBuffered_S31 B base level two_le slices htimes hball hcore j hj1)
        (postStage_eq_sliceStage_CX4 (slices j)) C
        (realDec_S31 B base level two_le slices htimes hball j C)
        (congrFun (realDec_eq_S31 B base level two_le slices htimes hball j hj1) C) i with
        h1 | ⟨c, ⟨e⟩⟩
      · exact absurd h1 hnc
      · exact hyperbolicAlternative_of_truncation_CX1 (trunc_S24 B base level two_le j c)
          (realDec_S31 B base level two_le slices htimes hball j C)
          (fun i => cutMetric_S25 ((slices j).componentMetric C)
            (realDec_S31 B base level two_le slices htimes hball j C) i)
          _ K w i (fun h => hnc h.2.2) e

end GC.LongTime.Ch12
end

section
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Curvature
open GC.Endpoint GC.GraphManifold DifferentialGeometry.Geometry.Hyperbolic Set
open GC.Topology GC.LongTime
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff ENNReal
namespace GC.LongTime.Ch12
universe u
variable {P : OrientedThreeStage.{u}} {g : P.Metric}

theorem exists_late_cut_family_thin_O17_with_buffered_cusp_levels
    (F : GC.Interface.RawSurgery P g) (K : ℕ) (hK : lateDerivativeOrder ≤ K) (δ : ℝ → ℝ)
    (hadm : hasAnalyticAdmissibility F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (slices : ℕ → RegularSlice F.observation)
    (htimes : ∀ j : ℕ, (j : ℝ) < (slices j).time)
    (hnonempty : ∀ j : ℕ, Nonempty (slices j).stage.Carrier)
    (B : BufferedPersistentCores F (K + 4))
    (base : ∀ i : Fin B.count, HyperbolicTruncation (B.model i)) (level : ℕ → ℝ)
    (two_le : ∀ j, 2 ≤ level j)
    (hball : ∀ j, ⌈B.start⌉₊ ≤ j → ∀ i (q : Fin (base i).count) (p : CuspHalfSpace),
      p.2.val 0 ≤ level j + 200 →
        (base i).cuspMap q p ∈ riemannianBallOf (B.model i).metric (B.model i).basepoint
          (2 * (B.accuracy (slices j).time)⁻¹))
    (hcore : ∀ j, ⌈B.start⌉₊ ≤ j → ∀ i : Fin B.count,
      Set.range (trunc_S24 B base level two_le j i).inclusion ⊆
        riemannianBallOf (B.model i).metric (B.model i).basepoint
          (B.accuracy (slices j).time)⁻¹)
    (hlevel : ∀ j, (B.accuracy (slices j).time)⁻¹ / 2 ≤ level j)
    (hinner : ∀ j, ⌈B.start⌉₊ ≤ j → ∀ i : Fin B.count,
      riemannianClosedBallOf (B.model i).metric (B.model i).basepoint
        ((B.accuracy (slices j).time)⁻¹ / 2) ⊆
          interior (Set.range (trunc_S24 B base level two_le j i).inclusion))
    -- proved as `collarNegativePlane_S16` / `exists_negative_plane_of_nearlyCuspidal_S27`; inline only
    -- because BoundaryWiringG2_S16 cannot be imported together with S29 (duplicate
    -- `CuspEmbedding.isOpen_image`)
    (hG2 : CollarNegativePlane.{u} K)
    (hNP : ∀ (W : CompactCarrier.{u}) (h : SmoothRiemannianMetric W.model W.Carrier),
      NearlyCuspidalBoundary W h (K + 4) (1 / 10000) → ∃ q, ¬ SectionalBoundedBelowAt h q (-(1 / 81 : ℝ)))
    (hNCB : ∀ w : ℝ, 0 < w → ∃ N : ℕ, ∀ j (hj : ⌈B.start⌉₊ ≤ j), N ≤ j →
      ∀ C (i : Fin (realDec_S31 B base level two_le slices htimes hball j C).components.count),
        (∀ c : Fin B.count,
          Disjoint
            ((fun x => (((realDec_S31 B base level two_le slices htimes hball j C).reconstruction.val
                ((realDec_S31 B base level two_le slices htimes hball j C).boundary.quotientMap x)).val :
                  (slices j).stage.Carrier)) ''
              ((realDec_S31 B base level two_le slices htimes hball j C).carrier.pieceInterior
                ((realDec_S31 B base level two_le slices htimes hball j C).components.piece i) :
                  Set _))
            ((fun x => sliceCast_CX4 (slices j)
                (B.toCores.map c (slices j).time (ceil_le_time_S31 B slices htimes j hj)
                  ((trunc_S24 B base level two_le j c).inclusion x))) ''
              ((trunc_S24 B base level two_le j c).core.interior : Set _))) →
        ((realDec_S31 B base level two_le slices htimes hball j C).component i).model.boundary
            ((realDec_S31 B base level two_le slices htimes hball j C).component i).Carrier ≠ ∅ →
        Nonempty (NearlyCuspidalBoundary
          ((realDec_S31 B base level two_le slices htimes hball j C).component i)
          (cutMetric_S25 ((slices j).componentMetric C)
            (realDec_S31 B base level two_le slices htimes hball j C) i) (K + 4) w))
    (hAmbS : ∀ w : ℝ, 0 < w → ∃ N : ℕ, ∀ j (hj : ⌈B.start⌉₊ ≤ j), N ≤ j →
      ∀ C (i : Fin (realDec_S31 B base level two_le slices htimes hball j C).components.count),
        (∀ c : Fin B.count,
          Disjoint
            ((fun x => (((realDec_S31 B base level two_le slices htimes hball j C).reconstruction.val
                ((realDec_S31 B base level two_le slices htimes hball j C).boundary.quotientMap x)).val :
                  (slices j).stage.Carrier)) ''
              ((realDec_S31 B base level two_le slices htimes hball j C).carrier.pieceInterior
                ((realDec_S31 B base level two_le slices htimes hball j C).components.piece i) :
                  Set _))
            ((fun x => sliceCast_CX4 (slices j)
                (B.toCores.map c (slices j).time (ceil_le_time_S31 B slices htimes j hj)
                  ((trunc_S24 B base level two_le j c).inclusion x))) ''
              ((trunc_S24 B base level two_le j c).core.interior : Set _))) →
        ∀ p : ((realDec_S31 B base level two_le slices htimes hball j C).component i).Carrier,
          ENNReal.ofReal 10 <
            distanceToBoundary ((realDec_S31 B base level two_le slices htimes hball j C).component i)
              (cutMetric_S25 ((slices j).componentMetric C)
                (realDec_S31 B base level two_le slices htimes hball j C) i) p →
          volumeCollapsedAtCurvatureScale ((slices j).componentMetric C) w
            (cutPieceMap (realDec_S31 B base level two_le slices htimes hball j C) i p)) :
    ∃ L : LateCutFamily F K slices, RicciFlowStacksProject.RetainsInnerHalfBalls L ∧ Nonempty (RicciFlowStacksProject.CuspCutLevels L) ∧ RicciFlowStacksProject.HasBufferedCutCharts L := by
  refine exists_late_cut_family_assembly_S31_with_buffered_cusp_levels F K hK δ hadm hdec slices htimes hnonempty B base level
    two_le hball hcore hlevel hinner
    (fun j C i =>
      ¬ (((realDec_S31 B base level two_le slices htimes hball j C).component i).model.boundary
            ((realDec_S31 B base level two_le slices htimes hball j C).component i).Carrier = ∅ ∧
          DifferentialGeometry.Geometry.Riemannian.SectionalBoundedBelow
            (cutMetric_S25 ((slices j).componentMetric C)
              (realDec_S31 B base level two_le slices htimes hball j C) i) 0) ∧
        ∀ p, curvatureRadius (cutMetric_S25 ((slices j).componentMetric C)
          (realDec_S31 B base level two_le slices htimes hball j C) i) p ≠ ⊤)
    (fun _ _ _ _ hi => hi.2) ?_
  intro w hw _
  obtain ⟨N₁, h₁⟩ := hNCB (1 / 10000) (by norm_num)
  obtain ⟨N₂, h₂⟩ := hNCB w hw
  obtain ⟨N₃, h₃⟩ := hAmbS w hw
  refine ⟨max N₁ (max N₂ N₃), fun j hj hN C i hnc => ?_⟩
  have hN1 : N₁ ≤ j := (le_max_left _ _).trans hN
  have hN2 : N₂ ≤ j := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN3 : N₃ ≤ j := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have : ConnectedSpace ((realDec_S31 B base level two_le slices htimes hball j C).component i).Carrier :=
    (realDec_S31 B base level two_le slices htimes hball j C).components.connected i
  by_cases hcn : ((realDec_S31 B base level two_le slices htimes hball j C).component i).model.boundary
        ((realDec_S31 B base level two_le slices htimes hball j C).component i).Carrier = ∅ ∧
      DifferentialGeometry.Geometry.Riemannian.SectionalBoundedBelow
        (cutMetric_S25 ((slices j).componentMetric C)
          (realDec_S31 B base level two_le slices htimes hball j C) i) 0
  · exact Or.inr ⟨fun h => h.1 hcn, hcn.1, hcn.2⟩
  · have hfin : ∀ p, curvatureRadius (cutMetric_S25 ((slices j).componentMetric C)
        (realDec_S31 B base level two_le slices htimes hball j C) i) p ≠ ⊤ := by
      by_cases hsec : DifferentialGeometry.Geometry.Riemannian.SectionalBoundedBelow
          (cutMetric_S25 ((slices j).componentMetric C)
            (realDec_S31 B base level two_le slices htimes hball j C) i) 0
      · obtain ⟨B₀⟩ := h₁ j hj hN1 C i hnc (fun hb => hcn ⟨hb, hsec⟩)
        obtain ⟨q, hq⟩ := hNP _ _ B₀
        exact fun p htop => hq (((curvatureRadius_eq_top_iff p).mp htop q).mono (by norm_num))
      · exact fun p htop => hsec ((curvatureRadius_eq_top_iff p).mp htop)
    exact Or.inl ⟨⟨hcn, hfin⟩, hasThinVolumeGeometry_of_piece_O17 _ _ i _
      (isInducedCutMetric_cutMetric_S25 _ _ i) K w hG2 hfin (h₁ j hj hN1 C i hnc)
      (h₂ j hj hN2 C i hnc) (h₃ j hj hN3 C i hnc)⟩

end GC.LongTime.Ch12
end

section
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry
open GC.Endpoint GC.GraphManifold DifferentialGeometry.Geometry.Hyperbolic Set
open GC.Topology GC.LongTime
open scoped Manifold ContDiff ENNReal
namespace GC.LongTime.Ch12
universe u
variable {P : OrientedThreeStage.{u}} {g : P.Metric}

theorem exists_late_cut_family_of_cores_v2_O17_with_buffered_cusp_levels {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : GC.Interface.RawSurgery P g) (K : ℕ) (hK : lateDerivativeOrder ≤ K) (δ : ℝ → ℝ)
    (hadm : hasAnalyticAdmissibility F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (slices : ℕ → RegularSlice F.observation)
    (htimes : ∀ j : ℕ, (j : ℝ) < (slices j).time)
    (hnonempty : ∀ j : ℕ, Nonempty (slices j).stage.Carrier)
    (B : BufferedPersistentCores F (K + 4))
    (base : ∀ i : Fin B.count, HyperbolicTruncation (B.model i))
    -- proved as `collarNegativePlane_S16` / `exists_negative_plane_of_nearlyCuspidal_S27`; inline only
    -- because BoundaryWiringG2_S16 cannot be imported together with S29 (duplicate
    -- `CuspEmbedding.isOpen_image`)
    (hG2 : CollarNegativePlane.{u} K)
    (hNP : ∀ (W : CompactCarrier.{u}) (h : SmoothRiemannianMetric W.model W.Carrier),
      NearlyCuspidalBoundary W h (K + 4) (1 / 10000) → ∃ q, ¬ SectionalBoundedBelowAt h q (-(1 / 81 : ℝ)))
    (hNCB : ∀ (T : ℝ) (hT : B.start ≤ T) (level : ℕ → ℝ) (two_le : ∀ j, 2 ≤ level j)
      (hball : ∀ j, ⌈(B.restart_S30 T hT).start⌉₊ ≤ j → ∀ i (q : Fin (base i).count) (p : CuspHalfSpace),
        p.2.val 0 ≤ level j + 200 →
          (base i).cuspMap q p ∈ riemannianBallOf ((B.restart_S30 T hT).model i).metric ((B.restart_S30 T hT).model i).basepoint
            (2 * ((B.restart_S30 T hT).accuracy (slices j).time)⁻¹))
      (_hcore : ∀ j, ⌈(B.restart_S30 T hT).start⌉₊ ≤ j → ∀ i : Fin (B.restart_S30 T hT).count,
        Set.range (trunc_S24 (B.restart_S30 T hT) base level two_le j i).inclusion ⊆
          riemannianBallOf ((B.restart_S30 T hT).model i).metric ((B.restart_S30 T hT).model i).basepoint
            ((B.restart_S30 T hT).accuracy (slices j).time)⁻¹)
      ,
      (∀ j, (B.accuracy (slices j).time)⁻¹ / 2 ≤ level j) →
      (∀ j, ⌈(B.restart_S30 T hT).start⌉₊ ≤ j → ∀ i : Fin (B.restart_S30 T hT).count,
        riemannianClosedBallOf ((B.restart_S30 T hT).model i).metric
            ((B.restart_S30 T hT).model i).basepoint
            (((B.restart_S30 T hT).accuracy (slices j).time)⁻¹ / 2) ⊆
          interior (Set.range (trunc_S24 (B.restart_S30 T hT) base level two_le j i).inclusion)) →
      ∀ w : ℝ, 0 < w → ∃ N : ℕ, ∀ j (hj : ⌈(B.restart_S30 T hT).start⌉₊ ≤ j), N ≤ j →
      ∀ C (i : Fin (realDec_S31 (B.restart_S30 T hT) base level two_le slices htimes hball j C).components.count),
        (∀ c : Fin (B.restart_S30 T hT).count,
          Disjoint
            ((fun x => (((realDec_S31 (B.restart_S30 T hT) base level two_le slices htimes hball j C).reconstruction.val
                ((realDec_S31 (B.restart_S30 T hT) base level two_le slices htimes hball j C).boundary.quotientMap x)).val :
                  (slices j).stage.Carrier)) ''
              ((realDec_S31 (B.restart_S30 T hT) base level two_le slices htimes hball j C).carrier.pieceInterior
                ((realDec_S31 (B.restart_S30 T hT) base level two_le slices htimes hball j C).components.piece i) :
                  Set _))
            ((fun x => sliceCast_CX4 (slices j)
                ((B.restart_S30 T hT).toCores.map c (slices j).time (ceil_le_time_S31 (B.restart_S30 T hT) slices htimes j hj)
                  ((trunc_S24 (B.restart_S30 T hT) base level two_le j c).inclusion x))) ''
              ((trunc_S24 (B.restart_S30 T hT) base level two_le j c).core.interior : Set _))) →
        ((realDec_S31 (B.restart_S30 T hT) base level two_le slices htimes hball j C).component i).model.boundary
            ((realDec_S31 (B.restart_S30 T hT) base level two_le slices htimes hball j C).component i).Carrier ≠ ∅ →
        Nonempty (NearlyCuspidalBoundary
          ((realDec_S31 (B.restart_S30 T hT) base level two_le slices htimes hball j C).component i)
          (cutMetric_S25 ((slices j).componentMetric C)
            (realDec_S31 (B.restart_S30 T hT) base level two_le slices htimes hball j C) i) (K + 4) w))
    (hTrans : ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ T₁ : ℝ, ∀ t (ht : B.start ≤ t), T₁ ≤ t →
      ∀ i : Fin B.count,
      ∀ y ∈ riemannianBallOf (B.model i).metric (B.model i).basepoint (B.accuracy t)⁻¹,
        (∀ q ∈ riemannianBallOf (scaleMetric t⁻¹ (inv_pos.mpr (B.start_pos.trans_le ht))
            (postMetric F.observation t)) (B.map i t ht y) c₀,
          SectionalBoundedBelowAt (scaleMetric t⁻¹ (inv_pos.mpr (B.start_pos.trans_le ht))
            (postMetric F.observation t)) q (-(c₀ ^ 2)⁻¹)) ∧
        ¬ SectionalBoundedBelowAt (scaleMetric t⁻¹ (inv_pos.mpr (B.start_pos.trans_le ht))
            (postMetric F.observation t)) (B.map i t ht y) (-(1 / 8 : ℝ)) ∧
        ∀ r : ℝ, 0 < r → r ^ 2 ≤ 8 →
          ballVolume (scaleMetric t⁻¹ (inv_pos.mpr (B.start_pos.trans_le ht))
            (postMetric F.observation t)) (B.map i t ht y) r ≤
          ENNReal.ofReal 2 * ballVolume (B.model i).metric y 4)
    (hNC : ∀ (T : ℝ) (hT : B.start ≤ T) (level : ℕ → ℝ) (two_le : ∀ j, 2 ≤ level j)
      (hball : ∀ j, ⌈(B.restart_S30 T hT).start⌉₊ ≤ j → ∀ i (q : Fin (base i).count) (p : CuspHalfSpace),
        p.2.val 0 ≤ level j + 200 →
          (base i).cuspMap q p ∈ riemannianBallOf ((B.restart_S30 T hT).model i).metric ((B.restart_S30 T hT).model i).basepoint
            (2 * ((B.restart_S30 T hT).accuracy (slices j).time)⁻¹))
      (_hcore : ∀ j, ⌈(B.restart_S30 T hT).start⌉₊ ≤ j → ∀ i : Fin (B.restart_S30 T hT).count,
        Set.range (trunc_S24 (B.restart_S30 T hT) base level two_le j i).inclusion ⊆
          riemannianBallOf ((B.restart_S30 T hT).model i).metric ((B.restart_S30 T hT).model i).basepoint
            ((B.restart_S30 T hT).accuracy (slices j).time)⁻¹)
      ,
      (∀ j, (B.accuracy (slices j).time)⁻¹ / 2 ≤ level j) →
      (∀ j, ⌈(B.restart_S30 T hT).start⌉₊ ≤ j → ∀ i : Fin (B.restart_S30 T hT).count,
        riemannianClosedBallOf ((B.restart_S30 T hT).model i).metric
            ((B.restart_S30 T hT).model i).basepoint
            (((B.restart_S30 T hT).accuracy (slices j).time)⁻¹ / 2) ⊆
          interior (Set.range (trunc_S24 (B.restart_S30 T hT) base level two_le j i).inclusion)) →
      ∀ j (hj : ⌈(B.restart_S30 T hT).start⌉₊ ≤ j)
      (C : ConnectedComponents (slices j).stage.Carrier)
      (i : Fin (realDec_S31 (B.restart_S30 T hT) base level two_le slices htimes hball j C).components.count),
        (∀ c : Fin (B.restart_S30 T hT).count,
          Disjoint
            ((fun x => (((realDec_S31 (B.restart_S30 T hT) base level two_le slices htimes hball j C).reconstruction.val
                ((realDec_S31 (B.restart_S30 T hT) base level two_le slices htimes hball j C).boundary.quotientMap x)).val :
                  (slices j).stage.Carrier)) ''
              ((realDec_S31 (B.restart_S30 T hT) base level two_le slices htimes hball j C).carrier.pieceInterior
                ((realDec_S31 (B.restart_S30 T hT) base level two_le slices htimes hball j C).components.piece i) :
                  Set _))
            ((fun x => sliceCast_CX4 (slices j)
                ((B.restart_S30 T hT).toCores.map c (slices j).time (ceil_le_time_S31 (B.restart_S30 T hT) slices htimes j hj)
                  ((trunc_S24 (B.restart_S30 T hT) base level two_le j c).inclusion x))) ''
              ((trunc_S24 (B.restart_S30 T hT) base level two_le j c).core.interior : Set _))) →
        ∀ p : ((realDec_S31 (B.restart_S30 T hT) base level two_le slices htimes hball j C).component i).Carrier,
          ENNReal.ofReal 10 <
            distanceToBoundary ((realDec_S31 (B.restart_S30 T hT) base level two_le slices htimes hball j C).component i)
              (cutMetric_S25 ((slices j).componentMetric C)
                (realDec_S31 (B.restart_S30 T hT) base level two_le slices htimes hball j C) i) p →
          ((cutPieceMap (realDec_S31 (B.restart_S30 T hT) base level two_le slices htimes hball j C) i p).val :
              (slices j).stage.Carrier) ∉
            sliceCast_CX4 (slices j) '' ⋃ c : Fin (B.restart_S30 T hT).count,
              (B.restart_S30 T hT).map c (slices j).time (ceil_le_time_S31 (B.restart_S30 T hT) slices htimes j hj) ''
                Set.range (trunc_S24 (B.restart_S30 T hT) base level two_le j c).inclusion) :
    ∃ L : LateCutFamily F K slices, RicciFlowStacksProject.RetainsInnerHalfBalls L ∧ Nonempty (RicciFlowStacksProject.CuspCutLevels L) ∧ RicciFlowStacksProject.HasBufferedCutCharts L := by
  obtain ⟨T, hT, level, two_le, hlev, hball, hcore, hinner⟩ :=
    exists_restart_ball_inputs_O17 B base slices htimes
  obtain ⟨c₀, hc₀, T₁, hT₁⟩ := hTrans
  exact exists_late_cut_family_thin_O17_with_buffered_cusp_levels F K hK δ hadm hdec slices htimes hnonempty
    (B.restart_S30 T hT) base level two_le hball hcore hlev hinner hG2 hNP
    (hNCB T hT level two_le hball hcore hlev hinner)
    (hAmbS_of_outerThin_O17 slices htimes (B.restart_S30 T hT) base level two_le hball
      ⟨c₀, hc₀, T₁, fun t ht hT1 i y hy => hT₁ t (hT.trans ht) hT1 i y hy⟩ hinner
      (hNC T hT level two_le hball hcore hlev hinner))

end GC.LongTime.Ch12
end

section
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry
open GC.Endpoint GC.GraphManifold DifferentialGeometry.Geometry.Hyperbolic Set
open GC.Topology GC.LongTime
open scoped Manifold ContDiff ENNReal
namespace GC.LongTime.Ch12
universe u
variable {P : OrientedThreeStage.{u}} {g : P.Metric}

theorem exists_late_cut_family_of_cores_v3_S47_with_buffered_cusp_levels {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : GC.Interface.RawSurgery P g) (K : ℕ) (hK : lateDerivativeOrder ≤ K) (δ : ℝ → ℝ)
    (hadm : hasAnalyticAdmissibility F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (slices : ℕ → RegularSlice F.observation)
    (htimes : ∀ j : ℕ, (j : ℝ) < (slices j).time)
    (hnonempty : ∀ j : ℕ, Nonempty (slices j).stage.Carrier)
    (B : BufferedPersistentCores F (K + 4))
    (base : ∀ i : Fin B.count, HyperbolicTruncation (B.model i))
    (hNCB : ∀ (T : ℝ) (hT : B.start ≤ T) (level : ℕ → ℝ) (two_le : ∀ j, 2 ≤ level j)
      (hball : ∀ j, ⌈(B.restart_S30 T hT).start⌉₊ ≤ j → ∀ i (q : Fin (base i).count) (p : CuspHalfSpace),
        p.2.val 0 ≤ level j + 200 →
          (base i).cuspMap q p ∈ riemannianBallOf ((B.restart_S30 T hT).model i).metric ((B.restart_S30 T hT).model i).basepoint
            (2 * ((B.restart_S30 T hT).accuracy (slices j).time)⁻¹))
      (_hcore : ∀ j, ⌈(B.restart_S30 T hT).start⌉₊ ≤ j → ∀ i : Fin (B.restart_S30 T hT).count,
        Set.range (trunc_S24 (B.restart_S30 T hT) base level two_le j i).inclusion ⊆
          riemannianBallOf ((B.restart_S30 T hT).model i).metric ((B.restart_S30 T hT).model i).basepoint
            ((B.restart_S30 T hT).accuracy (slices j).time)⁻¹)
      ,
      (∀ j, (B.accuracy (slices j).time)⁻¹ / 2 ≤ level j) →
      (∀ j, ⌈(B.restart_S30 T hT).start⌉₊ ≤ j → ∀ i : Fin (B.restart_S30 T hT).count,
        riemannianClosedBallOf ((B.restart_S30 T hT).model i).metric
            ((B.restart_S30 T hT).model i).basepoint
            (((B.restart_S30 T hT).accuracy (slices j).time)⁻¹ / 2) ⊆
          interior (Set.range (trunc_S24 (B.restart_S30 T hT) base level two_le j i).inclusion)) →
      ∀ w : ℝ, 0 < w → ∃ N : ℕ, ∀ j (hj : ⌈(B.restart_S30 T hT).start⌉₊ ≤ j), N ≤ j →
      ∀ C (i : Fin (realDec_S31 (B.restart_S30 T hT) base level two_le slices htimes hball j C).components.count),
        (∀ c : Fin (B.restart_S30 T hT).count,
          Disjoint
            ((fun x => (((realDec_S31 (B.restart_S30 T hT) base level two_le slices htimes hball j C).reconstruction.val
                ((realDec_S31 (B.restart_S30 T hT) base level two_le slices htimes hball j C).boundary.quotientMap x)).val :
                  (slices j).stage.Carrier)) ''
              ((realDec_S31 (B.restart_S30 T hT) base level two_le slices htimes hball j C).carrier.pieceInterior
                ((realDec_S31 (B.restart_S30 T hT) base level two_le slices htimes hball j C).components.piece i) :
                  Set _))
            ((fun x => sliceCast_CX4 (slices j)
                ((B.restart_S30 T hT).toCores.map c (slices j).time (ceil_le_time_S31 (B.restart_S30 T hT) slices htimes j hj)
                  ((trunc_S24 (B.restart_S30 T hT) base level two_le j c).inclusion x))) ''
              ((trunc_S24 (B.restart_S30 T hT) base level two_le j c).core.interior : Set _))) →
        ((realDec_S31 (B.restart_S30 T hT) base level two_le slices htimes hball j C).component i).model.boundary
            ((realDec_S31 (B.restart_S30 T hT) base level two_le slices htimes hball j C).component i).Carrier ≠ ∅ →
        Nonempty (NearlyCuspidalBoundary
          ((realDec_S31 (B.restart_S30 T hT) base level two_le slices htimes hball j C).component i)
          (cutMetric_S25 ((slices j).componentMetric C)
            (realDec_S31 (B.restart_S30 T hT) base level two_le slices htimes hball j C) i) (K + 4) w))
    (hNC : ∀ (T : ℝ) (hT : B.start ≤ T) (level : ℕ → ℝ) (two_le : ∀ j, 2 ≤ level j)
      (hball : ∀ j, ⌈(B.restart_S30 T hT).start⌉₊ ≤ j → ∀ i (q : Fin (base i).count) (p : CuspHalfSpace),
        p.2.val 0 ≤ level j + 200 →
          (base i).cuspMap q p ∈ riemannianBallOf ((B.restart_S30 T hT).model i).metric ((B.restart_S30 T hT).model i).basepoint
            (2 * ((B.restart_S30 T hT).accuracy (slices j).time)⁻¹))
      (_hcore : ∀ j, ⌈(B.restart_S30 T hT).start⌉₊ ≤ j → ∀ i : Fin (B.restart_S30 T hT).count,
        Set.range (trunc_S24 (B.restart_S30 T hT) base level two_le j i).inclusion ⊆
          riemannianBallOf ((B.restart_S30 T hT).model i).metric ((B.restart_S30 T hT).model i).basepoint
            ((B.restart_S30 T hT).accuracy (slices j).time)⁻¹)
      ,
      (∀ j, (B.accuracy (slices j).time)⁻¹ / 2 ≤ level j) →
      (∀ j, ⌈(B.restart_S30 T hT).start⌉₊ ≤ j → ∀ i : Fin (B.restart_S30 T hT).count,
        riemannianClosedBallOf ((B.restart_S30 T hT).model i).metric
            ((B.restart_S30 T hT).model i).basepoint
            (((B.restart_S30 T hT).accuracy (slices j).time)⁻¹ / 2) ⊆
          interior (Set.range (trunc_S24 (B.restart_S30 T hT) base level two_le j i).inclusion)) →
      ∀ j (hj : ⌈(B.restart_S30 T hT).start⌉₊ ≤ j)
      (C : ConnectedComponents (slices j).stage.Carrier)
      (i : Fin (realDec_S31 (B.restart_S30 T hT) base level two_le slices htimes hball j C).components.count),
        (∀ c : Fin (B.restart_S30 T hT).count,
          Disjoint
            ((fun x => (((realDec_S31 (B.restart_S30 T hT) base level two_le slices htimes hball j C).reconstruction.val
                ((realDec_S31 (B.restart_S30 T hT) base level two_le slices htimes hball j C).boundary.quotientMap x)).val :
                  (slices j).stage.Carrier)) ''
              ((realDec_S31 (B.restart_S30 T hT) base level two_le slices htimes hball j C).carrier.pieceInterior
                ((realDec_S31 (B.restart_S30 T hT) base level two_le slices htimes hball j C).components.piece i) :
                  Set _))
            ((fun x => sliceCast_CX4 (slices j)
                ((B.restart_S30 T hT).toCores.map c (slices j).time (ceil_le_time_S31 (B.restart_S30 T hT) slices htimes j hj)
                  ((trunc_S24 (B.restart_S30 T hT) base level two_le j c).inclusion x))) ''
              ((trunc_S24 (B.restart_S30 T hT) base level two_le j c).core.interior : Set _))) →
        ∀ p : ((realDec_S31 (B.restart_S30 T hT) base level two_le slices htimes hball j C).component i).Carrier,
          ENNReal.ofReal 10 <
            distanceToBoundary ((realDec_S31 (B.restart_S30 T hT) base level two_le slices htimes hball j C).component i)
              (cutMetric_S25 ((slices j).componentMetric C)
                (realDec_S31 (B.restart_S30 T hT) base level two_le slices htimes hball j C) i) p →
          ((cutPieceMap (realDec_S31 (B.restart_S30 T hT) base level two_le slices htimes hball j C) i p).val :
              (slices j).stage.Carrier) ∉
            sliceCast_CX4 (slices j) '' ⋃ c : Fin (B.restart_S30 T hT).count,
              (B.restart_S30 T hT).map c (slices j).time (ceil_le_time_S31 (B.restart_S30 T hT) slices htimes j hj) ''
                Set.range (trunc_S24 (B.restart_S30 T hT) base level two_le j c).inclusion) :
    ∃ L : LateCutFamily F K slices, RicciFlowStacksProject.RetainsInnerHalfBalls L ∧ Nonempty (RicciFlowStacksProject.CuspCutLevels L) ∧ RicciFlowStacksProject.HasBufferedCutCharts L :=
  exists_late_cut_family_of_cores_v2_O17_with_buffered_cusp_levels F K hK δ hadm hdec slices htimes hnonempty B base
    (collarNegativePlane_S16 K) (fun _ _ N => exists_negative_plane_of_nearlyCuspidal_S27 N)
    hNCB (hTrans_S40 B) hNC

end GC.LongTime.Ch12
end

section
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry
open GC.Endpoint GC.GraphManifold DifferentialGeometry.Geometry.Hyperbolic Set
open GC.Topology GC.LongTime
open scoped Manifold ContDiff ENNReal
namespace GC.LongTime.Ch12
universe u
variable {P : OrientedThreeStage.{u}} {g : P.Metric}

theorem exists_late_cut_family_of_cores_v4_S59_with_buffered_cusp_levels {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : GC.Interface.RawSurgery P g) (K : ℕ) (hK : lateDerivativeOrder ≤ K) (δ : ℝ → ℝ)
    (hadm : hasAnalyticAdmissibility F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (slices : ℕ → RegularSlice F.observation)
    (htimes : ∀ j : ℕ, (j : ℝ) < (slices j).time)
    (hnonempty : ∀ j : ℕ, Nonempty (slices j).stage.Carrier)
    (B : BufferedPersistentCores F (K + 4))
    (base : ∀ i : Fin B.count, HyperbolicTruncation (B.model i))
    (hNCB : ∀ (T : ℝ) (hT : B.start ≤ T) (level : ℕ → ℝ) (two_le : ∀ j, 2 ≤ level j)
      (hball : ∀ j, ⌈(B.restart_S30 T hT).start⌉₊ ≤ j → ∀ i (q : Fin (base i).count) (p : CuspHalfSpace),
        p.2.val 0 ≤ level j + 200 →
          (base i).cuspMap q p ∈ riemannianBallOf ((B.restart_S30 T hT).model i).metric ((B.restart_S30 T hT).model i).basepoint
            (2 * ((B.restart_S30 T hT).accuracy (slices j).time)⁻¹))
      (_hcore : ∀ j, ⌈(B.restart_S30 T hT).start⌉₊ ≤ j → ∀ i : Fin (B.restart_S30 T hT).count,
        Set.range (trunc_S24 (B.restart_S30 T hT) base level two_le j i).inclusion ⊆
          riemannianBallOf ((B.restart_S30 T hT).model i).metric ((B.restart_S30 T hT).model i).basepoint
            ((B.restart_S30 T hT).accuracy (slices j).time)⁻¹)
      ,
      (∀ j, (B.accuracy (slices j).time)⁻¹ / 2 ≤ level j) →
      (∀ j, ⌈(B.restart_S30 T hT).start⌉₊ ≤ j → ∀ i : Fin (B.restart_S30 T hT).count,
        riemannianClosedBallOf ((B.restart_S30 T hT).model i).metric
            ((B.restart_S30 T hT).model i).basepoint
            (((B.restart_S30 T hT).accuracy (slices j).time)⁻¹ / 2) ⊆
          interior (Set.range (trunc_S24 (B.restart_S30 T hT) base level two_le j i).inclusion)) →
      ∀ w : ℝ, 0 < w → ∃ N : ℕ, ∀ j (hj : ⌈(B.restart_S30 T hT).start⌉₊ ≤ j), N ≤ j →
      ∀ C (i : Fin (realDec_S31 (B.restart_S30 T hT) base level two_le slices htimes hball j C).components.count),
        (∀ c : Fin (B.restart_S30 T hT).count,
          Disjoint
            ((fun x => (((realDec_S31 (B.restart_S30 T hT) base level two_le slices htimes hball j C).reconstruction.val
                ((realDec_S31 (B.restart_S30 T hT) base level two_le slices htimes hball j C).boundary.quotientMap x)).val :
                  (slices j).stage.Carrier)) ''
              ((realDec_S31 (B.restart_S30 T hT) base level two_le slices htimes hball j C).carrier.pieceInterior
                ((realDec_S31 (B.restart_S30 T hT) base level two_le slices htimes hball j C).components.piece i) :
                  Set _))
            ((fun x => sliceCast_CX4 (slices j)
                ((B.restart_S30 T hT).toCores.map c (slices j).time (ceil_le_time_S31 (B.restart_S30 T hT) slices htimes j hj)
                  ((trunc_S24 (B.restart_S30 T hT) base level two_le j c).inclusion x))) ''
              ((trunc_S24 (B.restart_S30 T hT) base level two_le j c).core.interior : Set _))) →
        ((realDec_S31 (B.restart_S30 T hT) base level two_le slices htimes hball j C).component i).model.boundary
            ((realDec_S31 (B.restart_S30 T hT) base level two_le slices htimes hball j C).component i).Carrier ≠ ∅ →
        Nonempty (NearlyCuspidalBoundary
          ((realDec_S31 (B.restart_S30 T hT) base level two_le slices htimes hball j C).component i)
          (cutMetric_S25 ((slices j).componentMetric C)
            (realDec_S31 (B.restart_S30 T hT) base level two_le slices htimes hball j C) i) (K + 4) w)) :
    ∃ L : LateCutFamily F K slices, RicciFlowStacksProject.RetainsInnerHalfBalls L ∧ Nonempty (RicciFlowStacksProject.CuspCutLevels L) ∧ RicciFlowStacksProject.HasBufferedCutCharts L :=
  exists_late_cut_family_of_cores_v3_S47_with_buffered_cusp_levels F K hK δ hadm hdec slices htimes hnonempty B base hNCB
    (hNC_S59 slices htimes B base)

end GC.LongTime.Ch12
end

section
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry
open GC.Endpoint GC.GraphManifold DifferentialGeometry.Geometry.Hyperbolic Set
open GC.Topology GC.LongTime
open scoped Manifold ContDiff ENNReal
namespace GC.LongTime.Ch12
universe u
variable {P : OrientedThreeStage.{u}} {g : P.Metric}

theorem exists_late_cut_family_of_cores_v5_S69_with_buffered_cusp_levels {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : GC.Interface.RawSurgery P g) (K : ℕ) (hK : lateDerivativeOrder ≤ K) (δ : ℝ → ℝ)
    (hadm : hasAnalyticAdmissibility F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (slices : ℕ → RegularSlice F.observation)
    (htimes : ∀ j : ℕ, (j : ℝ) < (slices j).time)
    (hnonempty : ∀ j : ℕ, Nonempty (slices j).stage.Carrier)
    (B : BufferedPersistentCores F (K + 4))
    (base : ∀ i : Fin B.count, HyperbolicTruncation (B.model i)) :
    ∃ L : LateCutFamily F K slices, RicciFlowStacksProject.RetainsInnerHalfBalls L ∧ Nonempty (RicciFlowStacksProject.CuspCutLevels L) ∧ RicciFlowStacksProject.HasBufferedCutCharts L :=
  exists_late_cut_family_of_cores_v4_S59_with_buffered_cusp_levels F K hK δ hadm hdec slices htimes hnonempty B base
    (hNCB_S69 slices htimes B base)

end GC.LongTime.Ch12
end

section
open Set Filter TopologicalSpace Manifold
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Integral.Measure
open GC.LongTime
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Hyperbolic
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace GC.LongTime.Ch12
universe u
variable {P : OrientedThreeStage.{u}} {g : P.Metric}

theorem A09_of_supplies_S153_with_buffered_cusp_levels {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : GC.Interface.RawSurgery P g) (K : ℕ) (hK : lateDerivativeOrder ≤ K) (δ : ℝ → ℝ)
    (hadm : hasAnalyticAdmissibility F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (slices : ℕ → RegularSlice F.observation)
    (htimes : ∀ j : ℕ, (j : ℝ) < (slices j).time)
    (hnonempty : ∀ j : ℕ, Nonempty (slices j).stage.Carrier)
    (hHG03 : ∀ H : FiniteVolumeHyperbolicModel.{u}, Nonempty (HyperbolicTruncation H))
    (Hp : AnalyticSurgeryProfile F δ)
    (hP1 : P1_O2 Hp) (Ctime : ℝ≥0) (hP2 : P2_O2 Hp Ctime) (hP3 : P3_O2 Hp) (hP4 : P4_O2 Hp)
    (hP6 : P6_S23 Hp) (hP5 : P5Linked_O13 Hp)
    (hcompat : CompatibleUpgradedCapRecords_S58 Hp)
    (hStrong : ∃ T : ℝ, ∀ s : RegularSlice F.observation, T ≤ s.time →
      ∀ x : s.stage.Carrier,
      ∀ hR : (Hp.parameters.neckRadius s.time ^ 2)⁻¹ < metricScalarAt s.metric x,
      ∃ W : SpatialCanonicalWitness s.metric Hp.epsilon Hp.C1 Hp.C2 x,
        W.capTubeHasNeckChart Hp.epsilon ∧
        ∀ nk, W.alternative = SpatialCanonicalAlternative.neck nk →
          ∃ (U : TopologicalSpace.Opens s.stage.Carrier) (hxU : x ∈ U)
            (S : SolutionOn (I := ThreeModel) (M := U)
              (RealTimeInterval.closed (s.time - (metricScalarAt s.metric x)⁻¹) s.time
                (sub_le_self _ (inv_nonneg.mpr
                  (lt_of_le_of_lt (inv_nonneg.mpr (sq_nonneg _)) hR).le)))),
            IsSolutionOn S ∧ S.base.metric s.time = s.metric.restrictOpen U ∧
            Nonempty (StrongNeck S Hp.epsilon ⟨x, hxU⟩ s.time))
    (hprof : Hp.parameters.modelAccuracy ≤ (hscale_of_prof_S119.{u}).choose ∧
      2 ≤ Hp.parameters.modelOrder ∧ StandardCap.transitionEnd + 1 ≤ Hp.parameters.modelRadius)
    (heps : 13000 * (13000 * Hp.epsilon) ≤
      min (neckModelTolerance ((1 / 4000000 : ℝ) / 26000)) (((1 / 4000000 : ℝ) / 26000) / 64))
    (hRFCa : ∀ (s : RegularSlice F.observation) (pp : CutoffParameters),
      pp.delta = Hp.parameters.delta → pp.neckRadius = Hp.parameters.neckRadius →
      pp.fixed = Hp.parameters.fixed → pp.recenterConstant = Hp.parameters.recenterConstant →
      StandardCap.transitionEnd + 3 < pp.modelRadius → pp.modelAccuracy ≤ 3 / 4 →
      4 ≤ pp.modelOrder →
      ∀ (i : Fin (sliceHistoryR_O3 F s).eventCount)
        (R : GeometricCutoffRecord (sliceHistoryR_O3 F s).toHistory i pp),
        (∀ b, linkedCanonicalWindow_O2 (R.static b)) →
        ∀ y ∈ frontier (range ((sliceHistoryR_O3 F s).toHistory.event i).oldOutput),
          ∃ (b : ((sliceHistoryR_O3 F s).toHistory.event i).RetainedBoundaryIndex)
            (c : neckRetainedCollar (R.static b).delta), c.1.2 ≤ 1 ∧
              (R.static b).inclusion ((R.static b).witness.retained c) = y)
    (hCapWin : ∀ (θ Dcap : ℝ), StandardCap.transitionEnd + 3 < Dcap → ∃ (Tc εc : ℝ), 0 < εc ∧
      ∀ s : RegularSlice F.observation, Tc ≤ s.time → ∀ T₀ : ℝ, Tc ≤ T₀ → T₀ ≤ s.time →
      ∀ (pp : CutoffParameters)
        (records : ∀ i : Fin (sliceHistoryR_O3 F s).eventCount,
          T₀ - θ ≤ (sliceHistoryR_O3 F s).time i.succ →
          GeometricCutoffRecord (sliceHistoryR_O3 F s).toHistory i pp),
        pp.delta = Hp.parameters.delta → pp.neckRadius = Hp.parameters.neckRadius →
        pp.fixed = Hp.parameters.fixed → pp.recenterConstant = Hp.parameters.recenterConstant →
        32 * (Dcap + 1) + 2 ≤ pp.modelRadius →
        pp.modelAccuracy ≤ εc → 4 ≤ pp.modelOrder →
        (∀ i hi b, linkedCanonicalWindow_O2 ((records i hi).static b)) →
      ∀ (j : Fin (sliceHistoryR_O3 F s).eventCount)
        (hj : T₀ - θ ≤ (sliceHistoryR_O3 F s).time j.succ)
        (b : ((sliceHistoryR_O3 F s).toHistory.event j).RetainedBoundaryIndex) (z : ThreeBall),
        ∃ x : standardCapWindow pp.modelRadius, ‖x.val‖ < Dcap - 1 + 1 ∧
          ((records j hj).static b).window x =
            ((records j hj).static b).inclusion (((records j hj).static b).witness.cap z))
    (hHG06 : ∀ (H : FiniteVolumeHyperbolicModel.{u}) (o : H.Carrier) (η : ℝ), 0 < η →
      ∃ ξ : ℝ, 0 < ξ ∧ ∃ n : ℕ, ξ = 1 / ((n : ℝ) + 1) ∧ η⁻¹ < ξ⁻¹ ∧
        ∀ (H' : FiniteVolumeHyperbolicModel.{u}) (Tr : HyperbolicTruncation H)
          (Tr' : HyperbolicTruncation H'), Tr.count ≤ Tr'.count →
        ∀ (U : TopologicalSpace.Opens H.Carrier) (f : H.Carrier → H'.Carrier),
          riemannianClosedBallOf H.metric o ξ⁻¹ ⊆ U →
          ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U →
          IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U => f x) →
          (∀ k : ℕ, k ≤ n + 1 → ∀ p ∈ riemannianClosedBallOf H.metric o ξ⁻¹,
            ckErr_O19 H H'.metric 1 f k p < ξ / 3) →
          ∃ e : H.Carrier ≃ H'.Carrier, ContMDiff (𝓡 3) (𝓡 3) ∞ e ∧
            ContMDiff (𝓡 3) (𝓡 3) ∞ e.symm ∧
            (∀ p, localPullInner H'.metric e p = H.metric.inner p) ∧
            ∀ p ∈ riemannianClosedBallOf H.metric o η⁻¹,
              riemannianEDistOf H'.metric (e p) (f p) < ENNReal.ofReal η)
    (hMGL : ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ ∀ H : FiniteVolumeHyperbolicModel.{u}, ∃ x : H.Carrier,
      ∀ y ∈ riemannianBallOf H.metric x a, ENNReal.ofReal c ≤ ballVolume H.metric y 2)
    : ∃ L : LateCutFamily F K slices, RicciFlowStacksProject.RetainsInnerHalfBalls L ∧ Nonempty (RicciFlowStacksProject.CuspCutLevels L) ∧ RicciFlowStacksProject.HasBufferedCutCharts L := by
  classical
  -- S153: O81 wiring: the former binders `Kth hKth hthickW'F` are produced by `thickWB_fam_O81 F`
  obtain ⟨Kth, hKth, hthickW'F⟩ := thickWB_fam_O81 F
  -- zero-order bound `hW1` (normalised form) exactly as in `A13_of_supplies_S78`
  -- S149 producer wiring (hFront := hFront_S148 Hp hRFCa; hKL70 := O72) (all `have`s are the frozen producer applications; remaining inputs are binders)
  have hscale := (hscale_of_prof_S119.{u}).choose_spec.2 Hp hprof
  have hKL82 := kl82_1_O36.{u}
  -- S153 (O79 G4/G5): hG2c leaf closed on the region contract (V3-R+), no `hU` binder
  have hG2c := hG2c_R_closed_O79 Hp hdec hP2 hprof
  have hFront := hFront_S148 Hp hRFCa
  -- S150 (via S153): hbirth / hFE / hTS / hZT from `hsurv_core_S146` (60-tube + c₀-clause chain, HZTWire_S150); no `hsurv` / `hBall` binder
  have hZT := hZT_S150 Hp hdec Ctime hP2 hFront hCapWin
  have hG2 := hG2_of_kl82_kappa_O22 Hp hdec hKL82 (hpinchS_O16 Hp) (hG2c_kappa_of_cert_O28 Hp hG2c)
  have hKcap := hKcap_S73 Hp hdec hP3 hcompat Ctime hP2
  have hKL70 := hKL70_direct_v2_O72 Hp hKcap Ctime hP2 hP5 heps
  have hcore := hcore_O31 Hp (capPtU_O56 Hp hKcap) hStrong hKL70
  have hcap := hcap_U_O56 Hp hKcap
  have hKcan := hKcan_v2_of_branchesA_O23 Hp (capPtU_O56 Hp hKcap) hcore hcap
  have hZ0 := micro_zero_order_doubled_v2_O23 Hp (micro_low_scalar_point_S33 Hp) hKcan
  have hpt := hptK_of_Z0_ZT_ZC_S113 Hp hP5 Ctime hP2 hZ0
    (fun Ctime' hP2' => by
      obtain ⟨θ, hθ, h⟩ := hZC_S64 Hp hdec hP3 hcompat Ctime' hP2'
      refine ⟨θ, hθ, fun Dcap C0 hD hC0 K' => ?_⟩
      obtain ⟨B, T, hBT⟩ := h Dcap C0 hD hC0 K'
      exact ⟨B, T, fun s hs T₀ h1 h2 pp rec h3 h4 h5 h6 h7 h8 y ρ hρ hZ0' hcap k hk =>
        hBT s hs T₀ h1 h2 pp rec ⟨h3, h4, h5, h6, h7, h8⟩ y ρ hρ hZ0' hcap k hk⟩) hZT
  obtain ⟨b, T, A, hb, hphys⟩ :=
    hW1_of_enhanced_K_S46 F K δ Hp hdec hP1 Ctime hP2 hP3 hP4
      (macroWholeBall_of_G2_CX2 Hp hdec hG2) (fun _ _ _ => microWholeBallK_of_pointwise_S44 Hp hpt K)
  have hW1 := exists_normalized_bound_of_physical_W1 F K b T A hb hphys
  -- `hextract` (LTF05a, negative branch): S38 fed with LTF03 (S32: `hP6`, `hW2`), `hW2` (CX2: the `hG2` chain above) and `hW1`
  have hW2 := W2_of_G2_CX2 Hp hdec hG2
  have hextract : ∀ hneg : EventuallyNegativeScalar_S13 F, ∀ w : ℝ,
      ThickSequenceHasHyperbolicSubsequence_S13 Hp hdec hneg w :=
    fun hneg w => thickSequenceHasHyperbolicSubsequence_S38 Hp hdec hneg
      (hLTF03_of_P6_W2_S32 Hp hdec hneg hP6 hW2) hW2 K hW1 w
  -- S149: `hW1` destructured for the hone chain (`hLTF04Ico_strong_S121` / `hWA_S132` take it at order 0), as in scratch/AxS135G3.lean
  have hW1' := hW1
  obtain ⟨b1, T1, C1, h1, h2, h3⟩ := hW1'
  -- S5: cores `B` and truncations `base` (O21), at order `K + 4`
  obtain ⟨B, ⟨base⟩⟩ := exists_bufferedCores_v2_O21 F (K + 4) hHG03
    (fun hn => no_thick_slice_points_of_not_negative_S37 Hp K hW1 hn)
    (hfam_v5_O75 F (K + 4) Kth hKth Hp hdec hHG03
      (fun hneg => hone_v5_O75 F (K + 4) Kth hKth
        (hLTF04Ico_strong_S121 Hp hdec hneg (hLTF03_of_P6_W2_S32 Hp hdec hneg hP6 hW2) hW2 ⟨b1, T1, C1, h1, h2, fun w hw s hs p r hr hrb hnc hbd hv k hk q hq =>
            h3 w hw s hs p r hr hrb hnc hbd hv k (hk.trans (Nat.zero_le K)) q hq⟩
          (hWA_S132 Hp hdec hneg (hLTF03_of_P6_W2_S32 Hp hdec hneg hP6 hW2) hW2 ⟨b1, T1, C1, h1, h2, fun w hw s hs p r hr hrb hnc hbd hv k hk q hq =>
            h3 w hw s hs p r hr hrb hnc hbd hv k (hk.trans (Nat.zero_le K)) q hq⟩ hprof) hWB_S121)
        Hp hscale hdec (hneg_S135 F)
        (hEndSfam_v5slack_O75 F Kth hHG03 hHG06 hthickW'F (fun w => hextract hneg w)))
      (fun wstar _hw count model start α Ω map hb Rold H S _hW Φ L hL =>
        hDd_of_patch_S128 F wstar 1 count model start map Rold H S Φ
          (fun i' => ⟨K + 4, α i', Ω i', hb.1 i', fun t ht => hb.2.1 i' t ht, hb.2.2.1 i',
            fun ε hε => hb.2.2.2.1 i' ε hε, fun t ht => hb.2.2.2.2.1 i' t ht,
            fun t ht => hb.2.2.2.2.2.1 i' t ht, fun t ht => hb.2.2.2.2.2.2.1 i' t ht,
            fun t ht k hk p hp => hb.2.2.2.2.2.2.2.1 i' t ht k hk p hp,
            fun t ht x hx => hb.2.2.2.2.2.2.2.2 i' t ht x hx⟩)
          (hdrift_S145 F count model start map Rold) L hL)
      hextract (HLOW_S114 F (K + 4))
      (hvolw_S100 F (K + 4) Hp (normalizedVolumeBounded_S13_unconditional_S10 Hp) hMGL))
  exact exists_late_cut_family_of_cores_v5_S69_with_buffered_cusp_levels F K hK δ hadm hdec slices htimes hnonempty B base

end GC.LongTime.Ch12
end

section
open Set Filter TopologicalSpace Manifold
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Integral.Measure
open GC.LongTime
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Hyperbolic
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace GC.LongTime.Ch11
universe u
variable {P : OrientedThreeStage.{u}} {g : P.Metric}

theorem exists_late_cut_family_of_enhanced_C11M_with_buffered_cusp_levels {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : GC.Interface.RawSurgery P g) (K : ℕ) (hK : lateDerivativeOrder ≤ K) (δ : ℝ → ℝ)
    (hadm : Ch11.hasEnhancedAdmissibilityFull_C11F F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (slices : ℕ → RegularSlice F.observation)
    (htimes : ∀ j : ℕ, (j : ℝ) < (slices j).time)
    (hnonempty : ∀ j : ℕ, Nonempty (slices j).stage.Carrier) :
    ∃ L : LateCutFamily F K slices, RicciFlowStacksProject.RetainsInnerHalfBalls L ∧ Nonempty (RicciFlowStacksProject.CuspCutLevels L) ∧ RicciFlowStacksProject.HasBufferedCutCharts L := by
  have hadm' : hasAnalyticAdmissibility F δ := hasAnalyticAdmissibility_of_full_C11F hadm
  obtain ⟨E⟩ := hadm
  exact Ch12.A09_of_supplies_S153_with_buffered_cusp_levels (F := F) (K := K) (hK := hK) (δ := δ) (hadm := hadm')
    (hdec := hdec) (slices := slices) (htimes := htimes) (hnonempty := hnonempty)
    (hHG03 := nonempty_hyperbolicTruncation_HG03.{u})
    (Hp := E.toAnalyticSurgeryProfile)
    (hP1 := p1_O2_of_C11M _ E.linked_windows) (Ctime := E.Ctime)
    (hP2 := p2_O2_of_C11M _ _ E.time_derivative) (hP3 := p3_O2_of_C11M _ E.collar_window)
    (hP4 := p4_O2_of_C11M _ E.epsilon_cone) (hP6 := p6_S23_of_C11M _ E.larger_ball_canonical)
    (hP5 := p5_O13_of_C11M _ E.late_linked_records)
    (hcompat := compat_S58_of_C11M _ E.compatible_cap_records)
    (hStrong := hStrong_of_C11M _ E.strongV1) (hprof := hprof_of_C11M _ E.model_constraints)
    (heps := heps_of_C11M _ E.epsilon_cone) (hRFCa := hRFCa_of_C11M _ E.frontier_collar_full)
    (hCapWin := hCapWin_of_C11M _)
    (hHG06 := hHG06_of_HGA_C11M.{u}) (hMGL := External.exists_thick_ball_volume_lower_MGL.{u})

end GC.LongTime.Ch11
end

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open GC.LongTime GC.Endpoint
open scoped Manifold ContDiff Topology ENNReal BigOperators

namespace RicciFlowStacksProject
universe u
variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : GC.Interface.RawSurgery P g} {K : ℕ}
  {slices : ℕ → RegularSlice F.observation}

private local instance (P : OrientedThreeStage.{u}) : MeasurableSpace P.Carrier := borel P.Carrier
private local instance (P : OrientedThreeStage.{u}) : BorelSpace P.Carrier := ⟨rfl⟩
private local instance (Y : FiniteVolumeHyperbolicModel.{u}) : MeasurableSpace Y.Carrier := borel Y.Carrier
private local instance (Y : FiniteVolumeHyperbolicModel.{u}) : BorelSpace Y.Carrier := ⟨rfl⟩
private local instance : MeasurableSpace Torus := borel _
private local instance : BorelSpace Torus := ⟨rfl⟩

/-- The model areas of all boundary tori of a compact truncation. -/
def truncationRimArea {Y : FiniteVolumeHyperbolicModel.{u}} (T : HyperbolicTruncation Y) : ℝ :=
  ∑ q : Fin T.count, (riemannianVolumeMeasure torusModel Torus (T.cusp q).torusMetric univ).toReal

/-- In curvature −1/4, a compact truncation's missing model volume is
exactly the sum of the areas of its cusp boundary tori. -/
theorem truncation_volume_add_rim_area {Y : FiniteVolumeHyperbolicModel.{u}} (T : HyperbolicTruncation Y) :
    (riemannianVolumeMeasure ThreeModel Y.Carrier Y.metric (range T.inclusion)).toReal +
      truncationRimArea T = (riemannianVolumeMeasure ThreeModel Y.Carrier Y.metric univ).toReal := by
  let μ := riemannianVolumeMeasure ThreeModel Y.Carrier Y.metric
  let _ : IsFiniteMeasure μ := ⟨Y.finite_volume⟩
  have hr : IsCompact (range T.inclusion) := isCompact_range T.inclusion.continuous
  have hm := measureReal_add_measureReal_compl (μ:=μ) hr.measurableSet
  have hn (q : Fin T.count) : riemannianVolumeMeasure torusModel Torus (T.cusp q).torusMetric univ ≠ ⊤ := by
    let _ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (T.cusp q).torusMetric
    exact measure_ne_top _ _
  have ht := congrArg ENNReal.toReal T.volume_compl_range_inclusion
  rw [ENNReal.toReal_sum (fun q _ => hn q)] at ht
  change μ.real (range T.inclusion) + truncationRimArea T = μ.real univ
  have htc : μ.real (range T.inclusion)ᶜ = truncationRimArea T := ht
  rw [← htc]
  exact hm

/-- An observed positive time in a late family. -/
abbrev cutTime (slices : ℕ → RegularSlice F.observation) (j : ℕ) : Ioi (0 : ℝ) :=
  ⟨(slices j).time, (slices j).positive⟩

/-- Actual image of the j-th compact truncated model. Before the first
cut the expression is set to the empty set. -/
def cutCoreImage (L : LateCutFamily F K slices) (i : Fin L.cores.count) (j : ℕ) :
    Set (postStage F.observation (slices j).time).Carrier :=
  if hj : L.first ≤ j then L.cores.map i (slices j).time (L.time_late j hj) ''
    range (L.truncation j i).inclusion else ∅

/-- Total rescaled slice volume outside these actual compact core images. -/
def outsideCutCores (L : LateCutFamily F K slices) (j : ℕ) : ℝ :=
  (rescaledPostMeasure F.observation (cutTime slices j)).real (⋃ i, cutCoreImage L i j)ᶜ

/-- Sum of the cusp boundary areas, measured on the model tori arising
from this slice's chosen truncations. -/
def cutRimAreaSum (L : LateCutFamily F K slices) (j : ℕ) : ℝ :=
  ∑ i : Fin L.cores.count, truncationRimArea (L.truncation j i)

private theorem bounded_volume_error_tendsto_zero {a b lower upper : ℕ → ℝ} {M : ℝ}
    (hlo : Tendsto lower atTop (𝓝 1)) (hhi : Tendsto upper atTop (𝓝 1))
    (ha : ∀ n, 0 ≤ a n ∧ a n ≤ M)
    (hs : ∀ᶠ n in atTop, lower n * a n ≤ b n ∧ b n ≤ upper n * a n) :
    Tendsto (fun n => b n - a n) atTop (𝓝 0) := by
  have hl : Tendsto (fun n => min (lower n - 1) 0 * M) atTop (𝓝 0) := by
    simpa using (((hlo.sub_const 1).min (tendsto_const_nhds (x:=(0:ℝ)))).mul_const M)
  have hu : Tendsto (fun n => max (upper n - 1) 0 * M) atTop (𝓝 0) := by
    simpa using (((hhi.sub_const 1).max (tendsto_const_nhds (x:=(0:ℝ)))).mul_const M)
  apply hl.squeeze' hu
  · filter_upwards [hs] with n hn
    calc
      _ ≤ min (lower n - 1) 0 * a n := mul_le_mul_of_nonpos_left (ha n).2 (min_le_right _ _)
      _ ≤ (lower n - 1) * a n := mul_le_mul_of_nonneg_right (min_le_left _ _) (ha n).1
      _ ≤ _ := by linarith [hn.1]
  · filter_upwards [hs] with n hn
    calc
      _ ≤ (upper n - 1) * a n := by linarith [hn.2]
      _ ≤ max (upper n - 1) 0 * a n := mul_le_mul_of_nonneg_right (le_max_left _ _) (ha n).1
      _ ≤ _ := mul_le_mul_of_nonneg_left (ha n).2 (le_max_right _ _)

/-- Even when the truncation varies with the slice, the volume of its
image differs from its model volume by a quantity tending to zero. -/
theorem cut_core_volume_error_tendsto (L : LateCutFamily F K slices) (i : Fin L.cores.count)
    (late : Tendsto (fun j => (slices j).time) atTop atTop) :
    Tendsto (fun j => (rescaledPostMeasure F.observation (cutTime slices j)).real (cutCoreImage L i j) -
      (riemannianVolumeMeasure ThreeModel (L.cores.model i).Carrier (L.cores.model i).metric
        (range (L.truncation j i).inclusion)).toReal) atTop (𝓝 0) := by
  let Y := L.cores.model i
  let μ := riemannianVolumeMeasure ThreeModel Y.Carrier Y.metric
  let S := fun j => range (L.truncation j i).inclusion
  let a := fun j => (μ (S j)).toReal
  let α := fun j => L.cores.accuracy (slices j).time
  let f := fun j => coreDensityFactor (α j)
  let upper := fun j => Real.sqrt ((1 + α j) ^ (3 : ℕ))
  have hclk : Tendsto (cutTime slices) atTop atTop := tendsto_Ioi_atTop.mpr late
  have hz : Tendsto α atTop (𝓝 0) := (persistent_accuracy_tendsto_zero L.cores).comp hclk
  have hf : Tendsto f atTop (𝓝 1) := by
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hz
    simpa only [f, coreDensityFactor, sub_zero, inv_one, one_pow, Real.sqrt_one]
      using ((hsub.inv₀ (by norm_num)).pow 3).sqrt
  have hi : Tendsto upper atTop (𝓝 1) := by
    have hadd := (tendsto_const_nhds (x := (1 : ℝ))).add hz
    simpa only [upper, add_zero, one_pow, Real.sqrt_one] using (hadd.pow 3).sqrt
  have hlo : Tendsto (fun j => (f j)⁻¹) atTop (𝓝 1) := by simpa using hf.inv₀ one_ne_zero
  apply bounded_volume_error_tendsto_zero (a:=a) (M:=(μ univ).toReal) hlo hi
  · intro j
    exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono Y.finite_volume.ne (measure_mono (subset_univ _))⟩
  · filter_upwards [eventually_ge_atTop L.first, (tendsto_order.mp hz).2 1 zero_lt_one] with j hj hjα
    let t := cutTime slices j
    let ν := rescaledPostMeasure F.observation t
    let _ : IsFiniteMeasure ν := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (scaleMetric (slices j).time⁻¹ (inv_pos.mpr (slices j).positive) (postMetric F.observation (slices j).time))
    have ht := L.time_late j hj
    have hS : MeasurableSet (S j) := (isCompact_range (L.truncation j i).inclusion.continuous).measurableSet
    have hin := L.core_in_ball j hj i
    have hpos : 0 < f j := Real.sqrt_pos.2 (pow_pos (inv_pos.mpr (sub_pos.mpr hjα)) 3)
    have hm : μ (S j) ≠ ⊤ := ne_top_of_le_ne_top Y.finite_volume.ne (measure_mono (subset_univ _))
    have hmap : cutCoreImage L i j = L.cores.map i (slices j).time ht '' S j := dite_eq_left hj
    constructor
    · have q : μ (S j) ≤ ENNReal.ofReal (f j) * ν (cutCoreImage L i j) := by
        rw [hmap]
        exact persistent_region_volume_le L.cores i ht hjα (S j) hS hin
      have b := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν _)) q
      change (f j)⁻¹ * (μ (S j)).toReal ≤ (ν (cutCoreImage L i j)).toReal
      rw [inv_mul_eq_div, div_le_iff₀ hpos, mul_comm]
      simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hpos.le] using b
    · have q : ν (cutCoreImage L i j) ≤ ENNReal.ofReal (upper j) * μ (S j) := by
        rw [hmap]
        exact persistent_region_image_volume_le L.cores i ht hjα (S j) hS hin
      have b := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm) q
      change (ν (cutCoreImage L i j)).toReal ≤ upper j * (μ (S j)).toReal
      simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (show 0 ≤ upper j from Real.sqrt_nonneg _)] using b


private theorem subtract_cut_area_identity (L : LateCutFamily F K slices) {j : ℕ} (hj : L.first ≤ j) :
    outsideCutCores L j - cutRimAreaSum L j =
      F.observation.rescaledSliceVolume (cutTime slices j) - persistentModelVolumeSum L.cores -
        ∑ i : Fin L.cores.count,
          ((rescaledPostMeasure F.observation (cutTime slices j)).real (cutCoreImage L i j) -
          (riemannianVolumeMeasure ThreeModel (L.cores.model i).Carrier (L.cores.model i).metric
            (range (L.truncation j i).inclusion)).toReal) := by
  classical
  let t := cutTime slices j
  let ν := rescaledPostMeasure F.observation t
  let _ : IsFiniteMeasure ν := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
    (scaleMetric (slices j).time⁻¹ (inv_pos.mpr (slices j).positive) (postMetric F.observation (slices j).time))
  let S := fun i : Fin L.cores.count => range (L.truncation j i).inclusion
  let N := fun i : Fin L.cores.count => (riemannianVolumeMeasure ThreeModel (L.cores.model i).Carrier
    (L.cores.model i).metric (S i)).toReal
  let H := fun i : Fin L.cores.count => (riemannianVolumeMeasure ThreeModel (L.cores.model i).Carrier
    (L.cores.model i).metric univ).toReal
  let A := fun i : Fin L.cores.count => cutCoreImage L i j
  have hs := L.time_late j hj
  have hmap (i : Fin L.cores.count) : A i = L.cores.map i t hs '' S i := dite_eq_left hj
  have hin (i : Fin L.cores.count) : S i ⊆ L.cores.domain i t :=
    (L.core_in_ball j hj i).trans (L.cores.advertised_ball i t hs)
  have hdis : Pairwise (fun i k => Disjoint (A i) (A k)) := by
    intro i k h
    rw [hmap,hmap]
    exact (L.cores.disjoint t hs h).mono (image_mono (hin i)) (image_mono (hin k))
  have hmeas (i : Fin L.cores.count) : MeasurableSet (A i) := by
    rw [hmap]
    exact ((isCompact_range (L.truncation j i).inclusion.continuous).image_of_continuousOn
      ((L.cores.smooth i t hs).continuousOn.mono (hin i))).measurableSet
  have hsum := measureReal_iUnion_fintype (μ:=ν) hdis hmeas (fun i => measure_ne_top ν (A i))
  have hcomp := measureReal_add_measureReal_compl (μ:=ν) (MeasurableSet.iUnion hmeas)
  have hH (i : Fin L.cores.count) : truncationRimArea (L.truncation j i) = H i - N i :=
    eq_sub_of_add_eq' (truncation_volume_add_rim_area _)
  have area : cutRimAreaSum L j = ∑ i, H i - ∑ i, N i := by
    unfold cutRimAreaSum
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => hH i
  change ν.real (⋃ i, A i)ᶜ - _ = F.observation.rescaledSliceVolume t -
    ∑ i, H i - ∑ i, (ν.real (A i) - N i)
  rw [← postMetric_volume_eq_rescaled F.observation t, Finset.sum_sub_distrib, ← hsum, area]
  change _ = ν.real univ - _ - _
  linarith

/-- On the actual compact truncated core images, the observed outside
volume minus the model areas of all chosen cusp rims tends to the full
volume deficit. The truncations may vary from one slice to the next. -/
theorem outside_cut_minus_rim_area_tendsto (L : LateCutFamily F K slices) {V : ℝ}
    (h : Tendsto F.observation.rescaledSliceVolume atTop (𝓝 V))
    (late : Tendsto (fun j => (slices j).time) atTop atTop) :
    Tendsto (fun j => outsideCutCores L j - cutRimAreaSum L j) atTop
      (𝓝 (V - persistentModelVolumeSum L.cores)) := by
  have hclk : Tendsto (cutTime slices) atTop atTop := tendsto_Ioi_atTop.mpr late
  have herr := tendsto_finsetSum Finset.univ (fun i _ => cut_core_volume_error_tendsto L i late)
  have ht := ((h.comp hclk).sub_const (persistentModelVolumeSum L.cores)).sub herr
  simp only [Finset.sum_const_zero, sub_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop L.first] with j hj
  exact (subtract_cut_area_identity L hj).symm

/-- If the sum of the model areas of the chosen rims tends to zero,
the outside of the compact cores has the same limiting volume as the
outside of the advertised balls. -/
theorem outside_cut_tendsto_of_rim_area_zero (L : LateCutFamily F K slices) {V : ℝ}
    (h : Tendsto F.observation.rescaledSliceVolume atTop (𝓝 V))
    (late : Tendsto (fun j => (slices j).time) atTop atTop)
    (deep : Tendsto (cutRimAreaSum L) atTop (𝓝 0)) :
    Tendsto (outsideCutCores L) atTop (𝓝 (V - persistentModelVolumeSum L.cores)) := by
  simpa only [Pi.add_def, sub_add_cancel, add_zero] using
    (outside_cut_minus_rim_area_tendsto L h late).add deep

/-- Balls at any cofinal sequence of real radii exhaust the model in
real, finite volume. -/
theorem model_volume_of_cofinal_radii (Y : FiniteVolumeHyperbolicModel.{u}) (r : ℕ → ℝ)
    (hr : Tendsto r atTop atTop) :
    Tendsto (fun j => (ballVolume Y.metric Y.basepoint (r j)).toReal) atTop
      (𝓝 (riemannianVolumeMeasure ThreeModel Y.Carrier Y.metric univ).toReal) := by
  let μ := riemannianVolumeMeasure ThreeModel Y.Carrier Y.metric
  have h := (ENNReal.tendsto_toReal Y.finite_volume.ne).comp (hyperbolic_model_ball_exhaustion Y)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨n,hn⟩ := ((tendsto_order.mp h).1 a ha).exists
    filter_upwards [(tendsto_atTop.mp hr (n : ℝ))] with j hj
    apply hn.trans_le
    apply ENNReal.toReal_mono (ne_top_of_le_ne_top Y.finite_volume.ne (measure_mono (subset_univ _)))
    exact measure_mono (riemannianBallOf_mono _ _ hj)
  · intro a ha
    exact Eventually.of_forall (fun j => (ENNReal.toReal_mono Y.finite_volume.ne
      (show ballVolume Y.metric Y.basepoint (r j) ≤ μ univ from measure_mono (subset_univ _))).trans_lt ha)

/-- When each chosen compact truncation contains the half-radius ball
from the construction, the total area of its actual model cusp rims tends
to zero. The number of rims may vary with the slice. -/
theorem cut_rim_areas_tendsto_zero_of_half_balls (L : LateCutFamily F K slices)
    (late : Tendsto (fun j => (slices j).time) atTop atTop)
    (inside : ∀ j, L.first ≤ j → ∀ i : Fin L.cores.count,
      riemannianClosedBallOf (L.cores.model i).metric (L.cores.model i).basepoint
        ((L.cores.accuracy (slices j).time)⁻¹ / 2) ⊆ interior (range (L.truncation j i).inclusion)) :
    Tendsto (cutRimAreaSum L) atTop (𝓝 0) := by
  let r := fun j => (L.cores.accuracy (slices j).time)⁻¹ / 2
  have hclk : Tendsto (cutTime slices) atTop atTop := tendsto_Ioi_atTop.mpr late
  have hwide := (advertised_radius_tendsto_atTop L.cores).comp hclk
  have hr : Tendsto r atTop atTop := by
    apply tendsto_atTop.mpr
    intro a
    filter_upwards [(tendsto_atTop.mp hwide (a*2))] with j hj
    change a ≤ (L.cores.accuracy (slices j).time)⁻¹ / 2
    exact (le_div_iff₀ (by norm_num : (0:ℝ)<2)).2 hj
  have hf (i : Fin L.cores.count) : Tendsto (fun j => truncationRimArea (L.truncation j i)) atTop (𝓝 0) := by
    let Y := L.cores.model i
    let μ := riemannianVolumeMeasure ThreeModel Y.Carrier Y.metric
    have hmodel := model_volume_of_cofinal_radii Y r hr
    change Tendsto (fun j => (ballVolume Y.metric Y.basepoint (r j)).toReal) atTop (𝓝 (μ univ).toReal) at hmodel
    have hgap : Tendsto (fun j => (μ univ).toReal - (ballVolume Y.metric Y.basepoint (r j)).toReal)
        atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := (μ univ).toReal)).sub hmodel
    apply (tendsto_const_nhds (x := (0:ℝ))).squeeze' hgap
    · exact Eventually.of_forall (fun _ => Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg))
    · filter_upwards [eventually_ge_atTop L.first] with j hj
      have hsub : riemannianBallOf Y.metric Y.basepoint (r j) ⊆ range (L.truncation j i).inclusion := by
        intro x hx
        exact interior_subset (inside j hj i
          (show riemannianEDistOf Y.metric Y.basepoint x ≤ ENNReal.ofReal (r j) from
            (show riemannianEDistOf Y.metric Y.basepoint x < ENNReal.ofReal (r j) from hx).le))
      have hb := ENNReal.toReal_mono (ne_top_of_le_ne_top Y.finite_volume.ne (measure_mono (subset_univ _)))
        (measure_mono (μ:=μ) hsub)
      have harea := truncation_volume_add_rim_area (L.truncation j i)
      change (μ (range (L.truncation j i).inclusion)).toReal + _ = (μ univ).toReal at harea
      change (μ (riemannianBallOf Y.metric Y.basepoint (r j))).toReal ≤ _ at hb
      change truncationRimArea _ ≤ (μ univ).toReal - (μ (riemannianBallOf Y.metric Y.basepoint (r j))).toReal
      linarith
  change Tendsto (fun j => ∑ i, truncationRimArea (L.truncation j i)) atTop (𝓝 0)
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => hf i)

end RicciFlowStacksProject

end

section
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open GC.LongTime RicciFlow.Geometrization.HamiltonCuspDisk

namespace RicciFlowStacksProject
universe u

/-- Starting at the prescribed closed oriented metric one can choose a single
surgery flow and, along each cofinal sequence of nonempty regular slices, actual
compact hyperbolic cuts whose rim areas vanish. Their exterior in the rescaled
slice has limiting volume equal to the total volume deficit. All seam groups
inject into their own slice components. -/
theorem exists_cusp_cuts_with_vanishing_rim_area
    (P : OrientedThreeStage.{u}) (g : P.Metric) :
    ∃ (δ : ℝ → ℝ) (F : GC.Interface.RawSurgery P g) (E : Ch11.EnhancedSurgeryProfileFull_C11F F δ),
      AntitoneOn δ (Ici 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧
      (∀ b (hb : 0 ≤ b), compactCapVolume (F.observation.observe b hb)) ∧
      (let c := E.toAnalyticSurgeryProfile.scalarShift
       Antitone (F.observation.normalizedVolumeCurve c) ∧ Tendsto F.observation.rescaledSliceVolume atTop
         (𝓝 (⨅ t : ℝ, F.observation.normalizedVolumeCurve c t))) ∧
      ∀ (K : ℕ), lateDerivativeOrder ≤ K → ∀ slices : ℕ → RegularSlice F.observation,
        (∀ j : ℕ, (j : ℝ) < (slices j).time) → (∀ j : ℕ, Nonempty (slices j).stage.Carrier) →
        ∃ L : LateCutFamily F K slices, RetainsInnerHalfBalls L ∧
          Tendsto (cutRimAreaSum L) atTop (𝓝 0) ∧
          Tendsto (outsideCutCores L) atTop
            (𝓝 ((⨅ t : ℝ, F.observation.normalizedVolumeCurve E.toAnalyticSurgeryProfile.scalarShift t) -
              persistentModelVolumeSum L.cores)) ∧
          ∀ j : ℕ, L.first ≤ j → ∀ C : ConnectedComponents (slices j).stage.Carrier,
            (L.decomposition j C).reconstructionAtlas.Incompressible (L.decomposition j C).reconstruction := by
  obtain ⟨δ, F, E, ha, hd, hcap, hvol⟩ := exists_enhanced_surgery_with_cap_volume P g
  refine ⟨δ, F, E, ha, hd, hcap, hvol, ?_⟩
  intro K hK slices htimes hne
  obtain ⟨L, hinside, _, _⟩ := Ch11.exists_late_cut_family_of_enhanced_C11M_with_buffered_cusp_levels
    F K hK δ ⟨E⟩ hd slices htimes hne
  have late : Tendsto (fun j => (slices j).time) atTop atTop :=
    tendsto_atTop_mono (fun j => (htimes j).le) tendsto_natCast_atTop_atTop
  have harea := cut_rim_areas_tendsto_zero_of_half_balls L late hinside
  exact ⟨L, hinside, harea, outside_cut_tendsto_of_rim_area_zero L hvol.2 late harea,
    fun j hj C s x => cusp_incompressible_via_fixed_meridian hK E.toAnalyticSurgeryProfile hd L j hj C s x⟩

end RicciFlowStacksProject
end
end

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open GC.LongTime GC.Endpoint
open scoped Manifold ContDiff Topology ENNReal BigOperators

namespace RicciFlowStacksProject
universe u
variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : GC.Interface.RawSurgery P g}
  {K : ℕ} {slices : ℕ → RegularSlice F.observation}

private local instance : MeasurableSpace Torus := borel _
private local instance : BorelSpace Torus := ⟨rfl⟩

/-- The zero-height horotorus of the specified cusp in the hyperbolic model. -/
def modelCuspRim {Y : FiniteVolumeHyperbolicModel.{u}} (T : HyperbolicTruncation Y)
    (q : Fin T.count) : Torus → Y.Carrier := T.cuspMap q ∘ cuspSlice halfZero

private theorem modelCuspRim_smooth {Y : FiniteVolumeHyperbolicModel.{u}} (T : HyperbolicTruncation Y)
    (q : Fin T.count) : ContMDiff torusModel ThreeModel ∞ (modelCuspRim T q) :=
  (T.cuspEmbedding q).contMDiff.comp (cuspSlice_contMDiff halfZero)

/-- The model horotorus has exactly its flat cusp metric on all tangent vectors. -/
theorem modelCuspRim_inner {Y : FiniteVolumeHyperbolicModel.{u}} (T : HyperbolicTruncation Y)
    (q : Fin T.count) (x : Torus) (v w : TangentSpace torusModel x) :
    Y.metric.inner (modelCuspRim T q x) (mfderiv torusModel ThreeModel (modelCuspRim T q) x v)
      (mfderiv torusModel ThreeModel (modelCuspRim T q) x w) = (T.cusp q).torusMetric.inner x v w := by
  have hc := mfderiv_comp (I:=torusModel) (I':=halfCollarModel) (I'':=ThreeModel) x
    ((T.cuspEmbedding q).contMDiff.mdifferentiableAt (by simp))
    ((cuspSlice_contMDiff halfZero).mdifferentiableAt (by simp))
  simp only [modelCuspRim, hc, Function.comp_apply]
  apply (T.cuspIsometry q (cuspSlice halfZero x) (mfderiv torusModel halfCollarModel (cuspSlice halfZero) x v)
    (mfderiv torusModel halfCollarModel (cuspSlice halfZero) x w)).trans
  have he := (T.cusp q).cuspSlice_inner halfZero x v w
  have hz : (halfZero : EuclideanHalfSpace 1).val 0 = 0 := rfl
  simpa only [hz, neg_zero, Real.exp_zero, one_mul] using he

/-- The actual parametrization of a cutting torus in a sufficiently late slice. -/
def transportedCuspRim (L : LateCutFamily F K slices) {j : ℕ} (hj : L.first ≤ j)
    (i : Fin L.cores.count) (q : Fin (L.truncation j i).count) :
    Torus → (postStage F.observation (slices j).time).Carrier :=
  L.cores.map i (slices j).time (L.time_late j hj) ∘ modelCuspRim (L.truncation j i) q

private theorem modelCuspRim_in_ball (L : LateCutFamily F K slices) {j : ℕ} (hj : L.first ≤ j)
    (i : Fin L.cores.count) (q : Fin (L.truncation j i).count) (x : Torus) :
    modelCuspRim (L.truncation j i) q x ∈ L.cores.ballOpen_BD i (slices j).time := by
  apply L.core_in_ball j hj i
  exact ⟨(L.truncation j i).boundary.torusMap q x, ((L.truncation j i).cusp_zero q x).symm⟩

private theorem transportedCuspRim_smooth (L : LateCutFamily F K slices) {j : ℕ} (hj : L.first ≤ j)
    (i : Fin L.cores.count) (q : Fin (L.truncation j i).count) :
    ContMDiff torusModel ThreeModel ∞ (transportedCuspRim L hj i q) :=
  (L.cores.smooth i (slices j).time (L.time_late j hj)).comp_contMDiff
    (modelCuspRim_smooth _ q) (fun x => L.cores.advertised_ball i _ (L.time_late j hj)
      (modelCuspRim_in_ball L hj i q x))

/-- On every tangent vector to the actual rim, the squared length in the
rescaled slice differs from the model value by a relative error at most α. -/
theorem transportedCuspRim_tangent_comparison (L : LateCutFamily F K slices) {j : ℕ}
    (hj : L.first ≤ j) (i : Fin L.cores.count) (q : Fin (L.truncation j i).count)
    (x : Torus) (v : TangentSpace torusModel x) :
    let c := L.cores.accuracy (slices j).time
    let t := (slices j).time
    let b := scaleMetric t⁻¹ (inv_pos.mpr (slices j).positive) (postMetric F.observation t)
    let f := transportedCuspRim L hj i q
    let d := mfderiv torusModel ThreeModel f x v
    let m := ((L.truncation j i).cusp q).torusMetric.inner x v v
    (1-c)*m ≤ b.inner (f x) d d ∧ b.inner (f x) d d ≤ (1+c)*m := by
  let t := (slices j).time
  let κ := modelCuspRim (L.truncation j i) q
  let φ := L.cores.map i t (L.time_late j hj)
  have hκ := (modelCuspRim_smooth (L.truncation j i) q).mdifferentiableAt (x:=x) (by simp)
  have hin := modelCuspRim_in_ball L hj i q x
  have hφ : MDifferentiableAt ThreeModel ThreeModel φ (κ x) :=
    ((L.cores.smooth i t (L.time_late j hj)).mdifferentiableOn (by simp)).mdifferentiableAt
      ((L.cores.domain i t).isOpen.mem_nhds (L.cores.advertised_ball i t (L.time_late j hj) hin))
  have he : mfderiv torusModel ThreeModel (transportedCuspRim L hj i q) x v =
      mfderiv ThreeModel ThreeModel φ (κ x) (mfderiv torusModel ThreeModel κ x v) := by
    rw [transportedCuspRim, mfderiv_comp x hφ hκ]
    rfl
  have h := L.cores.inner_comparison_of_metric_error_BD i t (L.time_late j hj) hin
    (mfderiv torusModel ThreeModel κ x v)
  have hm := modelCuspRim_inner (L.truncation j i) q x v v
  dsimp only
  rw [he]
  change (1 - _) * _ ≤ t⁻¹ * _ ∧ t⁻¹ * _ ≤ (1 + _) * _
  dsimp only [κ] at h
  rw [hm] at h
  exact h


/-- A particular represented seam embeds as a closed torus in the actual slice.
The chart is injective on its open domain, and the compact source makes its
image closed. -/
theorem transportedCuspRim_isClosedEmbedding (L : LateCutFamily F K slices) {j : ℕ}
    (hj : L.first ≤ j) (i : Fin L.cores.count) (q : Fin (L.truncation j i).count) :
    _root_.Topology.IsClosedEmbedding (transportedCuspRim L hj i q) := by
  let t := (slices j).time
  let ht := L.time_late j hj
  let κ := modelCuspRim (L.truncation j i) q
  have hc := (transportedCuspRim_smooth L hj i q).continuous
  refine .of_continuous_injective_isClosedMap hc ?_ (fun A hA => (hA.isCompact.image hc).isClosed)
  intro x y hxy
  have hd (x : Torus) : κ x ∈ L.cores.domain i t :=
    L.cores.advertised_ball i t ht (modelCuspRim_in_ball L hj i q x)
  have he : (⟨κ x, hd x⟩ : L.cores.domain i t) = ⟨κ y, hd y⟩ :=
    (L.cores.embedding i t ht).isEmbedding.injective hxy
  have hm : κ x = κ y := congrArg Subtype.val he
  exact (cuspSlice_isEmbedding halfZero).injective
    (((L.truncation j i).cuspEmbedding q).isEmbedding.injective hm)

private theorem transportedCuspRim_deriv_injective (L : LateCutFamily F K slices) {j : ℕ}
    (hj : L.first ≤ j) (ha : L.cores.accuracy (slices j).time < 1)
    (i : Fin L.cores.count) (q : Fin (L.truncation j i).count) (x : Torus) :
    Function.Injective (mfderiv torusModel ThreeModel (transportedCuspRim L hj i q) x) := by
  intro v w he
  by_contra hn
  have hv := ((L.truncation j i).cusp q).torusMetric.pos x (v-w) (sub_ne_zero.mpr hn)
  have h := (transportedCuspRim_tangent_comparison L hj i q x (v-w)).1
  have hz : mfderiv torusModel ThreeModel (transportedCuspRim L hj i q) x (v-w) = 0 := by
    rw [map_sub, he, sub_self]
  rw [hz] at h
  exact (not_lt_of_ge (by simpa using h)) (mul_pos (sub_pos.mpr ha) hv)

/-- The smooth metric induced on the cutting torus by the rescaled metric of
the ambient time slice, using the actual comparison map in the cut family. -/
def transportedCuspRimMetric (L : LateCutFamily F K slices) {j : ℕ}
    (hj : L.first ≤ j) (ha : L.cores.accuracy (slices j).time < 1)
    (i : Fin L.cores.count) (q : Fin (L.truncation j i).count) : SmoothRiemannianMetric torusModel Torus :=
  (scaleMetric (slices j).time⁻¹ (inv_pos.mpr (slices j).positive) (postMetric F.observation (slices j).time)).pullbackOfImmersion
    (I := torusModel) (transportedCuspRim L hj i q) (transportedCuspRim_smooth L hj i q)
    (transportedCuspRim_deriv_injective L hj ha i q)

/-- The intrinsic two-dimensional area of the torus in the indicated metric. -/
def cuspTorusArea (b : SmoothRiemannianMetric torusModel Torus) : ℝ :=
  (riemannianVolumeMeasure torusModel Torus b univ).toReal

private theorem cuspTorusArea_le (a b : SmoothRiemannianMetric torusModel Torus) {Q : ℝ} (hp : 0 < Q)
    (h : ∀ x (v : TangentSpace torusModel x), b.inner x v v ≤ Q * a.inner x v v) :
    cuspTorusArea b ≤ Q * cuspTorusArea a := by
  have h0 := PDE.RicciFlow.Perelman.KappaSolutions.riemannianVolumeMeasure_le_on a b
    MeasurableSet.univ hp (fun x _ v => h x v)
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2 := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin]
  have h1 : riemannianVolumeMeasure torusModel Torus b univ ≤ ENNReal.ofReal Q *
      riemannianVolumeMeasure torusModel Torus a univ := by
    simpa only [hdim, Real.sqrt_sq hp.le] using h0
  let _ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace a
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h1
  simpa only [cuspTorusArea, ENNReal.toReal_mul, ENNReal.toReal_ofReal hp.le] using h2

/-- The sharp dimension-two density bounds control the area of each actual
embedded seam. They hold at finite time before taking a limit. -/
theorem transportedCuspRim_area_bounds (L : LateCutFamily F K slices) {j : ℕ}
    (hj : L.first ≤ j) (ha : L.cores.accuracy (slices j).time < 1)
    (i : Fin L.cores.count) (q : Fin (L.truncation j i).count) :
    let c := L.cores.accuracy (slices j).time
    let a := cuspTorusArea ((L.truncation j i).cusp q).torusMetric
    let b := cuspTorusArea (transportedCuspRimMetric L hj ha i q)
    (1-c)*a ≤ b ∧ b ≤ (1+c)*a := by
  let c := L.cores.accuracy (slices j).time
  let a := ((L.truncation j i).cusp q).torusMetric
  let b := transportedCuspRimMetric L hj ha i q
  have hc : 0 < c := L.cores.accuracy_pos _ (L.time_late j hj)
  have hmin : 0 < 1-c := sub_pos.mpr ha
  have hmax : 0 < 1+c := by linarith
  have hq (x : Torus) (v : TangentSpace torusModel x) :
      (1-c)*a.inner x v v ≤ b.inner x v v ∧ b.inner x v v ≤ (1+c)*a.inner x v v := by
    change (1-c)*a.inner x v v ≤ (transportedCuspRimMetric L hj ha i q).inner x v v ∧
      (transportedCuspRimMetric L hj ha i q).inner x v v ≤ _
    rw [transportedCuspRimMetric, SmoothRiemannianMetric.pullbackOfImmersion_inner]
    exact transportedCuspRim_tangent_comparison L hj i q x v
  refine ⟨?_, cuspTorusArea_le a b hmax (fun x v => (hq x v).2)⟩
  have h := cuspTorusArea_le b a (inv_pos.mpr hmin)
    (fun x v => (le_inv_mul_iff₀ hmin).2 (hq x v).1)
  exact (le_inv_mul_iff₀ hmin).1 h


/-- The sum of the intrinsic two-dimensional areas of the actual transported
seams. The zero convention before the cut/chart estimates have started has no
bearing on any late-time limit. -/
def transportedCutAreaSum (L : LateCutFamily F K slices) (j : ℕ) : ℝ :=
  if h : L.first ≤ j ∧ L.cores.accuracy (slices j).time < 1 then
    ∑ i : Fin L.cores.count, ∑ q : Fin (L.truncation j i).count,
      cuspTorusArea (transportedCuspRimMetric L h.1 h.2 i q)
  else 0

/-- Finite-time, two-sided estimate for the sum of the actual torus areas.
The number of tori in each model may vary with the cut index. -/
theorem transportedCutAreaSum_bounds (L : LateCutFamily F K slices) {j : ℕ}
    (hj : L.first ≤ j) (ha : L.cores.accuracy (slices j).time < 1) :
    let c := L.cores.accuracy (slices j).time
    (1-c)*cutRimAreaSum L j ≤ transportedCutAreaSum L j ∧
    transportedCutAreaSum L j ≤ (1+c)*cutRimAreaSum L j := by
  have hh : L.first ≤ j ∧ L.cores.accuracy (slices j).time < 1 := ⟨hj,ha⟩
  constructor
  · have h := Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin L.cores.count) _ =>
      Finset.sum_le_sum (s:=Finset.univ) (fun (q : Fin (L.truncation j i).count) _ =>
        (transportedCuspRim_area_bounds L hj ha i q).1))
    simpa only [transportedCutAreaSum, dite_eq_left hh, cutRimAreaSum, truncationRimArea,
      cuspTorusArea, Finset.mul_sum] using h
  · have h := Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin L.cores.count) _ =>
      Finset.sum_le_sum (s:=Finset.univ) (fun (q : Fin (L.truncation j i).count) _ =>
        (transportedCuspRim_area_bounds L hj ha i q).2))
    simpa only [transportedCutAreaSum, dite_eq_left hh, cutRimAreaSum, truncationRimArea,
      cuspTorusArea, Finset.mul_sum] using h

private theorem cutRimAreaSum_bounds (L : LateCutFamily F K slices) (j : ℕ) :
    0 ≤ cutRimAreaSum L j ∧ cutRimAreaSum L j ≤ persistentModelVolumeSum L.cores := by
  constructor
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  · apply Finset.sum_le_sum
    intro i _
    have h := truncation_volume_add_rim_area (L.truncation j i)
    linarith [ENNReal.toReal_nonneg (a:=riemannianVolumeMeasure ThreeModel (L.cores.model i).Carrier
      (L.cores.model i).metric (range (L.truncation j i).inclusion))]

/-- The difference between the actual cutting area and the model area goes
to zero even for an arbitrary late-cut family. The error is bounded by chart
accuracy times the finite total model volume. -/
theorem transported_cut_area_error_tendsto_zero (L : LateCutFamily F K slices)
    (late : Tendsto (fun j => (slices j).time) atTop atTop) :
    Tendsto (fun j => transportedCutAreaSum L j - cutRimAreaSum L j) atTop (𝓝 0) := by
  let c := fun j => L.cores.accuracy (slices j).time
  let V := persistentModelVolumeSum L.cores
  have hclk : Tendsto (cutTime slices) atTop atTop := tendsto_Ioi_atTop.mpr late
  have hc : Tendsto c atTop (𝓝 0) := (persistent_accuracy_tendsto_zero L.cores).comp hclk
  have hlim : Tendsto (fun j => c j * V) atTop (𝓝 0) := by
    simpa only [zero_mul] using hc.mul_const V
  have hupper := (tendsto_order.mp hc).2 1 zero_lt_one
  have hbound : ∀ᶠ j in atTop,
      -(c j*V) ≤ transportedCutAreaSum L j - cutRimAreaSum L j ∧
      transportedCutAreaSum L j - cutRimAreaSum L j ≤ c j*V := by
    filter_upwards [eventually_ge_atTop L.first, hupper] with j hj ha
    have h := transportedCutAreaSum_bounds L hj ha
    have hb := (cutRimAreaSum_bounds L j).2
    have hα : 0 ≤ c j := (L.cores.accuracy_pos _ (L.time_late j hj)).le
    have hm : c j*cutRimAreaSum L j ≤ c j*V := mul_le_mul_of_nonneg_left hb hα
    change (1-c j)*_ ≤ _ ∧ _ ≤ (1+c j)*_ at h
    constructor <;> linarith only [h.1,h.2,hm]
  apply (show Tendsto (fun j => -(c j*V)) atTop (𝓝 0) by simpa using hlim.neg).squeeze' hlim
  · exact hbound.mono (fun _ h => h.1)
  · exact hbound.mono (fun _ h => h.2)

/-- Using the actual two-dimensional areas to correct the exterior volume
has the same limit for any family, including cuts of varying depth. -/
theorem outside_cut_minus_transported_area_tendsto (L : LateCutFamily F K slices) {V : ℝ}
    (h : Tendsto F.observation.rescaledSliceVolume atTop (𝓝 V))
    (late : Tendsto (fun j => (slices j).time) atTop atTop) :
    Tendsto (fun j => outsideCutCores L j - transportedCutAreaSum L j) atTop
      (𝓝 (V - persistentModelVolumeSum L.cores)) := by
  have ht := (outside_cut_minus_rim_area_tendsto L h late).sub (transported_cut_area_error_tendsto_zero L late)
  simpa only [Pi.sub_apply, sub_sub_sub_cancel_right, sub_zero] using ht

/-- Intrinsic two-dimensional area in the actual rescaled slices vanishes
for a family retaining the inner half balls. -/
theorem transported_area_tendsto_zero_of_half_balls (L : LateCutFamily F K slices)
    (late : Tendsto (fun j => (slices j).time) atTop atTop) (inside : RetainsInnerHalfBalls L) :
    Tendsto (transportedCutAreaSum L) atTop (𝓝 0) := by
  have h := (transported_cut_area_error_tendsto_zero L late).add (cut_rim_areas_tendsto_zero_of_half_balls L late inside)
  simpa only [Pi.add_apply, sub_add_cancel, add_zero] using h

end RicciFlowStacksProject
end

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open GC.LongTime GC.Endpoint RicciFlow.Geometrization.HamiltonCuspDisk
open scoped Manifold ContDiff Topology ENNReal BigOperators

namespace RicciFlowStacksProject
universe u
variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : GC.Interface.RawSurgery P g}
  {K : ℕ} {slices : ℕ → RegularSlice F.observation}

private theorem at_level_matches_base_rim {Y : FiniteVolumeHyperbolicModel.{u}}
    (base T : HyperbolicTruncation Y) {S : ℝ} (hS : 2 ≤ S)
    (he : T = Ch12.truncationAtLevel_C1 base hS) (q : Fin T.count) :
    ∃ p : Fin base.count, ∀ x (v : TangentSpace torusModel x),
      (T.cusp q).torusMetric.inner x v v = Real.exp (-S)*(base.cusp p).torusMetric.inner x v v := by
  subst T
  exact ⟨q, fun x v => Ch12.truncationAtLevel_cusp_torusMetric_C1 base hS q x v v⟩

/-- Intrinsic diameter on each actual seam has one bound for all models
and all ports. Each factor has a geometric meaning: the chart changes
lengths by at most √(1+α), and a depth-S horotorus has its lengths scaled
by exp(−S/2) relative to its fixed cusp shape. -/
theorem transported_cusp_diameter_bound (L : LateCutFamily F K slices) (levels : CuspCutLevels L) :
    ∃ D : ℝ, 0 < D ∧ ∀ j (hj : L.first ≤ j) (ha : L.cores.accuracy (slices j).time < 1)
      (i : Fin L.cores.count) (q : Fin (L.truncation j i).count) (x y : Torus),
      riemannianEDistOf (transportedCuspRimMetric L hj ha i q) x y ≤
        ENNReal.ofReal (Real.sqrt ((1 + L.cores.accuracy (slices j).time)*Real.exp (-(levels.depth j))) * D) := by
  classical
  let Port := Σ i : Fin L.cores.count, Fin (levels.base i).count
  choose d hd using fun a : Port => exists_riemannianEDistOf_le_of_compact
    (I:=torusModel) ((levels.base a.1).cusp a.2).torusMetric
  let d₀ := ∑ a : Port, max (d a) 0
  have hd₀ : 0 ≤ d₀ := Finset.sum_nonneg (fun a _ => le_max_right (d a) 0)
  refine ⟨max d₀ 0 + 1, by positivity, ?_⟩
  intro j hj ha i q x y
  let c := L.cores.accuracy (slices j).time
  have hc : 0 < c := L.cores.accuracy_pos _ (L.time_late j hj)
  obtain ⟨p,hp⟩ := at_level_matches_base_rim (levels.base i) (L.truncation j i)
    (levels.two_le j) (levels.atLevel j i) q
  let base := ((levels.base i).cusp p).torusMetric
  let b := transportedCuspRimMetric L hj ha i q
  have hdist (x y : Torus) : riemannianEDistOf base x y ≤ ENNReal.ofReal d₀ := by
    let a : Port := ⟨i,p⟩
    apply (hd a x y).trans (ENNReal.ofReal_le_ofReal ?_)
    exact (le_max_left (d a) 0).trans (Finset.single_le_sum (fun b _ => le_max_right (d b) 0) (Finset.mem_univ a))
  have hpos : 0 < (1+c)*Real.exp (-(levels.depth j)) := mul_pos (by linarith) (Real.exp_pos _)
  apply riemannianEDistOf_le_of_inner_le_mul base b hpos _ hdist x y
  intro z v
  have hh := (transportedCuspRim_tangent_comparison L hj i q z v).2
  have he := hp z v
  change b.inner z v v ≤ ((1+c) * Real.exp (-(levels.depth j))) * base.inner z v v
  rw [mul_assoc, ← he]
  exact hh

/-- For every ε>0, every sufficiently late index admits the required chart,
and any two points of any cutting torus are intrinsically at distance ≤ ε.
This quantifies over all pairs of points and all cusps in the family at once. -/
theorem transported_cusp_diameters_tend_to_zero (L : LateCutFamily F K slices)
    (levels : CuspCutLevels L) (late : Tendsto (fun j => (slices j).time) atTop atTop) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∃ (hj : L.first ≤ j) (ha : L.cores.accuracy (slices j).time < 1),
      ∀ (i : Fin L.cores.count) (q : Fin (L.truncation j i).count) (x y : Torus),
        riemannianEDistOf (transportedCuspRimMetric L hj ha i q) x y ≤ ENNReal.ofReal ε := by
  intro ε hε
  obtain ⟨D, _, hD⟩ := transported_cusp_diameter_bound L levels
  let c := fun j => L.cores.accuracy (slices j).time
  have hclk : Tendsto (cutTime slices) atTop atTop := tendsto_Ioi_atTop.mpr late
  have hc : Tendsto c atTop (𝓝 0) := (persistent_accuracy_tendsto_zero L.cores).comp hclk
  have hr := (advertised_radius_tendsto_atTop L.cores).comp hclk
  have hS : Tendsto levels.depth atTop atTop := by
    apply tendsto_atTop.mpr
    intro B
    filter_upwards [tendsto_atTop.mp hr (2*B)] with j hj
    apply le_trans _ (levels.radius_le j)
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    change 2*B ≤ (L.cores.accuracy (slices j).time)⁻¹ at hj
    linarith only [hj]
  have he : Tendsto (fun j => Real.exp (-(levels.depth j))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hS)
  have hQ : Tendsto (fun j => (1+c j)*Real.exp (-(levels.depth j))) atTop (𝓝 0) := by
    simpa only [mul_zero] using ((tendsto_const_nhds (x := (1:ℝ))).add hc).mul he
  have hbound : Tendsto (fun j => Real.sqrt ((1+c j)*Real.exp (-(levels.depth j))) * D) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, zero_mul] using hQ.sqrt.mul_const D
  filter_upwards [eventually_ge_atTop L.first, (tendsto_order.mp hc).2 1 zero_lt_one,
    (tendsto_order.mp hbound).2 ε hε] with j hj ha hb
  exact ⟨hj, ha, fun i q x y => (hD j hj ha i q x y).trans (ENNReal.ofReal_le_ofReal hb.le)⟩

/-- The actual embedded torus areas and all intrinsic torus diameters tend
to zero along cuts supplied by one flow starting at the given metric. The
rescaled exterior volume and π₁-injectivity concern exactly the same seams. -/
theorem exists_surgery_with_small_incompressible_cusp_tori
    (P : OrientedThreeStage.{u}) (g : P.Metric) :
    ∃ (δ : ℝ → ℝ) (F : GC.Interface.RawSurgery P g) (E : Ch11.EnhancedSurgeryProfileFull_C11F F δ),
      AntitoneOn δ (Ici 0) ∧ (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧
      (∀ b (hb : 0 ≤ b), compactCapVolume (F.observation.observe b hb)) ∧
      (let c := E.toAnalyticSurgeryProfile.scalarShift
       Antitone (F.observation.normalizedVolumeCurve c) ∧ Tendsto F.observation.rescaledSliceVolume atTop
         (𝓝 (⨅ t : ℝ, F.observation.normalizedVolumeCurve c t))) ∧
      ∀ (K : ℕ), lateDerivativeOrder ≤ K → ∀ slices : ℕ → RegularSlice F.observation,
        (∀ j : ℕ, (j : ℝ) < (slices j).time) → (∀ j : ℕ, Nonempty (slices j).stage.Carrier) →
        ∃ L : LateCutFamily F K slices, Nonempty (CuspCutLevels L) ∧ RetainsInnerHalfBalls L ∧
          Tendsto (transportedCutAreaSum L) atTop (𝓝 0) ∧
          (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∃ (hj : L.first ≤ j) (ha : L.cores.accuracy (slices j).time < 1),
            ∀ (i : Fin L.cores.count) (q : Fin (L.truncation j i).count) (x y : Torus),
              riemannianEDistOf (transportedCuspRimMetric L hj ha i q) x y ≤ ENNReal.ofReal ε) ∧
          Tendsto (outsideCutCores L) atTop
            (𝓝 ((⨅ t : ℝ, F.observation.normalizedVolumeCurve E.toAnalyticSurgeryProfile.scalarShift t) -
              persistentModelVolumeSum L.cores)) ∧
          ∀ j : ℕ, L.first ≤ j → ∀ C : ConnectedComponents (slices j).stage.Carrier,
            (L.decomposition j C).reconstructionAtlas.Incompressible (L.decomposition j C).reconstruction := by
  obtain ⟨δ,F,E,ha,hd,hcap,hvol⟩ := exists_enhanced_surgery_with_cap_volume P g
  refine ⟨δ,F,E,ha,hd,hcap,hvol,?_⟩
  intro K hK slices ht hne
  obtain ⟨L,hinside,⟨levels⟩,_⟩ := Ch11.exists_late_cut_family_of_enhanced_C11M_with_buffered_cusp_levels
    F K hK δ ⟨E⟩ hd slices ht hne
  have late : Tendsto (fun j => (slices j).time) atTop atTop :=
    tendsto_atTop_mono (fun j => (ht j).le) tendsto_natCast_atTop_atTop
  have hmodel := cut_rim_areas_tendsto_zero_of_half_balls L late hinside
  exact ⟨L,⟨levels⟩,hinside,transported_area_tendsto_zero_of_half_balls L late hinside,
    transported_cusp_diameters_tend_to_zero L levels late, outside_cut_tendsto_of_rim_area_zero L hvol.2 late hmodel,
    fun j hj C s x => cusp_incompressible_via_fixed_meridian hK E.toAnalyticSurgeryProfile hd L j hj C s x⟩

end RicciFlowStacksProject
end

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open GC.LongTime GC.Endpoint RicciFlow.Geometrization.HamiltonCuspDisk
open scoped Manifold ContDiff Topology ENNReal BigOperators

namespace RicciFlowStacksProject
universe u
variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : GC.Interface.RawSurgery P g}
  {K : ℕ} {slices : ℕ → RegularSlice F.observation}

private local instance (Y : FiniteVolumeHyperbolicModel.{u}) : MeasurableSpace Y.Carrier := borel Y.Carrier
private local instance (Y : FiniteVolumeHyperbolicModel.{u}) : BorelSpace Y.Carrier := ⟨rfl⟩

/-- The actual metric on an observed positive time slice after division by time. -/
abbrev rescaledStageMetric (O : ObservationTower P g) (t : ℝ) (ht : 0 < t) :
    (postStage O t).Metric := scaleMetric t⁻¹ (inv_pos.mpr ht) (postMetric O t)

/-- A factor-two buffered chart controls an actual ambient ball at each point
of the advertised model ball. The radius is the genuine, finite lower
curvature radius at the image point, including when the point moves in a cusp. -/
theorem buffered_core_curvature_ball_transfer (C : PersistentHyperbolicCores F K)
    (buffered : ∃ B : Ch12.BufferedPersistentCores F K, B.toCores = C) :
    ∃ c : ℝ, 0 < c ∧ ∃ T : ℝ, ∀ t (ht : C.start ≤ t), T ≤ t → ∀ i : Fin C.count,
      ∀ y ∈ riemannianBallOf (C.model i).metric (C.model i).basepoint (C.accuracy t)⁻¹,
        let b := rescaledStageMetric F.observation t (C.start_pos.trans_le ht)
        let p := C.map i t ht y
        ∃ r : ℝ, 0 < r ∧ curvatureRadius b p = ENNReal.ofReal r ∧ c ≤ r ∧ r^2 ≤ 8 ∧
          ballVolume b p r ≤ ENNReal.ofReal 2 * ballVolume (C.model i).metric y 4 := by
  obtain ⟨B,rfl⟩ := buffered
  obtain ⟨c,hc,T,hT⟩ := Ch12.hTrans_S40 B
  refine ⟨c,hc,T,?_⟩
  intro t ht hlate i y hy
  obtain ⟨hl,hu,hv⟩ := hT t ht hlate i y hy
  obtain ⟨r,hr,he,hlo,hup⟩ := Ch12.exists_curvatureRadius_real_S114 _ _ hc hl hu
  exact ⟨r,hr,he,hlo,hup,hv r hr hup⟩

private theorem at_level_rim_matches_fixed_cusp {Y : FiniteVolumeHyperbolicModel.{u}}
    (base T : HyperbolicTruncation Y) {S : ℝ} (hS : 2 ≤ S)
    (he : T = Ch12.truncationAtLevel_C1 base hS) (q : Fin T.count) :
    ∃ p : Fin base.count, ∀ x : Torus, modelCuspRim T q x = base.cuspMap p (x, halfSpaceOneLift S) := by
  subst T
  exact ⟨q, fun x => Ch12.truncationAtLevel_cusp_zero_C1 base hS q x⟩

/-- A radius-four ball about a moving rim has model volume at most a fixed
constant times exp(−S). Every path of length four stays in the eight-unit
height window, whose volume is controlled by its lower horotorus area. -/
theorem moving_model_rim_ball_volume (L : LateCutFamily F K slices) (levels : CuspCutLevels L) :
    ∃ A : ℝ, 0 < A ∧ ∀ j, 4 < levels.depth j → ∀ (i : Fin L.cores.count)
      (q : Fin (L.truncation j i).count) (x : Torus),
      ballVolume (L.cores.model i).metric (modelCuspRim (L.truncation j i) q x) 4 ≤
        ENNReal.ofReal (A * Real.exp (-(levels.depth j))) := by
  classical
  let Port := Σ i : Fin L.cores.count, Fin (levels.base i).count
  choose a ha hav using fun p : Port => Ch12.cusp_window_volume_le_S26 (levels.base p.1) p.2
  let A := 1 + ∑ p : Port, a p
  have hA : 0 < A := by have := Finset.sum_nonneg (s:=Finset.univ) (fun p _ => ha p); dsimp [A]; linarith
  have hle (p : Port) : a p ≤ A := by
    have hh := Finset.single_le_sum (f:=a) (fun p _ => ha p) (Finset.mem_univ p)
    dsimp [A]; linarith
  refine ⟨8*A*Real.exp 4, by positivity, ?_⟩
  intro j hS i q x
  let S := levels.depth j
  obtain ⟨p,hp⟩ := at_level_rim_matches_fixed_cusp (levels.base i) (L.truncation j i)
    (levels.two_le j) (levels.atLevel j i) q
  let y : CuspHalfSpace := (x, halfSpaceOneLift S)
  have hheight : y.2.val 0 = S := by
    change max S 0 = S
    exact max_eq_left (by linarith [levels.two_le j])
  have hs := Ch12.ball_subset_window_S26 (levels.base i) p y (r:=4) (by norm_num)
    (by simpa only [hheight] using hS)
  let gap : Set CuspHalfSpace := {z | S-4 < z.2.val 0 ∧ z.2.val 0 < S+4}
  have hin : riemannianBallOf (L.cores.model i).metric ((levels.base i).cuspMap p y) 4 ⊆
      (levels.base i).cuspMap p '' gap := by
    apply hs.trans (image_mono ?_)
    intro z hz
    obtain ⟨hl,hu⟩ := abs_lt.mp (show |z.2.val 0 - y.2.val 0| < 4 from hz)
    dsimp [gap]; rw [hheight] at hl hu
    constructor <;> linarith
  have hh := hav (⟨i,p⟩ : Port) (S-4) (S+4) (by linarith) (by linarith)
  rw [hp x]
  apply (measure_mono hin).trans (hh.trans (ENNReal.ofReal_le_ofReal ?_))
  have hexp : Real.exp (-(S-4)) = Real.exp 4 * Real.exp (-S) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]
  have hm := mul_le_mul_of_nonneg_right (hle (⟨i,p⟩ : Port))
    (show 0 ≤ Real.exp 4 * Real.exp (-S) * 8 by positivity)
  dsimp only [S] at hm ⊢
  nlinarith only [hm]

/-- A cofinal sequence of observed times gives cuts of unbounded depth. -/
theorem cusp_cut_depth_tendsto_atTop (L : LateCutFamily F K slices) (levels : CuspCutLevels L)
    (late : Tendsto (fun j => (slices j).time) atTop atTop) : Tendsto levels.depth atTop atTop := by
  have hclk : Tendsto (cutTime slices) atTop atTop := tendsto_Ioi_atTop.mpr late
  have hr := (advertised_radius_tendsto_atTop L.cores).comp hclk
  apply tendsto_atTop.mpr
  intro B
  filter_upwards [tendsto_atTop.mp hr (2*B)] with j hj
  apply le_trans _ (levels.radius_le j)
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  change 2*B ≤ (L.cores.accuracy (slices j).time)⁻¹ at hj
  linarith only [hj]


/-- One positive radius works at every point of every moving torus. At its
actual lower curvature radius ρ the relative three-ball volume is bounded by
C exp(−S), with a single C for this family of cuts. -/
theorem moving_rim_curvature_scale_volume (L : LateCutFamily F K slices) (levels : CuspCutLevels L)
    (buffered : HasBufferedCutCharts L) (late : Tendsto (fun j => (slices j).time) atTop atTop) :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ᶠ j in atTop, ∃ hj : L.first ≤ j,
      ∀ (i : Fin L.cores.count) (q : Fin (L.truncation j i).count) (x : Torus),
        let b := rescaledStageMetric F.observation (slices j).time (slices j).positive
        let p := transportedCuspRim L hj i q x
        ∃ r : ℝ, 0 < r ∧ curvatureRadius b p = ENNReal.ofReal r ∧ c ≤ r ∧ r^2 ≤ 8 ∧
          ballVolume b p r ≤ ENNReal.ofReal (A * Real.exp (-(levels.depth j)) * r^3) := by
  obtain ⟨a,ha,hA⟩ := moving_model_rim_ball_volume L levels
  obtain ⟨c,hc,T,hT⟩ := buffered_core_curvature_ball_transfer L.cores buffered
  let A := 2*a/c^3
  have hApos : 0 < A := div_pos (mul_pos (by norm_num) ha) (pow_pos hc _)
  refine ⟨c,A,hc,hApos,?_⟩
  have hS := cusp_cut_depth_tendsto_atTop L levels late
  filter_upwards [eventually_ge_atTop L.first, tendsto_atTop.mp late T,
    tendsto_atTop.mp hS 5] with j hj htime hdep
  refine ⟨hj,?_⟩
  intro i q x
  let t := (slices j).time
  let y := modelCuspRim (L.truncation j i) q x
  have hin : y ∈ riemannianBallOf (L.cores.model i).metric (L.cores.model i).basepoint (L.cores.accuracy t)⁻¹ :=
    L.core_in_ball j hj i ⟨(L.truncation j i).boundary.torusMap q x, ((L.truncation j i).cusp_zero q x).symm⟩
  obtain ⟨r,hr,he,hl,hu,hvol⟩ := hT t (L.time_late j hj) htime i y hin
  refine ⟨r,hr,he,hl,hu,hvol.trans ?_⟩
  have hm := hA j (by linarith) i q x
  apply (show ENNReal.ofReal 2 * ballVolume (L.cores.model i).metric y 4 ≤
      ENNReal.ofReal 2 * ENNReal.ofReal (a * Real.exp (-(levels.depth j))) from
    mul_le_mul_of_nonneg_left hm bot_le).trans
  rw [← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  have hr3 : c^3 ≤ r^3 := pow_le_pow_left₀ hc.le hl 3
  have hh : 2*a ≤ A*r^3 := by
    have hz : A*c^3 = 2*a := div_mul_cancel₀ (2*a) (pow_ne_zero _ hc.ne')
    rw [← hz]
    exact mul_le_mul_of_nonneg_left hr3 hApos.le
  have hv := mul_le_mul_of_nonneg_right hh (Real.exp_pos (-(levels.depth j))).le
  linarith only [hv]

/-- Both notions of thinness around the moving rim use the same ambient
curvature radius: intrinsic torus distances are o(ρ) and Vol B(p,ρ) is o(ρ³).
All observers, tori and pairs of torus points share the same time threshold. -/
theorem moving_rim_is_small_at_curvature_scale (L : LateCutFamily F K slices) (levels : CuspCutLevels L)
    (buffered : HasBufferedCutCharts L) (late : Tendsto (fun j => (slices j).time) atTop atTop) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∃ (hj : L.first ≤ j) (ha : L.cores.accuracy (slices j).time < 1),
      ∀ (i : Fin L.cores.count) (q : Fin (L.truncation j i).count) (x : Torus),
        let b := rescaledStageMetric F.observation (slices j).time (slices j).positive
        let p := transportedCuspRim L hj i q x
        ∃ r : ℝ, 0 < r ∧ curvatureRadius b p = ENNReal.ofReal r ∧
          ballVolume b p r ≤ ENNReal.ofReal (ε*r^3) ∧
          ∀ y z : Torus, riemannianEDistOf (transportedCuspRimMetric L hj ha i q) y z ≤ ENNReal.ofReal (ε*r) := by
  intro ε hε
  obtain ⟨c,A,hc,_,hb⟩ := moving_rim_curvature_scale_volume L levels buffered late
  have hS := cusp_cut_depth_tendsto_atTop L levels late
  have hdec : Tendsto (fun j => Real.exp (-(levels.depth j))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hS)
  have hratio : Tendsto (fun j => A*Real.exp (-(levels.depth j))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hdec.const_mul A
  have hd := transported_cusp_diameters_tend_to_zero L levels late (ε*c) (mul_pos hε hc)
  filter_upwards [hb, hd, (tendsto_order.mp hratio).2 ε hε] with j hj hdj hεj
  obtain ⟨hj,hjvol⟩ := hj
  obtain ⟨_,ha,hdiam⟩ := hdj
  refine ⟨hj,ha,?_⟩
  intro i q x
  obtain ⟨r,hr,he,hl,_,hvol⟩ := hjvol i q x
  exact ⟨r,hr,he,hvol.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hεj.le (pow_pos hr 3).le)),
    fun y z => (hdiam i q y z).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hl hε.le))⟩


/-- Uniformly throughout the advertised hyperbolic core image, even for a
center moving with time, the ambient lower curvature radius approaches 2 in
the rescaled metric. The complete-model radius-four ball fits inside the
buffer, and the native raw C² tolerance is uniform in the center. -/
theorem buffered_core_curvature_radius_close_to_two (C : PersistentHyperbolicCores F K)
    (buffered : ∃ B : Ch12.BufferedPersistentCores F K, B.toCores = C) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, ∀ t (ht : C.start ≤ t), T ≤ t → ∀ i : Fin C.count,
      ∀ y ∈ riemannianBallOf (C.model i).metric (C.model i).basepoint (C.accuracy t)⁻¹,
        let b := rescaledStageMetric F.observation t (C.start_pos.trans_le ht)
        let p := C.map i t ht y
        curvatureRadius b p ≠ ⊤ ∧ |(curvatureRadius b p).toReal - 2| < ε := by
  obtain ⟨B,rfl⟩ := buffered
  obtain ⟨δ,hδ,hρ⟩ := exists_pos_curvatureRadius_close_of_raw_pullback_derivatives.{0,0,u,0,0,u}
    (κ:=(1/4:ℝ)) (by norm_num) hε
  obtain ⟨T₀,h₀⟩ := B.accuracy_decay δ hδ
  obtain ⟨T₁,_,h₁⟩ := Ch12.accuracy_inv_large_S29 B 4
  refine ⟨max T₀ T₁, ?_⟩
  intro t ht hT i y hy
  change Fin B.count at i
  change (B.model i).Carrier at y
  change B.start ≤ t at ht
  have hn := h₁ t ((le_max_right _ _).trans hT)
  have ha := h₀ t ((le_max_left _ _).trans hT)
  have hk : 2 ≤ max K ⌈(B.accuracy t)⁻¹⌉₊ := by
    apply le_trans _ (le_max_right _ _)
    have hh : (2:ℝ) ≤ ⌈(B.accuracy t)⁻¹⌉₊ := (by linarith : (2:ℝ) ≤ (B.accuracy t)⁻¹).trans (Nat.le_ceil _)
    exact_mod_cast hh
  have hball := Ch12.closedBall_subset_buffer_S40 B i t ht y hy hn
  have hdom : riemannianClosedBallOf (B.model i).metric y 4 ⊆ B.domain i t := hball.trans (B.buffer_domain i t ht)
  have hyself : y ∈ riemannianClosedBallOf (B.model i).metric y 4 := by
    change riemannianEDistOf _ y y ≤ _; rw [riemannianEDistOf_self]; exact bot_le
  obtain ⟨Φ,hsource,hΦ⟩ := Ch12.bufferedMap_partialDiffeo_S41 B i t ht y (hdom hyself)
  let g₀ := (B.model i).metric
  let gₜ := postMetric F.observation t
  let U : Set (B.model i).Carrier := B.domain i t
  let error (f : (B.model i).Carrier → (postStage F.observation t).Carrier) (z : (B.model i).Carrier) :
      Tensor0SSpace 2 ThreeModel z :=
    ((continuousMultilinearCurryFin1 ℝ (TangentSpace ThreeModel z) ℝ).symm.toContinuousLinearMap.comp
      ((t⁻¹ : ℝ) • localPullInner (I:=ThreeModel) (J:=ThreeModel) gₜ f z - g₀.inner z)).uncurryLeft
  have he (z : (B.model i).Carrier) (hz : z ∈ U) : error Φ z = error (B.map i t ht) z := by
    have hev : (Φ : (B.model i).Carrier → _) =ᶠ[𝓝 z] B.map i t ht := by
      filter_upwards [(B.domain i t).isOpen.mem_nhds hz] with p hp using hΦ p hp
    have hv : localPullInner (I:=ThreeModel) (J:=ThreeModel) gₜ (Φ : (B.model i).Carrier → _) z =
        localPullInner (I:=ThreeModel) (J:=ThreeModel) gₜ (B.map i t ht) z := by
      ext v w
      rw [localPullInner_apply, localPullInner_apply, hev.mfderiv_eq, hΦ z hz]
      rfl
    dsimp only [error]; rw [hv]
  have hraw (z : (B.model i).Carrier) (hz : z ∈ riemannianClosedBallOf g₀ y 4) (k : ℕ) (h2 : k ≤ 2) :
      DifferentialGeometry.Tensor0SBundle.tensor0SFiberNorm g₀ z (2+k)
        (DifferentialGeometry.Geometry.Connection.iteratedMetricCovariantDerivative g₀ 2 (error Φ) k z) ≤ δ := by
    rw [Ch12.iteratedMetricCovariantDerivative_congr_open_O19 g₀ _ _ (B.domain i t).isOpen he k z (hdom hz)]
    exact (B.buffer_error i t ht k (h2.trans hk) z (hball hz)).le.trans ha.le
  have hfour : (2:ℝ)/Real.sqrt (1/4:ℝ) = 4 := by norm_num [Real.sqrt_div]
  have htwo : (1:ℝ)/Real.sqrt (1/4:ℝ) = 2 := by norm_num [Real.sqrt_div]
  have hpre : riemannianClosedBallOf g₀ y 4 ⊆ Φ.source := by rw [hsource]; exact hdom
  let _ : IsManifold ThreeModel 1 (B.model i).Carrier := IsManifold.of_le (I:=ThreeModel) (n:=∞) (by decide)
  have hc : IsCompact (riemannianClosedBallOf g₀ y 4) := (B.model i).complete.closedEBall_isCompact y 4
  have hr := hρ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) ThreeModel (B.model i).Carrier
    (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) ThreeModel (postStage F.observation t).Carrier
    Φ g₀ gₜ t⁻¹ (inv_pos.mpr (B.start_pos.trans_le ht)) y (by simp)
    (by simpa only [hfour] using hc) (by simpa only [hfour] using hpre)
    (by simpa only [hfour] using hraw)
    (fun x _ v w hv => (B.model i).curvature x v w hv)
  rw [hΦ y (hdom hyself), htwo] at hr
  exact hr


/-- The whole moving cusp torus is small and its ambient ball collapses
when measured against the actual curvature radius, which tends to 2.
The convergence is uniform over all models, all their ports and all
points on a port. -/
theorem moving_rim_curvature_radius_two_and_collapse (L : LateCutFamily F K slices) (levels : CuspCutLevels L)
    (buffered : HasBufferedCutCharts L) (late : Tendsto (fun j => (slices j).time) atTop atTop) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∃ (hj : L.first ≤ j) (ha : L.cores.accuracy (slices j).time < 1),
      ∀ (i : Fin L.cores.count) (q : Fin (L.truncation j i).count) (x : Torus),
        let b := rescaledStageMetric F.observation (slices j).time (slices j).positive
        let p := transportedCuspRim L hj i q x
        ∃ r : ℝ, 0 < r ∧ curvatureRadius b p = ENNReal.ofReal r ∧ |r-2| < ε ∧
          ballVolume b p r ≤ ENNReal.ofReal (ε*r^3) ∧
          ∀ y z : Torus, riemannianEDistOf (transportedCuspRimMetric L hj ha i q) y z ≤ ENNReal.ofReal (ε*r) := by
  intro ε hε
  obtain ⟨T,hT⟩ := buffered_core_curvature_radius_close_to_two L.cores buffered hε
  filter_upwards [moving_rim_is_small_at_curvature_scale L levels buffered late ε hε,
    tendsto_atTop.mp late T] with j hsmall htime
  obtain ⟨hj,ha,hjall⟩ := hsmall
  refine ⟨hj,ha,?_⟩
  intro i q x
  let y := modelCuspRim (L.truncation j i) q x
  have hin : y ∈ riemannianBallOf (L.cores.model i).metric (L.cores.model i).basepoint
      (L.cores.accuracy (slices j).time)⁻¹ := L.core_in_ball j hj i
    ⟨(L.truncation j i).boundary.torusMap q x, ((L.truncation j i).cusp_zero q x).symm⟩
  obtain ⟨r,hr,he,hvol,hdiam⟩ := hjall i q x
  have hclose := (hT _ (L.time_late j hj) htime i y hin).2
  change |(curvatureRadius (rescaledStageMetric F.observation (slices j).time (slices j).positive)
    (transportedCuspRim L hj i q x)).toReal - 2| < ε at hclose
  rw [he, ENNReal.toReal_ofReal hr.le] at hclose
  exact ⟨r,hr,he,hclose,hvol,hdiam⟩

/-- One flow from the initial metric carries the limiting volume, actual
measured cusp tori, and incompressible seams. The single ε threshold controls
radius, relative ball volume, and relative intrinsic torus diameter. -/
theorem exists_surgery_with_cusp_tori_thin_at_their_curvature_radius
    (P : OrientedThreeStage.{u}) (g : P.Metric) :
    ∃ (δ : ℝ → ℝ) (F : GC.Interface.RawSurgery P g) (E : Ch11.EnhancedSurgeryProfileFull_C11F F δ),
      AntitoneOn δ (Ici 0) ∧ (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧
      (∀ b (hb : 0 ≤ b), compactCapVolume (F.observation.observe b hb)) ∧
      (let c := E.toAnalyticSurgeryProfile.scalarShift
       Antitone (F.observation.normalizedVolumeCurve c) ∧ Tendsto F.observation.rescaledSliceVolume atTop
         (𝓝 (⨅ t : ℝ, F.observation.normalizedVolumeCurve c t))) ∧
      ∀ (K : ℕ), lateDerivativeOrder ≤ K → ∀ slices : ℕ → RegularSlice F.observation,
        (∀ j : ℕ, (j : ℝ) < (slices j).time) → (∀ j : ℕ, Nonempty (slices j).stage.Carrier) →
        ∃ L : LateCutFamily F K slices, HasBufferedCutCharts L ∧ Nonempty (CuspCutLevels L) ∧ RetainsInnerHalfBalls L ∧
          Tendsto (transportedCutAreaSum L) atTop (𝓝 0) ∧
          (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∃ (hj : L.first ≤ j) (ha : L.cores.accuracy (slices j).time < 1),
            ∀ (i : Fin L.cores.count) (q : Fin (L.truncation j i).count) (x : Torus),
              let b := rescaledStageMetric F.observation (slices j).time (slices j).positive
              let p := transportedCuspRim L hj i q x
              ∃ r : ℝ, 0 < r ∧ curvatureRadius b p = ENNReal.ofReal r ∧ |r-2| < ε ∧
                ballVolume b p r ≤ ENNReal.ofReal (ε*r^3) ∧
                ∀ y z : Torus, riemannianEDistOf (transportedCuspRimMetric L hj ha i q) y z ≤ ENNReal.ofReal (ε*r)) ∧
          Tendsto (outsideCutCores L) atTop
            (𝓝 ((⨅ t : ℝ, F.observation.normalizedVolumeCurve E.toAnalyticSurgeryProfile.scalarShift t) -
              persistentModelVolumeSum L.cores)) ∧
          ∀ j : ℕ, L.first ≤ j → ∀ C : ConnectedComponents (slices j).stage.Carrier,
            (L.decomposition j C).reconstructionAtlas.Incompressible (L.decomposition j C).reconstruction := by
  obtain ⟨δ,F,E,ha,hd,hcap,hvol⟩ := exists_enhanced_surgery_with_cap_volume P g
  refine ⟨δ,F,E,ha,hd,hcap,hvol,?_⟩
  intro K hK slices ht hne
  obtain ⟨L,hinside,⟨levels⟩,buffered⟩ := Ch11.exists_late_cut_family_of_enhanced_C11M_with_buffered_cusp_levels
    F K hK δ ⟨E⟩ hd slices ht hne
  have late : Tendsto (fun j => (slices j).time) atTop atTop :=
    tendsto_atTop_mono (fun j => (ht j).le) tendsto_natCast_atTop_atTop
  have hmodel := cut_rim_areas_tendsto_zero_of_half_balls L late hinside
  exact ⟨L,buffered,⟨levels⟩,hinside,transported_area_tendsto_zero_of_half_balls L late hinside,
    moving_rim_curvature_radius_two_and_collapse L levels buffered late,
    outside_cut_tendsto_of_rim_area_zero L hvol.2 late hmodel,
    fun j hj C s x => cusp_incompressible_via_fixed_meridian hK E.toAnalyticSurgeryProfile hd L j hj C s x⟩


/-- In the original flowing metric the radius is measured in units of √t.
The normalized ball volume at that same physical radius is still small. -/
theorem moving_rim_radius_in_original_units (L : LateCutFamily F K slices) (levels : CuspCutLevels L)
    (buffered : HasBufferedCutCharts L) (late : Tendsto (fun j => (slices j).time) atTop atTop) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∃ hj : L.first ≤ j,
      ∀ (i : Fin L.cores.count) (q : Fin (L.truncation j i).count) (x : Torus),
        let t := (slices j).time
        let p := transportedCuspRim L hj i q x
        ∃ R : ℝ, 0 < R ∧ curvatureRadius (postMetric F.observation t) p = ENNReal.ofReal R ∧
          |R/Real.sqrt t - 2| < ε ∧
          ballVolume (postMetric F.observation t) p R ≤ ENNReal.ofReal (ε*R^3) := by
  intro ε hε
  filter_upwards [moving_rim_curvature_radius_two_and_collapse L levels buffered late ε hε] with j hjall
  obtain ⟨hj,_,hjall⟩ := hjall
  refine ⟨hj,?_⟩
  intro i q x
  let t := (slices j).time
  let Rscale := Real.sqrt t
  have hpos : 0 < Rscale := Real.sqrt_pos.mpr (slices j).positive
  have hc : 0 < t⁻¹ := inv_pos.mpr (slices j).positive
  obtain ⟨r,hr,he,hclose,hvol,_⟩ := hjall i q x
  let R := Rscale*r
  have hs : Real.sqrt t⁻¹ * R = r := by
    dsimp [R,Rscale]; rw [Real.sqrt_inv, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  have hs' : R/Real.sqrt t = r := by apply (div_eq_iff hpos.ne').2; exact mul_comm _ _
  refine ⟨R,mul_pos hpos hr,?_,?_,?_⟩
  · apply (curvatureRadius_scaleMetric_eq_ofReal_mul_iff t⁻¹ hc).1
    rwa [hs]
  · change |R/Real.sqrt t - 2| < ε
    rw [hs']
    exact hclose
  · apply (ballVolume_scaleMetric_le_iff (I:=ThreeModel) (by simp) t⁻¹ hc).1
    rwa [hs]

end RicciFlowStacksProject
end

set_option autoImplicit false
noncomputable section

open Bundle Set Filter Manifold Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open GC.LongTime GC.Endpoint
open scoped ContDiff Topology ENNReal Manifold

namespace RicciFlow.Geometry

section NormalBall

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- Below the intrinsic injectivity radius, the complete metric's closed ball
is homeomorphic by the exponential map to a closed Euclidean ball. -/
theorem closed_ball_contractible_below_injectivity (g : SmoothRiemannianMetric I M)
    (hc : RiemannianMetricComplete g) (p : M) {r : ℝ} (hr : 0 ≤ r)
    (hi : ENNReal.ofReal r < intrinsicInjectivityRadiusOf g hc p) :
    ContractibleSpace (riemannianClosedBallOf g p r) := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let metricSpace : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M := metricSpace.toPseudoEMetricSpace
  let : @CompleteSpace M metricSpace.toUniformSpace := hc.complete
  let hnorm : ∀ (x : M) (v : TangentSpace I x), ‖v‖ₑ =
      ENNReal.ofReal (Real.sqrt (g.inner x v v)) :=
    fun x v ↦ tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
  change ENNReal.ofReal r < intrinsicInjRadius g hnorm p at hi
  obtain ⟨b, hrb, hbi⟩ := exists_between hi
  let exp := intrinsicFramedExp g hnorm p
  let A := Metric.closedBall (0 : E) r
  let B := riemannianClosedBallOf g p r
  have hsub : A ⊆ Metric.eball (0 : E) b := by
    intro v hv
    change edist v 0 < b
    rw [edist_dist]
    exact (ENNReal.ofReal_le_ofReal hv).trans_lt hrb
  have hinj : InjOn exp A := (intrinsicInjOn_eball g hnorm p hbi).mono hsub
  have himg : exp '' A = B := intrinsicFramedExp_image_closedBall g hnorm p hr
  let f (v : A) : B := ⟨exp v, himg ▸ mem_image_of_mem exp v.2⟩
  have h1 : Injective f := fun v w h ↦ Subtype.ext (hinj v.2 w.2 (congrArg Subtype.val h))
  have h2 : Surjective f := by
    intro q
    have hq : q.val ∈ exp '' A := himg.symm ▸ q.2
    obtain ⟨z, hz, he⟩ := hq
    exact ⟨⟨z, hz⟩, Subtype.ext he⟩
  have hcont : Continuous f :=
    ((intrinsicFrame_smooth g hnorm p).continuous.comp continuous_subtype_val).subtype_mk _
  let e : A ≃ₜ B := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨h1, h2⟩) hcont
  let _ : ContractibleSpace A := (convex_closedBall (0 : E) r).contractibleSpace
    ⟨0, Metric.mem_closedBall_self hr⟩
  exact e.symm.contractibleSpace

/-- A set carrying an essential loop cannot fit inside a closed ball below
the point's injectivity radius. The center need not lie in the loop image. -/
theorem injectivity_le_radius_of_essential_map (g : SmoothRiemannianMetric I M)
    (hc : RiemannianMetricComplete g) (p : M) {r : ℝ} (hr : 0 ≤ r)
    {X : Type*} [TopologicalSpace X] (f : C(X, M)) (x : X)
    (a : FundamentalGroup X x) (hne : FundamentalGroup.map f x a ≠ 1)
    (hball : range f ⊆ riemannianClosedBallOf g p r) :
    intrinsicInjectivityRadiusOf g hc p ≤ ENNReal.ofReal r := by
  by_contra! h
  let B := riemannianClosedBallOf g p r
  let _ : ContractibleSpace B := closed_ball_contractible_below_injectivity g hc p hr h
  let k : C(X, B) := ⟨fun z => ⟨f z, hball ⟨z, rfl⟩⟩, f.continuous.subtype_mk _⟩
  let incl : C(B, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have ha : FundamentalGroup.map k x a = 1 := Subsingleton.elim _ _
  apply hne
  change FundamentalGroup.map (incl.comp k) x a = _
  calc
    FundamentalGroup.map (incl.comp k) x a =
        FundamentalGroup.map incl (k x) (FundamentalGroup.map k x a) :=
      Path.Homotopic.Quotient.map_comp
    _ = 1 := by rw [ha, map_one]

end NormalBall

end RicciFlow.Geometry

open RicciFlow.Geometry

namespace RicciFlowStacksProject

/-- A nonempty clopen subset is a retract. In particular including a
connected component of a closed manifold preserves essential loops. -/
private theorem clopen_pi_one_injective {X : Type*} [TopologicalSpace X]
    (U : Set X) (hU : IsClopen U) (p : U) :
    Injective (FundamentalGroup.map (⟨Subtype.val,continuous_subtype_val⟩ : C(U,X)) p) := by
  classical
  let retract (x : X) : U := if h : x ∈ U then ⟨x,h⟩ else p
  have hc : Continuous retract := by
    rw [continuous_induced_rng,continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ U
    · apply (continuousAt_id : ContinuousAt id x).congr_of_eventuallyEq
      filter_upwards [hU.isOpen.mem_nhds hx] with y hy
      simp [retract,hy]
    · apply (continuousAt_const : ContinuousAt (fun _ : X => p.val) x).congr_of_eventuallyEq
      filter_upwards [hU.isClosed.isOpen_compl.mem_nhds hx] with y hy
      simp [retract,show y ∉ U from hy]
  apply injective_fundamentalGroup_map_of_leftInverse _ ⟨retract,hc⟩ _ p
  intro x
  simp [retract,x.property]

private def stageHome {A B : OrientedThreeStage} (he : A = B) : A.Carrier ≃ₜ B.Carrier :=
  he ▸ Homeomorph.refl A.Carrier

private theorem seam_point_in_range {A B : OrientedThreeStage} (he : A = B)
    (f : Torus → A.Carrier) (s : Torus → B.Carrier) (ha : HEq (range f) (range s))
    (x : Torus) : (stageHome he).symm (s x) ∈ range f := by
  cases he
  rw [eq_of_heq ha]
  exact ⟨x,rfl⟩

universe u
variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : GC.Interface.RawSurgery P g}
  {K : ℕ} {slices : ℕ → RegularSlice F.observation}

/-- The cut family identifies the geometric seam and the reconstruction seam
as subsets. Any metric ball containing that subset contains an essential
loop from the reconstructed slice component. -/
theorem cusp_injectivity_le_enclosing_radius (L : LateCutFamily F K slices)
    {j : ℕ} (hj : L.first ≤ j)
    (hincomp : ∀ C : ConnectedComponents (slices j).stage.Carrier,
      (L.decomposition j C).reconstructionAtlas.Incompressible (L.decomposition j C).reconstruction)
    (i : Fin L.cores.count) (q : Fin (L.truncation j i).count)
    (b : (postStage F.observation (slices j).time).Metric) (p : (postStage F.observation (slices j).time).Carrier)
    {d : ℝ} (hd : 0 ≤ d) (ball : ∀ y : Torus, transportedCuspRim L hj i q y ∈ riemannianClosedBallOf b p d) :
    intrinsicInjectivityRadiusOf b (RiemannianMetricComplete.of_compact b) p ≤ ENNReal.ofReal d := by
  let s := slices j
  let f := transportedCuspRim L hj i q
  let post := postStage F.observation s.time
  have hh := postStage_regularSlice F.observation s
  let e := stageHome hh
  obtain ⟨⟨C,k⟩,hk⟩ := (L.port j hj).surjective (⟨i,q⟩)
  let D := L.decomposition j C
  let kmap := D.reconstructionAtlas.torusInPrime D.reconstruction k
  let U := s.stage.toClosedOrientedManifold.componentOpen C
  let inc : C(U,s.stage.Carrier) := ⟨Subtype.val,continuous_subtype_val⟩
  let fwd : C(post.Carrier,s.stage.Carrier) := ⟨e,e.continuous⟩
  let rev : C(s.stage.Carrier,post.Carrier) := ⟨e.symm,e.symm.continuous⟩
  let ontoPost := rev.comp (inc.comp kmap)
  have inside (y : Torus) : ontoPost y ∈ range f := by
    apply seam_point_in_range hh f (inc.comp kmap) _ y
    have hs := L.seam_image j hj C k
    rw [hk] at hs
    exact hs
  let z : Torus := (1,1)
  obtain ⟨a,ha'⟩ := GC.Topology.torus_has_nontrivial_loop
  have hinc := clopen_pi_one_injective U.carrier
    ⟨s.stage.toClosedOrientedManifold.isClosed_componentSet C,U.isOpen⟩ (kmap z)
  have hhome := injective_fundamentalGroup_map_of_leftInverse rev fwd
    e.apply_symm_apply (inc (kmap z))
  have hinj : Injective (FundamentalGroup.map ontoPost z) := by
    intro a₁ a₂ he
    have hout (a' : FundamentalGroup Torus z) : FundamentalGroup.map ontoPost z a' =
        FundamentalGroup.map rev (inc (kmap z)) (FundamentalGroup.map (inc.comp kmap) z a') :=
      Path.Homotopic.Quotient.map_comp
    have hinner (a' : FundamentalGroup Torus z) : FundamentalGroup.map (inc.comp kmap) z a' =
        FundamentalGroup.map inc (kmap z) (FundamentalGroup.map kmap z a') :=
      Path.Homotopic.Quotient.map_comp
    rw [hout a₁,hout a₂] at he
    have h' := hhome he
    rw [hinner a₁,hinner a₂] at h'
    exact hincomp C k z (hinc h')
  apply injectivity_le_radius_of_essential_map b (RiemannianMetricComplete.of_compact b)
    p hd ontoPost z a
  · exact fun he => ha' (hinj (he.trans (map_one _).symm))
  · rintro y ⟨x',rfl⟩
    obtain ⟨y',he⟩ := inside x'
    exact he ▸ ball y'


/-- For an incompressible late seam, every radius that bounds its intrinsic
distances from a marked torus point bounds the ambient injectivity radius
at that point. The two registered torus parametrizations can be different. -/
theorem cusp_injectivity_le_intrinsic_radius (L : LateCutFamily F K slices)
    {j : ℕ} (hj : L.first ≤ j) (ha : L.cores.accuracy (slices j).time < 1)
    (hincomp : ∀ C : ConnectedComponents (slices j).stage.Carrier,
      (L.decomposition j C).reconstructionAtlas.Incompressible (L.decomposition j C).reconstruction)
    (i : Fin L.cores.count) (q : Fin (L.truncation j i).count) (x : Torus) {d : ℝ}
    (hd : 0 ≤ d) (hdist : ∀ y : Torus,
      riemannianEDistOf (transportedCuspRimMetric L hj ha i q) x y ≤ ENNReal.ofReal d) :
    let b := rescaledStageMetric F.observation (slices j).time (slices j).positive
    intrinsicInjectivityRadiusOf b (RiemannianMetricComplete.of_compact b)
      (transportedCuspRim L hj i q x) ≤ ENNReal.ofReal d := by
  let b := rescaledStageMetric F.observation (slices j).time (slices j).positive
  let f := transportedCuspRim L hj i q
  apply cusp_injectivity_le_enclosing_radius L hj hincomp i q b (f x) hd
  intro y
  change riemannianEDistOf b (f x) (f y) ≤ ENNReal.ofReal d
  apply le_trans _ (hdist y)
  unfold transportedCuspRimMetric
  generalize_proofs
  apply riemannianEDistOf_le_pullback <;> assumption

/-- The shrinking cusp has a quantitative upper bound for the ambient
injectivity radius, uniformly over every torus and all its basepoints. -/
theorem cusp_injectivity_decay_bound (L : LateCutFamily F K slices) (levels : CuspCutLevels L) :
    ∃ D : ℝ, 0 < D ∧ ∀ j (hj : L.first ≤ j) (_ha : L.cores.accuracy (slices j).time < 1),
      (∀ C : ConnectedComponents (slices j).stage.Carrier,
        (L.decomposition j C).reconstructionAtlas.Incompressible (L.decomposition j C).reconstruction) →
      ∀ (i : Fin L.cores.count) (q : Fin (L.truncation j i).count) (x : Torus),
        let b := rescaledStageMetric F.observation (slices j).time (slices j).positive
        intrinsicInjectivityRadiusOf b (RiemannianMetricComplete.of_compact b) (transportedCuspRim L hj i q x) ≤
          ENNReal.ofReal (Real.sqrt ((1 + L.cores.accuracy (slices j).time)*Real.exp (-(levels.depth j))) * D) := by
  obtain ⟨D,hD,hbound⟩ := transported_cusp_diameter_bound L levels
  exact ⟨D,hD,fun j hj ha hinc i q x => cusp_injectivity_le_intrinsic_radius L hj ha hinc i q x
    (mul_nonneg (Real.sqrt_nonneg _) hD.le) (hbound j hj ha i q x)⟩

/-- The same contraction argument applies in the original metric. Multiplying
a radius by √t converts from the rescaled slice to the original slice. -/
theorem cusp_injectivity_original_units (L : LateCutFamily F K slices)
    {j : ℕ} (hj : L.first ≤ j) (ha : L.cores.accuracy (slices j).time < 1)
    (hincomp : ∀ C : ConnectedComponents (slices j).stage.Carrier,
      (L.decomposition j C).reconstructionAtlas.Incompressible (L.decomposition j C).reconstruction)
    (i : Fin L.cores.count) (q : Fin (L.truncation j i).count) (x : Torus) {d : ℝ}
    (hd : 0 ≤ d) (hdist : ∀ y : Torus,
      riemannianEDistOf (transportedCuspRimMetric L hj ha i q) x y ≤ ENNReal.ofReal d) :
    let t := (slices j).time
    let b := postMetric F.observation t
    intrinsicInjectivityRadiusOf b (RiemannianMetricComplete.of_compact b) (transportedCuspRim L hj i q x) ≤
      ENNReal.ofReal (Real.sqrt t * d) := by
  let t := (slices j).time
  let b := postMetric F.observation t
  let f := transportedCuspRim L hj i q
  have hpos : 0 < Real.sqrt t := Real.sqrt_pos.mpr (slices j).positive
  apply cusp_injectivity_le_enclosing_radius L hj hincomp i q b (f x) (mul_nonneg hpos.le hd)
  intro y
  have hz : f y ∈ riemannianClosedBallOf (rescaledStageMetric F.observation t (slices j).positive) (f x) d := by
    change riemannianEDistOf _ (f x) (f y) ≤ ENNReal.ofReal d
    apply le_trans _ (hdist y)
    unfold transportedCuspRimMetric
    generalize_proofs
    apply riemannianEDistOf_le_pullback <;> assumption
  have he : Real.sqrt t⁻¹ * (Real.sqrt t * d) = d := by
    rw [Real.sqrt_inv,← mul_assoc,inv_mul_cancel₀ hpos.ne',one_mul]
  rw [←riemannianClosedBallOf_scaleMetric t⁻¹ (inv_pos.mpr (slices j).positive) b (f x) (Real.sqrt t*d),he]
  exact hz

/-- A single selected Ricci flow from the initial closed oriented metric has
uniformly vanishing relative injectivity radius on its actual cutting tori.
The same point's actual curvature radius tends to two and its entire ambient
ball collapses. The normal-ball argument needs no curvature estimate. -/
theorem exists_surgery_with_vanishing_cusp_injectivity (P : OrientedThreeStage.{u}) (g : P.Metric) :
    ∃ (δ : ℝ → ℝ) (F : GC.Interface.RawSurgery P g) (E : Ch11.EnhancedSurgeryProfileFull_C11F F δ),
      (∀ b (hb : 0 ≤ b), compactCapVolume (F.observation.observe b hb)) ∧
      (let c := E.toAnalyticSurgeryProfile.scalarShift
       Tendsto F.observation.rescaledSliceVolume atTop (𝓝 (⨅ t : ℝ, F.observation.normalizedVolumeCurve c t))) ∧
      ∀ (K : ℕ), lateDerivativeOrder ≤ K → ∀ slices : ℕ → RegularSlice F.observation,
        (∀ j : ℕ, (j : ℝ) < (slices j).time) → (∀ j : ℕ, Nonempty (slices j).stage.Carrier) →
        ∃ L : LateCutFamily F K slices, HasBufferedCutCharts L ∧ Nonempty (CuspCutLevels L) ∧
          (∀ j : ℕ, L.first ≤ j → ∀ C : ConnectedComponents (slices j).stage.Carrier,
            (L.decomposition j C).reconstructionAtlas.Incompressible (L.decomposition j C).reconstruction) ∧
          ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∃ (hj : L.first ≤ j) (ha : L.cores.accuracy (slices j).time < 1),
            ∀ (i : Fin L.cores.count) (q : Fin (L.truncation j i).count) (x : Torus),
              let t := (slices j).time
              let b := rescaledStageMetric F.observation t (slices j).positive
              let p := transportedCuspRim L hj i q x
              ∃ r : ℝ, 0 < r ∧ curvatureRadius b p = ENNReal.ofReal r ∧ |r-2| < ε ∧
                intrinsicInjectivityRadiusOf b (RiemannianMetricComplete.of_compact b) p ≤ ENNReal.ofReal (ε*r) ∧
                intrinsicInjectivityRadiusOf (postMetric F.observation t) (RiemannianMetricComplete.of_compact _) p ≤
                  ENNReal.ofReal (Real.sqrt t*(ε*r)) ∧
                ballVolume b p r ≤ ENNReal.ofReal (ε*r^3) ∧
                ∀ y z : Torus, riemannianEDistOf (transportedCuspRimMetric L hj ha i q) y z ≤ ENNReal.ofReal (ε*r) := by
  obtain ⟨δ,F,E,_,_,hcap,hvol,htower⟩ := exists_surgery_with_cusp_tori_thin_at_their_curvature_radius P g
  refine ⟨δ,F,E,hcap,hvol.2,?_⟩
  intro K hK slices ht hne
  obtain ⟨L,buf,levels,_,_,hR,_,hinc⟩ := htower K hK slices ht hne
  refine ⟨L,buf,levels,hinc,?_⟩
  intro ε hε
  filter_upwards [hR ε hε] with j he
  obtain ⟨hj,ha,he⟩ := he
  refine ⟨hj,ha,?_⟩
  intro i q x
  obtain ⟨r,hr,hei,hclose,hv,hd⟩ := he i q x
  have hpos := mul_nonneg hε.le hr.le
  exact ⟨r,hr,hei,hclose,cusp_injectivity_le_intrinsic_radius L hj ha (hinc j hj) i q x hpos (hd x),
    cusp_injectivity_original_units L hj ha (hinc j hj) i q x hpos (hd x),hv,hd⟩

end RicciFlowStacksProject
end

noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open GC.LongTime
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlowStacksProject
universe u
variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : GC.Interface.RawSurgery P g} {K : ℕ}

private local instance (P : OrientedThreeStage.{u}) : MeasurableSpace P.Carrier := borel P.Carrier
private local instance (P : OrientedThreeStage.{u}) : BorelSpace P.Carrier := ⟨rfl⟩
private local instance (Y : FiniteVolumeHyperbolicModel.{u}) : MeasurableSpace Y.Carrier := borel Y.Carrier
private local instance (Y : FiniteVolumeHyperbolicModel.{u}) : BorelSpace Y.Carrier := ⟨rfl⟩

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- In a complete finite-volume hyperbolic model every positive-radius ball
has finite positive volume. Its open and closed versions have equal volume,
and changing the radius continuously changes the volume. -/
theorem model_ball_volume_at_radius (Y : FiniteVolumeHyperbolicModel.{u}) (z : Y.Carrier) {r : ℝ} (hr : 0 < r) :
    0 < (ballVolume Y.metric z r).toReal ∧ ContinuousAt (fun a => (ballVolume Y.metric z a).toReal) r ∧
      riemannianVolumeMeasure ThreeModel Y.Carrier Y.metric (riemannianClosedBallOf Y.metric z r) =
        ballVolume Y.metric z r := by
  let : TopologicalSpace.MetrizableSpace Y.Carrier := Manifold.metrizableSpace ThreeModel Y.Carrier
  let : T3Space Y.Carrier := inferInstance
  let : RiemannianBundle (fun x : Y.Carrier => TangentSpace ThreeModel x) := ⟨Y.metric.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) (fun x : Y.Carrier => TangentSpace ThreeModel x) :=
    ⟨Y.metric.inner,Y.metric.contMDiff.continuous,fun _ _ _ => rfl⟩
  let : EMetricSpace Y.Carrier := EMetricSpace.ofRiemannianMetric ThreeModel Y.Carrier
  let : IsRiemannianManifold ThreeModel Y.Carrier := ⟨fun _ _ => rfl⟩
  let : CompleteSpace Y.Carrier := Y.complete.complete
  have hnorm : Geometry.Riemannian.IsMetricNorm (I:=ThreeModel) Y.metric :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I:=ThreeModel) Y.metric x v
  have hcont : ContinuousAt (ballVolume Y.metric z) r :=
    PDE.RicciFlow.Perelman.KappaSolutions.smooth_segBall_vol_cont Y.metric hnorm z hr
  have hfin : ballVolume Y.metric z r ≠ ⊤ := ne_top_of_le_ne_top Y.finite_volume.ne (measure_mono (subset_univ _))
  let _ := riemannianVolumeMeasure_isOpenPosMeasure Y.metric
  have hpos : 0 < ballVolume Y.metric z r := by
    apply (isOpen_riemannianBallOf Y.metric z r).measure_pos (riemannianVolumeMeasure ThreeModel Y.Carrier Y.metric)
    exact ⟨z,by change riemannianEDistOf _ z z < _; simpa only [riemannianEDistOf_self,ENNReal.ofReal_pos] using hr⟩
  refine ⟨ENNReal.toReal_pos hpos.ne' hfin,(ENNReal.continuousAt_toReal hfin).comp hcont,le_antisymm ?_ ?_⟩
  · apply ge_of_tendsto (hcont.continuousWithinAt (s:=Ioi r))
    filter_upwards [self_mem_nhdsWithin] with t ht
    apply measure_mono
    intro y hy
    exact lt_of_le_of_lt hy ((ENNReal.ofReal_lt_ofReal_iff (hr.trans ht)).mpr ht)
  · exact measure_mono (fun y hy => (show riemannianEDistOf Y.metric z y < ENNReal.ofReal r from hy).le)

/-- At a fixed model point every bounded closed ball eventually lies inside
the advertised chart, with the lower curvature radius converging uniformly on
this compact region in the result above. -/
theorem eventually_fixed_ball_in_chart (C : PersistentHyperbolicCores F K) (i : Fin C.count)
    (z : (C.model i).Carrier) {ι : Type*} {l : Filter ι} (t : ι → ℝ)
    (ht : ∀ j, C.start ≤ t j) (late : Tendsto t l atTop) {R : ℝ} (hR : 0 ≤ R) :
    ∀ᶠ j in l, R ≤ (C.accuracy (t j))⁻¹ ∧
      riemannianClosedBallOf (C.model i).metric z R ⊆ (C.ballOpen_BD i (t j) : Set (C.model i).Carrier) := by
  let post (j : ι) : Ioi (0 : ℝ) := ⟨t j,C.start_pos.trans_le (ht j)⟩
  have hlen := (advertised_radius_tendsto_atTop C).comp (tendsto_Ioi_atTop.mpr (show Tendsto (fun j => (post j:ℝ)) l atTop from late))
  let D := (riemannianEDistOf (C.model i).metric (C.model i).basepoint z).toReal
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  have hdist : riemannianEDistOf (C.model i).metric (C.model i).basepoint z = ENNReal.ofReal D :=
    (ENNReal.ofReal_toReal (riemannianEDistOf_ne_top _ _ _)).symm
  filter_upwards [tendsto_atTop.mp hlen (D+R+1)] with j hj
  change D+R+1 ≤ (C.accuracy (t j))⁻¹ at hj
  refine ⟨by linarith,?_⟩
  intro y hy
  have h := (riemannianEDistOf_triangle (C.model i).metric (C.model i).basepoint z y).trans
    (add_le_add (le_refl _) (show riemannianEDistOf _ z y ≤ ENNReal.ofReal R from hy))
  rw [hdist,←ENNReal.ofReal_add hD hR] at h
  exact h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))

/-- A covered model ball maps inside the ambient ball of the corresponding
upper length scale. This direction follows paths in the model. -/
theorem buffered_inner_ball_image (B : Ch12.BufferedPersistentCores F K)
    (i : Fin B.count) (t : ℝ) (ht : B.start ≤ t) (z : (B.model i).Carrier)
    (hz : z ∈ riemannianBallOf (B.model i).metric (B.model i).basepoint (B.accuracy t)⁻¹)
    {a R : ℝ} (ha : 0 < a) (haR : a < R) (hR : R ≤ (B.accuracy t)⁻¹) :
    let c := B.accuracy t
    B.map i t ht '' riemannianBallOf (B.model i).metric z a ⊆
      riemannianBallOf (rescaledStageMetric F.observation t (B.start_pos.trans_le ht)) (B.map i t ht z)
        ((Real.sqrt (1+c)+c)*a) := by
  let Y := B.model i
  let U := B.domain i t
  let b := rescaledStageMetric F.observation t (B.start_pos.trans_le ht)
  let L := Real.sqrt (1+B.accuracy t)
  have hc := B.accuracy_pos t ht
  have hL : 0 < L := Real.sqrt_pos.mpr (by linarith)
  have hbuf := Ch12.closedBall_subset_buffer_S40 B i t ht z hz hR
  have hU : riemannianClosedBallOf Y.metric z R ⊆ U := hbuf.trans (B.buffer_domain i t ht)
  have hself : z ∈ riemannianClosedBallOf Y.metric z R := by
    change riemannianEDistOf _ z z ≤ _; rw [riemannianEDistOf_self]; exact bot_le
  obtain ⟨hloc,hinj⟩ := Ch12.bufferedMap_localDiffeo_S35 B i t ht
  have hupper (x : U) (hx : x.val ∈ riemannianClosedBallOf Y.metric z R) (v : TangentSpace ThreeModel x) :
      b.inner (B.map i t ht x.val) (mfderiv ThreeModel ThreeModel (fun x : U => B.map i t ht x.val) x v)
        (mfderiv ThreeModel ThreeModel (fun x : U => B.map i t ht x.val) x v) ≤ L^2*Y.metric.inner x.val v v := by
    have hm := ((B.smooth i t ht).mdifferentiableOn (by simp) x.val x.2).mdifferentiableAt (U.isOpen.mem_nhds x.2)
    have hcomp : mfderiv ThreeModel ThreeModel (fun x : U => B.map i t ht x.val) x =
      (mfderiv ThreeModel ThreeModel (B.map i t ht) x.val).comp (mfderiv ThreeModel ThreeModel (Subtype.val : U → _) x) :=
      mfderiv_comp x hm (hasMFDerivAt_subtype_val (I:=ThreeModel) U x).mdifferentiableAt
    rw [hcomp]
    simp only [ContinuousLinearMap.comp_apply,mfderiv_subtype_val_apply,L,Real.sq_sqrt (by linarith : 0 ≤ 1+B.accuracy t)]
    exact Ch12.bufferedMap_metric_upper_S40 B i t ht x.val (hbuf hx) v
  have hs := Geometry.Metric.image_closedBall_subset_ball_of_metric_upper_on_opens b Y.metric U
    (fun x : U => B.map i t ht x.val) hloc hinj ⟨z,hU hself⟩ ha haR hL (show L < L+B.accuracy t by linarith) hU hupper
  dsimp only
  rintro y ⟨w,hw,rfl⟩
  have hwa : w ∈ riemannianClosedBallOf Y.metric z a := (show riemannianEDistOf _ z w < _ from hw).le
  exact hs ⟨⟨w,hU (riemannianClosedBallOf_mono _ _ haR.le hwa)⟩,hwa,rfl⟩

/-- Two model balls bound the volume of the actual ambient ball. The upper
comparison includes paths that leave the part of the chart used to measure
the lower comparison. -/
theorem buffered_ambient_ball_volume_between (B : Ch12.BufferedPersistentCores F K)
    (i : Fin B.count) (t : ℝ) (ht : B.start ≤ t) (z : (B.model i).Carrier)
    {a d b R : ℝ} (ha : 0 < a) (hb : 0 < b) (haR : a < R) (hbR : b ≤ R)
    (hchart : riemannianClosedBallOf (B.model i).metric z R ⊆ (B.toCores.ballOpen_BD i t).carrier)
    (hR : R ≤ (B.accuracy t)⁻¹) (hα : B.accuracy t < 1)
    (hl : (Real.sqrt (1+B.accuracy t)+B.accuracy t)*a ≤ d)
    (hu : d ≤ b*Real.sqrt (1-B.accuracy t)) :
    let m := (ballVolume (rescaledStageMetric F.observation t (B.start_pos.trans_le ht)) (B.map i t ht z) d).toReal
    (ballVolume (B.model i).metric z a).toReal / coreDensityFactor (B.accuracy t) ≤ m ∧
      m ≤ Real.sqrt ((1+B.accuracy t)^3) * (ballVolume (B.model i).metric z b).toReal := by
  let h := (B.model i).metric
  let g' := rescaledStageMetric F.observation t (B.start_pos.trans_le ht)
  let p := B.map i t ht z
  let μ := riemannianVolumeMeasure ThreeModel (postStage F.observation t).Carrier g'
  let _ : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g'
  let ν := riemannianVolumeMeasure ThreeModel (B.model i).Carrier h
  let f := B.map i t ht
  let c := B.accuracy t
  have hc : 0 < c := B.accuracy_pos t ht
  have hpos : 0 < coreDensityFactor c := Real.sqrt_pos.2 (pow_pos (inv_pos.mpr (sub_pos.mpr hα)) _)
  let A := riemannianBallOf h z a
  let C := riemannianClosedBallOf h z b
  let D := riemannianBallOf g' p d
  have hz : z ∈ (B.toCores.ballOpen_BD i t).carrier := hchart (by
    change riemannianEDistOf (B.model i).metric z z ≤ _; rw [riemannianEDistOf_self]; exact bot_le)
  have hlowerball : f '' A ⊆ D := (buffered_inner_ball_image B i t ht z hz ha haR hR).trans
    (riemannianBallOf_mono g' p hl)
  have hupperball : D ⊆ f '' C := (riemannianBallOf_mono g' p hu).trans
    (Ch12.bufferedMap_ball_subset_image_S40 B i t ht z hz hb (hbR.trans hR) hα)
  have hinA : A ⊆ (B.toCores.ballOpen_BD i t).carrier := by
    intro x hx
    exact hchart (riemannianClosedBallOf_mono _ _ haR.le ((show riemannianEDistOf h z x < _ from hx).le))
  have hinC : C ⊆ (B.toCores.ballOpen_BD i t).carrier :=
    (riemannianClosedBallOf_mono _ _ hbR).trans hchart
  have hsA := (isOpen_riemannianBallOf h z a).measurableSet
  have hsC := (Geometry.Metric.isClosed_riemannianClosedBallOf h z b).measurableSet
  have heC : ν C = ballVolume h z b := (model_ball_volume_at_radius (B.model i) z hb).2.2
  have hvfin : ballVolume h z b ≠ ⊤ := ne_top_of_le_ne_top (B.model i).finite_volume.ne (measure_mono (subset_univ _))
  dsimp only
  constructor
  · apply (div_le_iff₀ hpos).mpr
    have hle : ν A ≤ ENNReal.ofReal (coreDensityFactor c) * μ D :=
      (persistent_region_volume_le B.toCores i ht hα A hsA hinA).trans (mul_le_mul' le_rfl (measure_mono (μ:=μ) hlowerball))
    have hm := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ D)) hle
    change (ν A).toReal ≤ (μ D).toReal * coreDensityFactor c
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hpos.le,mul_comm] using hm
  · let u := Real.sqrt ((1+c)^3)
    have hle : μ D ≤ ENNReal.ofReal u * ν C := (measure_mono hupperball).trans
      (persistent_region_image_volume_le B.toCores i ht hα C hsC hinC)
    rw [heC] at hle
    have hm := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvfin) hle
    change (μ D).toReal ≤ u*(ballVolume h z b).toReal
    simpa only [u,c,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] using hm

/-- On the selected buffered chart the full ambient ball at any fixed model
point has the true model ball volume in the limit, even for varying positive
radii. The time parameter may follow any cofinal observations. -/
theorem buffered_fixed_ambient_ball_volume_tendsto (B : Ch12.BufferedPersistentCores F K)
    (i : Fin B.count) (z : (B.model i).Carrier) {ι : Type*} {l : Filter ι} (t : ι → ℝ)
    (ht : ∀ j, B.start ≤ t j) (late : Tendsto t l atTop) (r : ι → ℝ) {R : ℝ} (hR : 0 < R)
    (hr : Tendsto r l (𝓝 R)) :
    Tendsto (fun j => (ballVolume (rescaledStageMetric F.observation (t j) (B.start_pos.trans_le (ht j)))
      (B.map i (t j) (ht j) z) (r j)).toReal) l (𝓝 (ballVolume (B.model i).metric z R).toReal) := by
  let T (j : ι) : Ioi (0:ℝ) := ⟨t j,B.start_pos.trans_le (ht j)⟩
  let c (j : ι) := B.accuracy (t j)
  let V (s : ℝ) := (ballVolume (B.model i).metric z s).toReal
  have hc : Tendsto c l (𝓝 0) := (persistent_accuracy_tendsto_zero B.toCores).comp
    (tendsto_Ioi_atTop.mpr (show Tendsto (fun j => (T j : ℝ)) l atTop from late))
  let u (j : ι) := Real.sqrt (1+c j)+c j
  let v (j : ι) := Real.sqrt (1-c j)
  let lower (j : ι) := r j / u j
  let upper (j : ι) := r j / v j
  have hplus := (tendsto_const_nhds (x:=(1:ℝ))).add hc
  have hminus := (tendsto_const_nhds (x:=(1:ℝ))).sub hc
  have hu : Tendsto u l (𝓝 1) := by simpa only [u,add_zero,Real.sqrt_one] using hplus.sqrt.add hc
  have hv : Tendsto v l (𝓝 1) := by simpa only [v,sub_zero,Real.sqrt_one] using hminus.sqrt
  have hlow : Tendsto lower l (𝓝 R) := by simpa only [lower,Pi.div_def,div_one] using hr.div hu one_ne_zero
  have hup : Tendsto upper l (𝓝 R) := by simpa only [upper,Pi.div_def,div_one] using hr.div hv one_ne_zero
  have hV : ContinuousAt V R := (model_ball_volume_at_radius (B.model i) z hR).2.1
  have hfactor : Tendsto (fun j => coreDensityFactor (c j)) l (𝓝 1) := by
    simpa only [coreDensityFactor,sub_zero,inv_one,one_pow,Real.sqrt_one] using ((hminus.inv₀ (by norm_num)).pow 3).sqrt
  have hfactor' : Tendsto (fun j => Real.sqrt ((1+c j)^3)) l (𝓝 1) := by
    simpa only [add_zero,one_pow,Real.sqrt_one] using (hplus.pow 3).sqrt
  have hlo : Tendsto (fun j => V (lower j)/coreDensityFactor (c j)) l (𝓝 (V R)) := by
    simpa only [Pi.div_def,Function.comp_def,div_one] using (hV.tendsto.comp hlow).div hfactor one_ne_zero
  have hhi : Tendsto (fun j => Real.sqrt ((1+c j)^3)*V (upper j)) l (𝓝 (V R)) := by
    simpa only [Pi.mul_def,Function.comp_def,one_mul] using hfactor'.mul (hV.tendsto.comp hup)
  let bound := R+1
  have hbound : R < bound := by dsimp [bound]; linarith
  have hcover := eventually_fixed_ball_in_chart B.toCores i z t ht late (hR.trans hbound).le
  have hp := hlow.eventually_const_lt hR
  have hp' := hup.eventually_const_lt hR
  have hsmall := hlow.eventually_lt_const hbound
  have hsmall' := hup.eventually_lt_const hbound
  have halpha := hc.eventually_lt_const zero_lt_one
  have pair : ∀ᶠ j in l, V (lower j)/coreDensityFactor (c j) ≤
      (ballVolume (rescaledStageMetric F.observation (t j) (B.start_pos.trans_le (ht j))) (B.map i (t j) (ht j) z) (r j)).toReal ∧
      (ballVolume (rescaledStageMetric F.observation (t j) (B.start_pos.trans_le (ht j))) (B.map i (t j) (ht j) z) (r j)).toReal ≤
        Real.sqrt ((1+c j)^3)*V (upper j) := by
    filter_upwards [hcover,hp,hp',hsmall,hsmall',halpha] with j hj h₁ h₂ hb₁ hb₂ hcj
    have hcp : 0 < c j := B.accuracy_pos _ (ht j)
    have hpu : 0 < u j := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hcp
    have hpv : 0 < v j := Real.sqrt_pos.mpr (sub_pos.mpr hcj)
    apply buffered_ambient_ball_volume_between B i (t j) (ht j) z h₁ h₂ hb₁ hb₂.le hj.2 hj.1 hcj
    · change u j * (r j/u j) ≤ r j
      rw [mul_div_cancel₀ _ hpu.ne']
    · change r j ≤ (r j/v j)*(v j)
      rw [div_mul_cancel₀ _ hpv.ne']
  exact hlo.squeeze' hhi (pair.mono fun _ h => h.1) (pair.mono fun _ h => h.2)

/-- The same selected model point stays thick at its actual curvature radius.
Its normalized ball-volume limit is the volume of the corresponding radius-two
ball in the complete model divided by eight. -/
theorem fixed_core_curvature_ball_limit (C : PersistentHyperbolicCores F K)
    (buffered : ∃ B : Ch12.BufferedPersistentCores F K, B.toCores = C)
    (i : Fin C.count) (z : (C.model i).Carrier) {ι : Type*} {l : Filter ι} (t : ι → ℝ)
    (ht : ∀ j, C.start ≤ t j) (late : Tendsto t l atTop) :
    let g' := fun j => rescaledStageMetric F.observation (t j) (C.start_pos.trans_le (ht j))
    let p := fun j => C.map i (t j) (ht j) z
    let ρ := fun j => curvatureRadius (g' j) (p j)
    let v := (ballVolume (C.model i).metric z 2).toReal / 8
    (∀ᶠ j in l, ρ j ≠ ⊤) ∧ Tendsto (fun j => (ρ j).toReal) l (𝓝 2) ∧ 0 < v ∧
      Tendsto (fun j => (ballVolume (g' j) (p j) (ρ j).toReal).toReal/(ρ j).toReal^3) l (𝓝 v) := by
  obtain ⟨B,rfl⟩ := buffered
  let C := B.toCores
  let g' (j : ι) := rescaledStageMetric F.observation (t j) (C.start_pos.trans_le (ht j))
  let p (j : ι) := C.map i (t j) (ht j) z
  let ρ (j : ι) := curvatureRadius (g' j) (p j)
  have cover := eventually_fixed_ball_in_chart C i z t ht late (le_refl (0:ℝ))
  have hpoint : ∀ᶠ j in l, z ∈ (C.ballOpen_BD i (t j)).carrier := by
    filter_upwards [cover] with j hj
    apply hj.2
    change riemannianEDistOf _ z z ≤ _
    rw [riemannianEDistOf_self]
    exact bot_le
  have hε (ε : ℝ) (he : 0 < ε) : ∀ᶠ j in l, ρ j ≠ ⊤ ∧ |(ρ j).toReal-2| < ε := by
    obtain ⟨T,hT⟩ := buffered_core_curvature_radius_close_to_two C ⟨B,rfl⟩ he
    filter_upwards [hpoint,tendsto_atTop.mp late T] with j hz hj
    exact hT (t j) (ht j) hj i z hz
  have hρ : Tendsto (fun j => (ρ j).toReal) l (𝓝 2) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [hε ε he] with j hj
    simpa only [Real.dist_eq] using hj.2
  have hv := (model_ball_volume_at_radius (C.model i) z (by norm_num : (0:ℝ)<2)).1
  have hV := buffered_fixed_ambient_ball_volume_tendsto B i z t ht late (fun j => (ρ j).toReal) (by norm_num) hρ
  refine ⟨(hε 1 zero_lt_one).mono (fun _ h => h.1),hρ,div_pos hv (by norm_num),?_⟩
  have ratio := hV.div (hρ.pow 3) (by norm_num)
  change Tendsto (fun j => (ballVolume (rescaledStageMetric F.observation (t j) (B.start_pos.trans_le (ht j)))
    (B.map i (t j) (ht j) z) (ρ j).toReal).toReal/(ρ j).toReal^3) l
    (𝓝 ((ballVolume (B.model i).metric z 2).toReal/8))
  simpa only [Pi.div_def,Pi.pow_apply,show (2:ℝ)^3=8 by norm_num] using ratio

/-- One positive lower bound for the volumes of a fixed-radius model ball
at all centers in a compact set. A finite cover suffices, even when the
compact set reaches some distance into a cusp. -/
theorem uniform_model_ball_volume_on_compact (Y : FiniteVolumeHyperbolicModel.{u}) {S : Set Y.Carrier}
    (hS : IsCompact S) {r : ℝ} (hr : 0 < r) :
    ∃ v : ℝ, 0 < v ∧ ∀ z ∈ S, v ≤ (ballVolume Y.metric z r).toReal := by
  classical
  let U (x : Y.Carrier) := riemannianBallOf Y.metric x (r/2)
  have hU (x : Y.Carrier) : IsOpen (U x) := isOpen_riemannianBallOf _ _ _
  have cov : S ⊆ ⋃ x, U x := by
    intro x _
    refine mem_iUnion.mpr ⟨x,?_⟩
    change riemannianEDistOf _ x x < ENNReal.ofReal (r/2)
    rw [riemannianEDistOf_self,ENNReal.ofReal_pos]
    exact half_pos hr
  obtain ⟨f,hf⟩ := hS.elim_finite_subcover U hU cov
  let V (x : Y.Carrier) := (ballVolume Y.metric x (r/2)).toReal
  let values := insert (1:ℝ) (f.image V)
  have hn : values.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  let v := values.min' hn
  have vpos : 0 < v := by
    rcases Finset.mem_insert.mp (values.min'_mem hn) with hone | hpoint
    · change 0 < values.min' hn
      rw [hone]
      exact zero_lt_one
    · obtain ⟨x,_,hx⟩ := Finset.mem_image.mp hpoint
      change 0 < values.min' hn
      rw [←hx]
      exact (model_ball_volume_at_radius Y x (half_pos hr)).1
  refine ⟨v,vpos,?_⟩
  intro z hz
  obtain ⟨x,hx⟩ := mem_iUnion.mp (hf hz)
  obtain ⟨hxF,hxz⟩ := mem_iUnion.mp hx
  have hmin : v ≤ V x := values.min'_le (V x) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hxF))
  apply hmin.trans (ENNReal.toReal_mono (ne_top_of_le_ne_top Y.finite_volume.ne (measure_mono (subset_univ _))) (measure_mono ?_))
  intro y hy
  have hzx : riemannianEDistOf Y.metric z x < ENNReal.ofReal (r/2) := by
    rw [riemannianEDistOf_comm]; exact hxz
  have hy' : riemannianEDistOf Y.metric x y < ENNReal.ofReal (r/2) := hy
  have hh := (riemannianEDistOf_triangle Y.metric z x y).trans_lt (ENNReal.add_lt_add hzx hy')
  change riemannianEDistOf Y.metric z y < ENNReal.ofReal r
  simpa only [←ENNReal.ofReal_add (half_pos hr).le (half_pos hr).le,add_halves] using hh

/-- The noncollapse at a fixed hyperbolic observer is uniform over every
fixed compact part of the complete model. The constant can depend on that
compact part. -/
theorem compact_core_uniform_thickness (C : PersistentHyperbolicCores F K)
    (buffered : ∃ B : Ch12.BufferedPersistentCores F K, B.toCores = C)
    (i : Fin C.count) {S : Set (C.model i).Carrier} (hS : IsCompact S) :
    ∃ w : ℝ, 0 < w ∧ ∃ T : ℝ, ∀ t (ht : C.start ≤ t), T ≤ t → ∀ z ∈ S,
      let b := rescaledStageMetric F.observation t (C.start_pos.trans_le ht)
      let p := C.map i t ht z
      let ρ := curvatureRadius b p
      ρ ≠ ⊤ ∧ 1 < ρ.toReal ∧ ρ.toReal < 3 ∧ ENNReal.ofReal (w*ρ.toReal^3) ≤ ballVolume b p ρ.toReal := by
  obtain ⟨B,rfl⟩ := buffered
  change Fin B.count at i
  change Set (B.model i).Carrier at S
  let C := B.toCores
  obtain ⟨v,hv,hvS⟩ := uniform_model_ball_volume_on_compact (B.model i) hS (by norm_num : (0:ℝ)<1/2)
  obtain ⟨D,hD,hDS⟩ := Ch12.exists_ball_of_isCompact_O21 (H:=B.model i) hS
  obtain ⟨T₀,h₀⟩ := buffered_core_curvature_radius_close_to_two C ⟨B,rfl⟩ (by norm_num : (0:ℝ)<1)
  obtain ⟨T₁,_,h₁⟩ := Ch12.accuracy_inv_large_S29 B (D+4)
  obtain ⟨T₂,h₂⟩ := B.accuracy_decay (1/8) (by norm_num)
  let T := max (max T₀ T₁) T₂
  let w := v/54
  refine ⟨w,div_pos hv (by norm_num),T,?_⟩
  intro t ht hT z hz
  change (B.model i).Carrier at z
  let c := B.accuracy t
  have hα : 0 < c := B.accuracy_pos t ht
  have hsmall : c < 1/8 := h₂ t ((le_max_right _ _).trans hT)
  have hlen : D+4 ≤ c⁻¹ := h₁ t ((le_max_right T₀ T₁).trans ((le_max_left _ _).trans hT))
  have hzD := hDS hz
  have hh : riemannianClosedBallOf (B.model i).metric z 3 ⊆ (C.ballOpen_BD i t).carrier := by
    intro y hy
    have h := (riemannianEDistOf_triangle (B.model i).metric (B.model i).basepoint z y).trans_lt
      (ENNReal.add_lt_add_of_lt_of_le (show riemannianEDistOf (B.model i).metric z y ≠ ⊤ from
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (show riemannianEDistOf (B.model i).metric z y ≤ ENNReal.ofReal 3 from hy))
        (show riemannianEDistOf (B.model i).metric _ z < ENNReal.ofReal D from hzD)
        (show riemannianEDistOf (B.model i).metric z y ≤ ENNReal.ofReal 3 from hy))
    rw [←ENNReal.ofReal_add hD.le (by norm_num : (0:ℝ)≤3)] at h
    exact h.trans_le (ENNReal.ofReal_le_ofReal (show D+3 ≤ c⁻¹ by linarith only [hlen]))
  have hzchart : z ∈ (C.ballOpen_BD i t).carrier := hh (by
    change riemannianEDistOf (B.model i).metric z z ≤ _; rw [riemannianEDistOf_self]; exact bot_le)
  obtain ⟨hfinite,hclose⟩ := h₀ t ht ((le_max_left T₀ T₁).trans ((le_max_left _ _).trans hT)) i z hzchart
  let b := rescaledStageMetric F.observation t (C.start_pos.trans_le ht)
  let p := C.map i t ht z
  let r := (curvatureRadius b p).toReal
  have hcR : |r-2| < 1 := hclose
  have h1 : 1 < r := by linarith [(abs_lt.mp hcR).1]
  have h3 : r < 3 := by linarith [(abs_lt.mp hcR).2]
  have hsplus : Real.sqrt (1+c) ≤ 3/2 := (Real.sqrt_le_iff).2 ⟨by norm_num,by linarith⟩
  have hsminus : (1:ℝ)/2 ≤ Real.sqrt (1-c) := (Real.le_sqrt (by norm_num) (by linarith)).2 (by nlinarith)
  have hcden : 0 < coreDensityFactor c := Real.sqrt_pos.mpr (pow_pos (inv_pos.mpr (by linarith)) _)
  have hinv : (1-c)⁻¹ ≤ 5/4 := (inv_le_comm₀ (by linarith) (by norm_num)).2 (by norm_num; linarith)
  have hden : coreDensityFactor c ≤ 2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num,?_⟩
    have h := pow_le_pow_left₀ (inv_nonneg.mpr (show 0 ≤ 1-c by linarith)) hinv 3
    norm_num at h ⊢; linarith
  have hb := (buffered_ambient_ball_volume_between B i t ht z (a:=1/2) (d:=1) (b:=2) (R:=3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hh (by linarith) (by linarith) (by linarith) (by nlinarith)).1
  change (ballVolume (B.model i).metric z (1/2)).toReal / coreDensityFactor c ≤ (ballVolume b p 1).toReal at hb
  have hvol : v/2 ≤ (ballVolume b p 1).toReal :=
    (div_le_div_of_nonneg_left hv.le hcden hden).trans ((div_le_div_of_nonneg_right (hvS z hz) hcden.le).trans hb)
  have hvR : w*r^3 ≤ (ballVolume b p 1).toReal := by
    apply le_trans _ hvol
    have hh₃ : r^3 ≤ 27 := by
      calc
        r^3 ≤ (3:ℝ)^3 := pow_le_pow_left₀ (by linarith) h3.le _
        _ = _ := by norm_num
    dsimp [w]; nlinarith [mul_le_mul_of_nonneg_left hh₃ hv.le]
  have hball : ENNReal.ofReal (w*r^3) ≤ ballVolume b p 1 :=
    (ENNReal.ofReal_le_ofReal hvR).trans ENNReal.ofReal_toReal_le
  exact ⟨hfinite,h1,h3,hball.trans (measure_mono (riemannianBallOf_mono _ _ h1.le))⟩

/-- On one Ricci flow selected from the initial metric, compare a fixed
model observer at all post-start times with every moving cut on the selected
observations. They have the same limiting curvature radius and different
limiting relative ball volumes. -/
theorem exists_surgery_with_fixed_and_moving_observers (P : OrientedThreeStage.{u}) (g : P.Metric) :
    ∃ (δ : ℝ → ℝ) (F : GC.Interface.RawSurgery P g) (_ : Ch11.EnhancedSurgeryProfileFull_C11F F δ),
      ∀ (K : ℕ), lateDerivativeOrder ≤ K → ∀ slices : ℕ → RegularSlice F.observation,
        (∀ j : ℕ, (j : ℝ) < (slices j).time) → (∀ j : ℕ, Nonempty (slices j).stage.Carrier) →
        ∃ L : LateCutFamily F K slices, HasBufferedCutCharts L ∧ Nonempty (CuspCutLevels L) ∧
          (∀ (i : Fin L.cores.count) (z : (L.cores.model i).Carrier),
            let b := fun t : Ici L.cores.start => rescaledStageMetric F.observation t.val (L.cores.start_pos.trans_le t.2)
            let p := fun t : Ici L.cores.start => L.cores.map i t.val t.2 z
            let ρ := fun t => curvatureRadius (b t) (p t)
            let v := (ballVolume (L.cores.model i).metric z 2).toReal / 8
            (∀ᶠ t in atTop, ρ t ≠ ⊤) ∧ Tendsto (fun t => (ρ t).toReal) atTop (𝓝 2) ∧ 0 < v ∧
              Tendsto (fun t => (ballVolume (b t) (p t) (ρ t).toReal).toReal/(ρ t).toReal^3) atTop (𝓝 v)) ∧
          ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∃ hj : L.first ≤ j,
            ∀ (i : Fin L.cores.count) (q : Fin (L.truncation j i).count) (x : Torus),
              let b := rescaledStageMetric F.observation (slices j).time (slices j).positive
              let p := transportedCuspRim L hj i q x
              ∃ r : ℝ, 0 < r ∧ curvatureRadius b p = ENNReal.ofReal r ∧ |r-2| < ε ∧
                ballVolume b p r ≤ ENNReal.ofReal (ε*r^3) ∧
                intrinsicInjectivityRadiusOf b (RiemannianMetricComplete.of_compact b) p ≤ ENNReal.ofReal (ε*r) := by
  obtain ⟨δ,F,E,_,_,htower⟩ := exists_surgery_with_vanishing_cusp_injectivity P g
  refine ⟨δ,F,E,?_⟩
  intro K hK slices ht hne
  obtain ⟨L,buf,levels,_,hRim⟩ := htower K hK slices ht hne
  refine ⟨L,buf,levels,?_,?_⟩
  · intro i z
    have late : Tendsto (fun t : Ici L.cores.start => (t:ℝ)) atTop atTop :=
      tendsto_Ici_atTop.mp (tendsto_id : Tendsto (id : Ici L.cores.start → _) atTop atTop)
    exact fixed_core_curvature_ball_limit L.cores buf i z Subtype.val (fun t => t.2) late
  · intro ε hε
    filter_upwards [hRim ε hε] with j hj'
    obtain ⟨hj,_,he⟩ := hj'
    refine ⟨hj,?_⟩
    intro i q x
    obtain ⟨r,hr,her,hclose,hinj,_,hball,_⟩ := he i q x
    exact ⟨r,hr,her,hclose,hball,hinj⟩

end RicciFlowStacksProject
end

/-! # The one-dimensional metric limit at the end of a hyperbolic cusp

The model has curvature −1/4, so lengths tangent to its horotori scale
as exp(−s/2). All distances in the estimates below are ambient Riemannian
distances of the complete model, including paths leaving the cusp. -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Integral.Measure
open GC.Endpoint GC.LongTime
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlowStacksProject

universe u
variable {Y : FiniteVolumeHyperbolicModel.{u}} (T : HyperbolicTruncation Y) (q : Fin T.count)

/-- The point with torus coordinate x and height s in the chosen cusp.
The estimates below use only nonnegative heights. -/
def cuspPointAt (x : Torus) (s : ℝ) : Y.Carrier := T.cuspMap q (x,halfSpaceOneLift s)

private theorem height_of_lift {s : ℝ} (hs : 0 ≤ s) : (halfSpaceOneLift s).val 0 = s :=
  (show max s 0 = s by exact max_eq_left hs)

/-- The height difference bounds the ambient distance below, even if a path
leaves the coordinate chart. -/
theorem cusp_height_difference_le_distance (x y : Torus) {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) :
    ENNReal.ofReal (t-s) ≤ riemannianEDistOf Y.metric (cuspPointAt T q x s) (cuspPointAt T q y t) := by
  rcases lt_or_eq_of_le ht with hlt | rfl
  · rw [riemannianEDistOf_comm]
    have hout : cuspPointAt T q x s ∉ T.cuspMap q '' {p : CuspHalfSpace | s < p.2.val 0} := by
      rintro ⟨p,hp,he⟩
      have heq : p = (x,halfSpaceOneLift s) := (T.cuspEmbedding q).isEmbedding.injective he
      rw [heq] at hp
      exact (lt_irrefl s) (by simpa only [mem_ofPred_eq,height_of_lift hs] using hp)
    have h := Ch12.ofReal_height_sub_le_edist_S26 T q (y,halfSpaceOneLift t) hs
      (by simpa only [height_of_lift (hs.trans ht)] using hlt) hout
    simpa only [height_of_lift (hs.trans ht),cuspPointAt] using h
  · simp

/-- A vertical segment high in a cusp realizes the ambient distance. -/
theorem cusp_vertical_distance (x : Torus) {s t : ℝ} (hs : 2 ≤ s) (ht : s ≤ t) :
    riemannianEDistOf Y.metric (cuspPointAt T q x s) (cuspPointAt T q x t) = ENNReal.ofReal (t-s) := by
  refine le_antisymm ?_ (cusp_height_difference_le_distance T q x x (by linarith) ht)
  have h := Ch12.edist_cusp_ray_le_S26 (Ch12.truncationAtLevel_C1 T hs) q x (z:=t-s) (sub_nonneg.mpr ht)
  rw [Ch12.truncationAtLevel_cuspMap_C1, Ch12.truncationAtLevel_cuspMap_C1] at h
  simpa only [height_of_lift (le_refl (0:ℝ)),height_of_lift (sub_nonneg.mpr ht),zero_add,sub_add_cancel,cuspPointAt] using h

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace in
/-- A uniform horizontal travel bound at every depth in this particular cusp. -/
theorem cusp_horizontal_distance_bound :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (x y : Torus) {s : ℝ}, 2 ≤ s →
      riemannianEDistOf Y.metric (cuspPointAt T q x s) (cuspPointAt T q y s) ≤
        ENNReal.ofReal (Real.exp (-s/2)*D) := by
  have htwo : (2:ℝ) ≤ 2 := le_refl _
  obtain ⟨D,hD,hs⟩ := Ch12.truncationAtLevel_slice_diam_C1 T htwo q
  refine ⟨D,hD,?_⟩
  intro x y s hs'
  obtain ⟨f,hf,h0,h1,hv⟩ := hs x y (z:=s-2) (by linarith)
  have hspeed (a : ℝ) (_ : a ∈ Ioo (0:ℝ) 1) :
      Real.sqrt (Y.metric.inner (f a) (mfderiv 𝓘(ℝ,ℝ) (𝓡 3) f a 1) (mfderiv 𝓘(ℝ,ℝ) (𝓡 3) f a 1)) ≤ Real.exp (-s/2)*D := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨mul_nonneg (Real.exp_pos _).le hD,?_⟩
    simpa only [show (2:ℝ)+(s-2)=s by ring] using (hv a).1
  have hd := riemannianEDistOf_le_of_curve_speed_bound Y.metric (γ:=f) zero_le_one
    (hf.contMDiffOn.of_le (by simp)) hspeed
  rw [h0,h1,Ch12.truncationAtLevel_cuspMap_C1,Ch12.truncationAtLevel_cuspMap_C1] at hd
  simpa only [height_of_lift (sub_nonneg.mpr hs'),sub_add_cancel,sub_zero,ENNReal.ofReal_one,mul_one,cuspPointAt] using hd

/-- Height is an additive approximation to the ambient distance on every
bounded-depth window. The error is at most the cost of traveling across one
torus at the lower endpoint. -/
theorem cusp_interval_distance_bounds :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (x y : Torus) {s t : ℝ}, 2 ≤ s → s ≤ t →
      ENNReal.ofReal (t-s) ≤ riemannianEDistOf Y.metric (cuspPointAt T q x s) (cuspPointAt T q y t) ∧
      riemannianEDistOf Y.metric (cuspPointAt T q x s) (cuspPointAt T q y t) ≤
        ENNReal.ofReal (t-s+Real.exp (-s/2)*D) := by
  obtain ⟨D,hD,hcross⟩ := cusp_horizontal_distance_bound T q
  refine ⟨D,hD,?_⟩
  intro x y s t hs ht
  refine ⟨cusp_height_difference_le_distance T q x y (by linarith) ht,?_⟩
  have h := (riemannianEDistOf_triangle Y.metric (cuspPointAt T q x s) (cuspPointAt T q y s) (cuspPointAt T q y t)).trans
    (add_le_add (hcross x y hs) (cusp_vertical_distance T q y hs ht).le)
  rwa [←ENNReal.ofReal_add (mul_nonneg (Real.exp_pos _).le hD) (sub_nonneg.mpr ht),add_comm] at h

/-- Traveling horizontally at the starting height and then vertically gives
one bound in either direction, also for a ball centered at a moving point. -/
theorem cusp_travel_from_start :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (x y : Torus) {s t : ℝ}, 2 ≤ s → 2 ≤ t →
      ENNReal.ofReal |t-s| ≤ riemannianEDistOf Y.metric (cuspPointAt T q x s) (cuspPointAt T q y t) ∧
      riemannianEDistOf Y.metric (cuspPointAt T q x s) (cuspPointAt T q y t) ≤
        ENNReal.ofReal (|t-s| + Real.exp (-s/2)*D) := by
  obtain ⟨D,hD,hcross⟩ := cusp_horizontal_distance_bound T q
  refine ⟨D,hD,?_⟩
  intro x y s t hs ht
  have hvertical : riemannianEDistOf Y.metric (cuspPointAt T q y s) (cuspPointAt T q y t) = ENNReal.ofReal |t-s| := by
    rcases le_total s t with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h),cusp_vertical_distance T q y hs h]
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h),riemannianEDistOf_comm,cusp_vertical_distance T q y ht h]
  constructor
  · rcases le_total s t with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact cusp_height_difference_le_distance T q x y (by linarith) h
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h),riemannianEDistOf_comm]
      exact cusp_height_difference_le_distance T q y x (by linarith) h
  · have bound := (riemannianEDistOf_triangle Y.metric (cuspPointAt T q x s) (cuspPointAt T q y s) (cuspPointAt T q y t)).trans
      (add_le_add (hcross x y hs) hvertical.le)
    rwa [←ENNReal.ofReal_add (mul_nonneg (Real.exp_pos _).le hD) (abs_nonneg _),add_comm] at bound

/-- On a ball of fixed radius the height coordinate contains every offset of
the corresponding interval. Its distortion on the entire height window is
at most the width of the widest horotorus there, tending to zero with depth. -/
theorem cusp_ball_interval_approximation {R : ℝ} (hR : 0 < R) :
    ∃ D : ℝ, 0 ≤ D ∧ Tendsto (fun S : ℝ => Real.exp (-(S-R)/2)*D) atTop (𝓝 0) ∧
      ∀ {S : ℝ}, 2 ≤ S-R → ∀ θ : Torus,
        riemannianBallOf Y.metric (cuspPointAt T q θ S) R ⊆
          T.cuspMap q '' {p : CuspHalfSpace | |p.2.val 0-S| < R} ∧
        (∀ u : ℝ, |u| < R → riemannianEDistOf Y.metric (cuspPointAt T q θ S) (cuspPointAt T q θ (S+u)) = ENNReal.ofReal |u|) ∧
        ∀ x y : Torus, ∀ u v : ℝ, |u| ≤ R → |v| ≤ R →
          |u-v| ≤ (riemannianEDistOf Y.metric (cuspPointAt T q x (S+u)) (cuspPointAt T q y (S+v))).toReal ∧
          (riemannianEDistOf Y.metric (cuspPointAt T q x (S+u)) (cuspPointAt T q y (S+v))).toReal ≤
            |u-v|+Real.exp (-(S-R)/2)*D := by
  obtain ⟨D,hD,htravel⟩ := cusp_travel_from_start T q
  have minus : Tendsto (fun S : ℝ => (S-R)/2) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (2*b+R)] with S hS
    linarith
  have decay : Tendsto (fun S : ℝ => Real.exp (-(S-R)/2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_div] using Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp minus)
  refine ⟨D,hD,by simpa only [zero_mul] using decay.mul_const D,?_⟩
  intro S hS θ
  have hs : 2 ≤ S := by linarith
  have hheight : (halfSpaceOneLift S).val 0 = S := height_of_lift (by linarith)
  refine ⟨?_,?_,?_⟩
  · simpa only [cuspPointAt,hheight] using Ch12.ball_subset_window_S26 T q (θ,halfSpaceOneLift S) hR (by rw [hheight]; linarith)
  · intro u hu
    have hmin : 2 ≤ S+u := by linarith [(abs_lt.mp hu).1]
    by_cases hu0 : 0 ≤ u
    · simpa only [add_sub_cancel_left,abs_of_nonneg hu0] using cusp_vertical_distance T q θ hs (show S ≤ S+u by linarith)
    · rw [riemannianEDistOf_comm,cusp_vertical_distance T q θ hmin (by linarith),abs_of_neg (by linarith : u<0)]
      congr 1; ring
  · intro x y u v hu hv
    have hu' : 2 ≤ S+u := by linarith [(abs_le.mp hu).1]
    have hv' : 2 ≤ S+v := by linarith [(abs_le.mp hv).1]
    obtain ⟨lo,hi⟩ := htravel x y hu' hv'
    have he : |S+v-(S+u)| = |u-v| := by rw [show S+v-(S+u)=v-u by ring, abs_sub_comm]
    rw [he] at lo hi
    have hlo := ENNReal.toReal_mono (riemannianEDistOf_ne_top _ _ _) lo
    have hhi := ENNReal.toReal_mono ENNReal.ofReal_ne_top hi
    rw [ENNReal.toReal_ofReal (abs_nonneg _)] at hlo
    rw [ENNReal.toReal_ofReal (add_nonneg (abs_nonneg _) (mul_nonneg (Real.exp_pos _).le hD))] at hhi
    refine ⟨hlo,hhi.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hD))⟩
    linarith [(abs_le.mp hu).1]

/-- An inner height slab lies in the ambient ball about a deep point. For
the outer slab the radius alone suffices. The inner loss is the cost of
crossing a single torus at the center's height. -/
theorem cusp_ball_slab_bounds :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x : Torus, ∀ {S R : ℝ}, 0 < R → 2 ≤ S-R →
      T.cuspMap q '' {p : CuspHalfSpace | |p.2.val 0-S| < R-Real.exp (-S/2)*D} ⊆
        riemannianBallOf Y.metric (cuspPointAt T q x S) R ∧
      riemannianBallOf Y.metric (cuspPointAt T q x S) R ⊆ T.cuspMap q '' {p : CuspHalfSpace | |p.2.val 0-S| < R} := by
  obtain ⟨D,hD,htravel⟩ := cusp_travel_from_start T q
  refine ⟨D,hD,?_⟩
  intro x S R hR hS
  have hs : 2 ≤ S := by linarith
  have hheight := height_of_lift (show 0 ≤ S by linarith)
  constructor
  · rintro _ ⟨p,hp,rfl⟩
    change |p.2.val 0-S| < R-Real.exp (-S/2)*D at hp
    have hpos := mul_nonneg (Real.exp_pos (-S/2)).le hD
    have hh : 2 ≤ p.2.val 0 := by linarith [(abs_lt.mp hp).1]
    have h := (htravel x p.1 hs hh).2
    change riemannianEDistOf Y.metric (cuspPointAt T q x S) (T.cuspMap q p) < ENNReal.ofReal R
    have he : cuspPointAt T q p.1 (p.2.val 0) = T.cuspMap q p := congrArg (T.cuspMap q) (Prod.ext rfl (halfSpaceOneLift_val_zero_self p.2))
    rw [he] at h
    exact h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hR).mpr (by linarith))
  · simpa only [cuspPointAt,hheight] using Ch12.ball_subset_window_S26 T q (x,halfSpaceOneLift S) hR (by rw [hheight]; linarith)

end RicciFlowStacksProject
end

/-!
# Exact mass of a cusp slab

The density and image calculations below adapt CuspThickDistanceVolume_S26,
by Ziyang Qin and the DifferentialGeometry contributors, revision
bafefb7ce5ce7e40417641d67e6e95727b7bba1f, under the Apache License, Version
2.0. We use equality in the pullback metric in both directions and integrate
the full exponential density on both sides of the horotorus.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Function
open DifferentialGeometry DifferentialGeometry.Integral.Measure GC.Endpoint
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Collapse GC.LongTime GC.LongTime.Ch12
open scoped Manifold ContDiff ENNReal Real
namespace RicciFlowStacksProject
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
private local instance : MeasurableSpace E₃ := borel E₃
private local instance : BorelSpace E₃ := ⟨rfl⟩
universe u
variable {H : FiniteVolumeHyperbolicModel.{u}} (T : HyperbolicTruncation H) (i : Fin T.count)

/-- The cusp Jacobian is exactly the exponential density times the reference torus density. -/
theorem cusp_angular_volume_density {v : E₃} (hv0 : 0 < v 2) :
    paramDensity H.metric (T.cuspMap i ∘ cuspAngleParam) v =
      cuspAngleConstant * (Real.exp (-v 2) *
        paramDensity (T.cusp i).torusMetric torusAngleParam (cuspCoordEquiv v).1) := by
  set gT := (T.cusp i).torusMetric
  set u := (cuspCoordEquiv v).1
  set B : LinearMap.BilinForm ℝ E₃ :=
    (cuspModelForm gT u (v 2)).compl₁₂ cuspCoordEquiv.toLinearMap cuspCoordEquiv.toLinearMap
    with hB
  have hBapp : ∀ x y : E₃, B x y = cuspModelForm gT u (v 2) (cuspCoordEquiv x) (cuspCoordEquiv y) :=
    fun x y => rfl
  have hsqrt : Real.sqrt (LinearMap.BilinForm.toMatrix
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E₃) B).det =
      cuspAngleConstant * (Real.exp (-v 2) * paramDensity gT torusAngleParam u) :=
    sqrt_det_toMatrix_cuspModelForm_comp gT u (v 2)
  have hsymm : ∀ x y, B x y = B y x := by
    intro x y
    rw [hBapp, hBapp, cuspModelForm_apply, cuspModelForm_apply, gT.symm]
    ring
  have hparam : MDifferentiableAt 𝓘(ℝ, E₃) halfCollarModel cuspAngleParam v :=
    (hasMFDerivAt_cuspAngleParam hv0).mdifferentiableAt
  have hmap : MDifferentiableAt halfCollarModel (𝓡 3) (T.cuspMap i) (cuspAngleParam v) :=
    (T.cuspEmbedding i).contMDiff.mdifferentiableAt (by simp)
  have hchain : ∀ x : E₃, mfderiv 𝓘(ℝ, E₃) (𝓡 3) (T.cuspMap i ∘ cuspAngleParam) v x =
      mfderiv halfCollarModel (𝓡 3) (T.cuspMap i) (cuspAngleParam v)
        (mfderiv 𝓘(ℝ, E₃) halfCollarModel cuspAngleParam v x) := by
    intro x
    rw [mfderiv_comp v hmap hparam]
    rfl
  have heq (x : E₃) : H.metric.inner ((T.cuspMap i ∘ cuspAngleParam) v)
      (mfderiv 𝓘(ℝ,E₃) (𝓡 3) (T.cuspMap i ∘ cuspAngleParam) v x)
      (mfderiv 𝓘(ℝ,E₃) (𝓡 3) (T.cuspMap i ∘ cuspAngleParam) v x) = B x x := by
    rw [hchain]
    change H.metric.inner (T.cuspMap i (cuspAngleParam v)) _ _ = _
    rw [T.cuspIsometry i]
    exact metric_inner_mfderiv_cuspAngleParam (T.cusp i) hv0 x x
  have hpos (x : E₃) : 0 ≤ B x x := (heq x) ▸ metric_inner_self_nonneg H.metric _ _
  have lo := rpow_mul_sqrt_det_le_paramDensity H.metric (T.cuspMap i ∘ cuspAngleParam) v hsymm hpos
    (zero_le_one : (0:ℝ) ≤ 1) (fun x => by rw [one_mul]; exact (heq x).symm.le)
  refine le_antisymm (Ch12.paramDensity_cuspMap_cuspAngle_le_S26 T i hv0) ?_
  simpa only [Real.one_rpow,one_mul,hsqrt] using lo

/-- Integrating the cusp density gives the actual volume in the complete model. -/
theorem cusp_volume_image_at_positive_height {S : Set (Torus × ℝ)}
    (hS : MeasurableSet[borel (Torus × ℝ)] S) (hSd : ∀ p ∈ S, 0 < p.2) :
    riemannianVolumeMeasure (𝓡 3) H.Carrier H.metric
        (T.cuspMap i '' ((fun p : Torus × ℝ => (p.1, halfSpaceOneLift p.2)) '' S)) =
      (@Measure.prod Torus ℝ (borel Torus) _
          (riemannianVolumeMeasure torusModel Torus (T.cusp i).torusMetric) volume).withDensity
            (fun p => ENNReal.ofReal (Real.exp (-p.2))) S := by
  set KS := cuspAngleSet S with hKSdef
  set U : Set E₃ := {v | 0 < v 2} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const (by fun_prop : Continuous fun v : E₃ => v 2)
  have hKU : KS ⊆ U := fun v hv => hSd _ hv.2
  have hKm : MeasurableSet KS := measurableSet_cuspAngleSet hS
  have hΨ : ContMDiffOn 𝓘(ℝ, E₃) (𝓡 3) 1 (T.cuspMap i ∘ cuspAngleParam) U :=
    ((T.cuspEmbedding i).contMDiff.of_le (by exact_mod_cast le_top)).comp_contMDiffOn
      ((contMDiffOn_cuspAngleParam.mono fun v (hv : 0 < v 2) => hv.le).of_le
        (by exact_mod_cast le_top))
  have hinj : InjOn (T.cuspMap i ∘ cuspAngleParam) KS := by
    intro v hv v' hv' h
    exact injOn_cuspAngleParam ⟨hv.1, (hKU hv).le⟩ ⟨hv'.1, (hKU hv').le⟩
      ((T.cuspEmbedding i).isEmbedding.injective h)
  have hT : T.cuspMap i '' ((fun p : Torus × ℝ => (p.1, halfSpaceOneLift p.2)) '' S) =
      (T.cuspMap i ∘ cuspAngleParam) '' KS := by
    rw [image_lift_eq_image_cuspAngleSet, image_comp]
  rw [hT, riemannianVolumeMeasure_image_eq H.metric hUo hKm hKU hΨ hinj,
    ← setLIntegral_cuspAngleSet_eq (T.cusp i).torusMetric hS]
  refine setLIntegral_congr_fun hKm fun v hv => ?_
  rw [cusp_angular_volume_density T i (hKU hv)]


/-- Integrating the density from a to b subtracts two exponential tails. -/
theorem cusp_slab_volume {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    riemannianVolumeMeasure (𝓡 3) H.Carrier H.metric
      (T.cuspMap i '' {p : CuspHalfSpace | a < p.2.val 0 ∧ p.2.val 0 < b}) =
      riemannianVolumeMeasure torusModel Torus (T.cusp i).torusMetric univ *
        ENNReal.ofReal (Real.exp (-a)-Real.exp (-b)) := by
  let : MeasurableSpace Torus := borel Torus
  let : BorelSpace Torus := ⟨rfl⟩
  let W : Set (Torus × ℝ) := univ ×ˢ Ioo a b
  have hW : MeasurableSet[borel (Torus × ℝ)] W :=
    measurableSet_borel_of_prod (MeasurableSet.univ.prod measurableSet_Ioo)
  have hE : {p : CuspHalfSpace | a < p.2.val 0 ∧ p.2.val 0 < b} =
      (fun p : Torus × ℝ => (p.1,halfSpaceOneLift p.2)) '' W := by
    ext p
    constructor
    · intro hp
      exact ⟨(p.1,p.2.val 0),⟨mem_univ _,hp⟩,Prod.ext rfl (halfSpaceOneLift_val_zero_self p.2)⟩
    · rintro ⟨⟨x,s⟩,hs,rfl⟩
      change a < (halfSpaceOneLift s).val 0 ∧ (halfSpaceOneLift s).val 0 < b
      change a < max s 0 ∧ max s 0 < b
      rw [max_eq_left (ha.trans hs.2.1.le)]
      exact hs.2
  rw [hE,cusp_volume_image_at_positive_height T i hW (fun p hp => ha.trans_lt hp.2.1)]
  let μ := riemannianVolumeMeasure torusModel Torus (T.cusp i).torusMetric
  let f : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (Real.exp (-s))
  let ν := (volume : Measure ℝ).withDensity f
  have hf : Measurable f := by dsimp [f]; fun_prop
  change (μ.prod volume).withDensity (fun p => f p.2) (univ ×ˢ Ioo a b) = _
  rw [←prod_withDensity_right hf,Measure.prod_prod]
  congr 1
  change ν (Ioo a b) = _
  have tail (t : ℝ) : ν (Ioi t) = ENNReal.ofReal (Real.exp (-t)) :=
    (withDensity_apply _ measurableSet_Ioi).trans (lintegral_exp_neg_Ioi t)
  have closed : ν (Ici b) = ν (Ioi b) := by
    rw [withDensity_apply _ measurableSet_Ici,withDensity_apply _ measurableSet_Ioi,
      restrict_Ioi_eq_restrict_Ici]
  rcases lt_or_eq_of_le hab with h | rfl
  · have sub : Ici b ⊆ Ioi a := fun x hx => h.trans_le hx
    have seteq : Ioo a b = Ioi a \ Ici b := by ext x; simp
    have hfin : ν (Ici b) ≠ ⊤ := by rw [closed,tail]; exact ENNReal.ofReal_ne_top
    rw [seteq,measure_sdiff sub measurableSet_Ici.nullMeasurableSet hfin,closed,tail,tail,
      ENNReal.ofReal_sub _ (Real.exp_pos _).le]
  · simp

end RicciFlowStacksProject
end

/-! # Volume per unit horotorus area for a deep hyperbolic cusp ball -/
set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Integral.Measure
open GC.Endpoint GC.LongTime
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlowStacksProject
universe u

variable {Y : FiniteVolumeHyperbolicModel.{u}} (T : HyperbolicTruncation Y) (q : Fin T.count)

/-- The reference flat torus area multiplied by the area scale at height s. -/
def cuspSectionAreaAt (s : ℝ) : ℝ :=
  (riemannianVolumeMeasure torusModel Torus (T.cusp q).torusMetric univ).toReal * Real.exp (-s)

theorem cuspSectionAreaAt_pos (s : ℝ) : 0 < cuspSectionAreaAt T q s := by
  let : MeasurableSpace Torus := borel Torus
  let : BorelSpace Torus := ⟨rfl⟩
  let g := (T.cusp q).torusMetric
  let μ := riemannianVolumeMeasure torusModel Torus g
  let _ : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let _ : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  exact mul_pos (ENNReal.toReal_pos (ne_of_gt (isOpen_univ.measure_pos μ univ_nonempty)) (measure_ne_top μ univ)) (Real.exp_pos _)

/-- A height interval of half-width r has exact volume 2 sinh(r) times the area
of its middle horotorus. -/
theorem cusp_symmetric_slab_volume {S r : ℝ} (hr : 0 ≤ r) (hS : r ≤ S) :
    (riemannianVolumeMeasure (𝓡 3) Y.Carrier Y.metric
      (T.cuspMap q '' {p : CuspHalfSpace | |p.2.val 0-S| < r})).toReal =
      cuspSectionAreaAt T q S * (2*Real.sinh r) := by
  have hset : {p : CuspHalfSpace | |p.2.val 0-S| < r} =
      {p : CuspHalfSpace | S-r < p.2.val 0 ∧ p.2.val 0 < S+r} := by
    ext p
    change |p.2.val 0 - S| < r ↔ _
    rw [abs_lt]
    constructor <;> rintro ⟨hl,hu⟩ <;> constructor <;> linarith
  have hleft : Real.exp (-(S-r)) = Real.exp (-S)*Real.exp r := by rw [←Real.exp_add]; congr 1; ring
  have hright : Real.exp (-(S+r)) = Real.exp (-S)*Real.exp (-r) := by rw [←Real.exp_add]; congr 1; ring
  have hn := sub_nonneg.mpr (Real.exp_le_exp.mpr (show -(S+r) ≤ -(S-r) by linarith))
  rw [hset,cusp_slab_volume T q (sub_nonneg.mpr hS) (by linarith),ENNReal.toReal_mul,ENNReal.toReal_ofReal hn]
  rw [hleft,hright,cuspSectionAreaAt,Real.sinh_eq]
  ring

/-- Bounds for the full ambient ball, divided by the area at its center
height. The error in the inner half-width is the diameter scale of one torus. -/
theorem cusp_ball_volume_area_bounds :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x : Torus, ∀ {S r : ℝ}, 0 < r → 2 ≤ S-r → Real.exp (-S/2)*D ≤ r →
      2*Real.sinh (r-Real.exp (-S/2)*D) ≤ (ballVolume Y.metric (cuspPointAt T q x S) r).toReal/cuspSectionAreaAt T q S ∧
      (ballVolume Y.metric (cuspPointAt T q x S) r).toReal/cuspSectionAreaAt T q S ≤ 2*Real.sinh r := by
  obtain ⟨D,hD,hslabs⟩ := cusp_ball_slab_bounds T q
  refine ⟨D,hD,?_⟩
  intro x S r hr hS hgap
  let μ := riemannianVolumeMeasure (𝓡 3) Y.Carrier Y.metric
  let V := fun r : ℝ => μ (T.cuspMap q '' {p : CuspHalfSpace | |p.2.val 0 - S| < r})
  let gap := Real.exp (-S/2)*D
  have hg0 : 0 ≤ gap := mul_nonneg (Real.exp_pos _).le hD
  have fin (M : Set Y.Carrier) : μ M ≠ ⊤ := ne_top_of_le_ne_top Y.finite_volume.ne (measure_mono (subset_univ _))
  obtain ⟨hL,hU⟩ := hslabs x hr hS
  have lo : (V (r-gap)).toReal ≤ (ballVolume Y.metric (cuspPointAt T q x S) r).toReal := ENNReal.toReal_mono (fin _) (measure_mono hL)
  have hi : (ballVolume Y.metric (cuspPointAt T q x S) r).toReal ≤ (V r).toReal := ENNReal.toReal_mono (fin _) (measure_mono hU)
  have hmodel (d : ℝ) (hd : 0 ≤ d) (hdS : d ≤ S) : (V d).toReal = cuspSectionAreaAt T q S * (2*Real.sinh d) :=
    cusp_symmetric_slab_volume T q hd hdS
  rw [hmodel (r-gap) (sub_nonneg.mpr hgap) (by linarith)] at lo
  rw [hmodel r hr.le (by linarith)] at hi
  constructor
  · apply (le_div_iff₀ (cuspSectionAreaAt_pos T q S)).mpr
    change (2*Real.sinh (r-gap))*cuspSectionAreaAt T q S ≤ _
    rwa [mul_comm] at lo
  · apply (div_le_iff₀ (cuspSectionAreaAt_pos T q S)).mpr
    simpa only [mul_comm] using hi

/-- The limiting ball volume per unit area, for any moving center on the
horotorus and any radii tending to a positive R. -/
theorem deep_cusp_ball_volume_per_area {ι : Type*} {l : Filter ι} (s r : ι → ℝ) (θ : ι → Torus)
    {R : ℝ} (hR : 0 < R) (hs : Tendsto s l atTop) (hr : Tendsto r l (𝓝 R)) :
    Tendsto (fun j => (ballVolume Y.metric (cuspPointAt T q (θ j) (s j)) (r j)).toReal /
      cuspSectionAreaAt T q (s j)) l (𝓝 (2*Real.sinh R)) := by
  obtain ⟨D,hD,hballs⟩ := cusp_ball_volume_area_bounds T q
  let e := fun j => Real.exp (-(s j)/2)*D
  have hhalf : Tendsto (fun j => s j/2) l atTop := by
    apply tendsto_atTop.mpr
    intro A
    filter_upwards [tendsto_atTop.mp hs (2*A)] with j hj
    linarith
  have hdec : Tendsto e l (𝓝 0) := by
    simpa only [e,neg_div,Function.comp_def,zero_mul] using
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hhalf)).mul_const D
  have hl : Tendsto (fun j => 2*Real.sinh (r j-e j)) l (𝓝 (2*Real.sinh R)) := by
    simpa only [sub_zero,Function.comp_def] using (Real.continuous_sinh.continuousAt.tendsto.comp (hr.sub hdec)).const_mul 2
  have hu : Tendsto (fun j => 2*Real.sinh (r j)) l (𝓝 (2*Real.sinh R)) :=
    (Real.continuous_sinh.continuousAt.tendsto.comp hr).const_mul 2
  have bounds := (show ∀ᶠ j in l, 0 < r j ∧ r j < R+1 ∧ e j < r j from
    ((hr.eventually_const_lt hR).and ((hr.eventually_lt_const (show R < R+1 by linarith)).and
      (hdec.eventually_lt hr hR))))
  let V (j : ι) := (ballVolume Y.metric (cuspPointAt T q (θ j) (s j)) (r j)).toReal/cuspSectionAreaAt T q (s j)
  have pair : ∀ᶠ j in l, 2*Real.sinh (r j-e j) ≤ V j ∧ V j ≤ 2*Real.sinh (r j) := by
    filter_upwards [bounds,tendsto_atTop.mp hs (R+3)] with j hj ht
    exact hballs (θ j) hj.1 (by linarith [hj.2.1] : 2 ≤ s j-r j) hj.2.2.le
  exact hl.squeeze' hu (pair.mono fun _ h => h.1) (pair.mono fun _ h => h.2)

end RicciFlowStacksProject
end

/-!
# Sharp volume comparison around moving centers in a hyperbolic chart

The full comparison domain has twice the advertised radius. The moving
center can approach the edge of the advertised ball, so its own test ball
can enter this extra domain. The volume comparison there keeps the
distortion constants that tend to one.

The restricted-metric calculation adapts OuterTransferVolume_S40, by Ziyang
Qin and the DifferentialGeometry contributors, revision bafefb7ce5ce7e40417641d67e6e95727b7bba1f,
under the Apache License, Version 2.0.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology DifferentialGeometry.Integral.Measure
open GC.LongTime
open scoped Manifold ContDiff ENNReal Topology
namespace RicciFlowStacksProject
universe u
variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : GC.Interface.RawSurgery P g} {K : ℕ}
private local instance (P : OrientedThreeStage.{u}) : MeasurableSpace P.Carrier := borel P.Carrier
private local instance (P : OrientedThreeStage.{u}) : BorelSpace P.Carrier := ⟨rfl⟩
private local instance (Y : FiniteVolumeHyperbolicModel.{u}) : MeasurableSpace Y.Carrier := borel Y.Carrier
private local instance (Y : FiniteVolumeHyperbolicModel.{u}) : BorelSpace Y.Carrier := ⟨rfl⟩

/-- Precise three-dimensional density bounds for a measurable set anywhere
in the factor-two buffer of the selected core chart. -/
theorem full_buffer_volume_comparison (B : Ch12.BufferedPersistentCores F K)
    (i : Fin B.count) (t : ℝ) (ht : B.start ≤ t) (ha : B.accuracy t < 1)
    {A : Set (B.model i).Carrier} (hA : MeasurableSet A)
    (hsub : A ⊆ riemannianBallOf (B.model i).metric (B.model i).basepoint (2*(B.accuracy t)⁻¹)) :
    let h := (B.model i).metric
    let b := rescaledStageMetric F.observation t (B.start_pos.trans_le ht)
    let ν := riemannianVolumeMeasure ThreeModel (B.model i).Carrier h
    let μ := riemannianVolumeMeasure ThreeModel (postStage F.observation t).Carrier b
    ν A ≤ ENNReal.ofReal (coreDensityFactor (B.accuracy t)) * μ (B.map i t ht '' A) ∧
      μ (B.map i t ht '' A) ≤ ENNReal.ofReal (Real.sqrt ((1+B.accuracy t)^3)) * ν A := by
  let U := B.domain i t
  let : MeasurableSpace U := borel U
  let : BorelSpace U := ⟨rfl⟩
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp (Geometry.isSigmaCompact_of_isOpen ThreeModel U.isOpen)
  let b := rescaledStageMetric F.observation t (B.start_pos.trans_le ht)
  let f : U → (postStage F.observation t).Carrier := fun x => B.map i t ht x
  obtain ⟨hf,hinj⟩ := Ch12.bufferedMap_localDiffeo_S35 B i t ht
  let gp := Geometry.Metric.pullbackMetricOfInjectiveLocalDiffeomorph b f hf hinj
  let h := (B.model i).metric
  let hr := h.restrictOpen U
  let A' : Set U := Subtype.val ⁻¹' A
  have hA' : MeasurableSet A' := continuous_subtype_val.measurable hA
  have hin : A ⊆ U := hsub.trans (B.buffer_domain i t ht)
  have hmetric := Geometry.Metric.pullbackMetricOfInjectiveLocalDiffeomorph_inner b f hf hinj
  have htarget := Geometry.Measure.riemannianVolumeMeasure_image_eq_of_injective_local_isometry gp b f hf hinj hmetric hA'
  have himage : f '' A' = B.map i t ht '' A := by
    ext w
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.val,hx,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hin hx⟩,hx,rfl⟩
  rw [himage] at htarget
  have hmodel := Geometry.Measure.riemannianVolumeMeasure_restrictOpen_preimage_of_subset h U hA hin
  have hpair (x : U) (hx : x ∈ A') (v : TangentSpace ThreeModel x) :
      (1-B.accuracy t)*hr.inner x v v ≤ gp.inner x v v ∧ gp.inner x v v ≤ (1+B.accuracy t)*hr.inner x v v := by
    have hm := ((B.smooth i t ht).mdifferentiableOn (by simp) x.val x.2).mdifferentiableAt (U.isOpen.mem_nhds x.2)
    have comp : mfderiv ThreeModel ThreeModel f x =
      (mfderiv ThreeModel ThreeModel (B.map i t ht) x.val).comp (mfderiv ThreeModel ThreeModel (Subtype.val : U → _) x) :=
      mfderiv_comp x hm (hasMFDerivAt_subtype_val (I:=ThreeModel) U x).mdifferentiableAt
    rw [hmetric,comp]
    simp only [ContinuousLinearMap.comp_apply,mfderiv_subtype_val_apply]
    exact ⟨Ch12.bufferedMap_metric_lower_S40 B i t ht x.val (hsub hx) v,Ch12.bufferedMap_metric_upper_S40 B i t ht x.val (hsub hx) v⟩
  have hpos : 0 < 1-B.accuracy t := sub_pos.mpr ha
  have hmin (x : U) (hx : x ∈ A') (v : TangentSpace ThreeModel x) :
      hr.inner x v v ≤ (1-B.accuracy t)⁻¹*gp.inner x v v := by
    rw [inv_mul_eq_div,le_div_iff₀ hpos,mul_comm]
    exact (hpair x hx v).1
  have hmax := PDE.RicciFlow.Perelman.KappaSolutions.riemannianVolumeMeasure_le_on hr gp hA'
    (show 0 < 1+B.accuracy t by linarith [B.accuracy_pos t ht]) (fun x hx v => (hpair x hx v).2)
  have hmin' := PDE.RicciFlow.Perelman.KappaSolutions.riemannianVolumeMeasure_le_on gp hr hA' (inv_pos.mpr hpos) hmin
  change riemannianVolumeMeasure ThreeModel U hr A' = _ at hmodel
  rw [htarget,hmodel] at hmax hmin'
  dsimp only
  exact ⟨by simpa only [coreDensityFactor,finrank_euclideanSpace_fin] using hmin',by simpa only [finrank_euclideanSpace_fin] using hmax⟩

/-- Two model balls bound the volume of the actual ambient ball. The upper
comparison includes paths that leave the part of the chart used to measure
the lower comparison. -/
theorem full_buffer_ambient_ball_volume_between (B : Ch12.BufferedPersistentCores F K)
    (i : Fin B.count) (t : ℝ) (ht : B.start ≤ t) (z : (B.model i).Carrier)
    {a d b R : ℝ} (ha : 0 < a) (hb : 0 < b) (haR : a < R) (hbR : b ≤ R)
    (hz : z ∈ riemannianBallOf (B.model i).metric (B.model i).basepoint (B.accuracy t)⁻¹)
    (hR : R ≤ (B.accuracy t)⁻¹) (hα : B.accuracy t < 1)
    (hl : (Real.sqrt (1+B.accuracy t)+B.accuracy t)*a ≤ d)
    (hu : d ≤ b*Real.sqrt (1-B.accuracy t)) :
    let m := (ballVolume (rescaledStageMetric F.observation t (B.start_pos.trans_le ht)) (B.map i t ht z) d).toReal
    (ballVolume (B.model i).metric z a).toReal / coreDensityFactor (B.accuracy t) ≤ m ∧
      m ≤ Real.sqrt ((1+B.accuracy t)^3) * (ballVolume (B.model i).metric z b).toReal := by
  let h := (B.model i).metric
  let g' := rescaledStageMetric F.observation t (B.start_pos.trans_le ht)
  let p := B.map i t ht z
  let μ := riemannianVolumeMeasure ThreeModel (postStage F.observation t).Carrier g'
  let _ : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g'
  let ν := riemannianVolumeMeasure ThreeModel (B.model i).Carrier h
  let f := B.map i t ht
  let c := B.accuracy t
  have hc : 0 < c := B.accuracy_pos t ht
  have hpos : 0 < coreDensityFactor c := Real.sqrt_pos.2 (pow_pos (inv_pos.mpr (sub_pos.mpr hα)) _)
  let A := riemannianBallOf h z a
  let C := riemannianClosedBallOf h z b
  let D := riemannianBallOf g' p d
  have hchart := Ch12.closedBall_subset_buffer_S40 B i t ht z hz hR
  have hlowerball : f '' A ⊆ D := (buffered_inner_ball_image B i t ht z hz ha haR hR).trans
    (riemannianBallOf_mono g' p hl)
  have hupperball : D ⊆ f '' C := (riemannianBallOf_mono g' p hu).trans
    (Ch12.bufferedMap_ball_subset_image_S40 B i t ht z hz hb (hbR.trans hR) hα)
  have hinA : A ⊆ riemannianBallOf h (B.model i).basepoint (2*(B.accuracy t)⁻¹) := by
    intro x hx
    exact hchart (riemannianClosedBallOf_mono _ _ haR.le ((show riemannianEDistOf h z x < _ from hx).le))
  have hinC : C ⊆ riemannianBallOf h (B.model i).basepoint (2*(B.accuracy t)⁻¹) :=
    (riemannianClosedBallOf_mono _ _ hbR).trans hchart
  have hsA := (isOpen_riemannianBallOf h z a).measurableSet
  have hsC := (Geometry.Metric.isClosed_riemannianClosedBallOf h z b).measurableSet
  have heC : ν C = ballVolume h z b := (model_ball_volume_at_radius (B.model i) z hb).2.2
  have hvfin : ballVolume h z b ≠ ⊤ := ne_top_of_le_ne_top (B.model i).finite_volume.ne (measure_mono (subset_univ _))
  dsimp only
  constructor
  · apply (div_le_iff₀ hpos).mpr
    have hle : ν A ≤ ENNReal.ofReal (coreDensityFactor c) * μ D :=
      (full_buffer_volume_comparison B i t ht hα hsA hinA).1.trans (mul_le_mul' le_rfl (measure_mono (μ:=μ) hlowerball))
    have hm := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ D)) hle
    change (ν A).toReal ≤ (μ D).toReal * coreDensityFactor c
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hpos.le,mul_comm] using hm
  · let u := Real.sqrt ((1+c)^3)
    have hle : μ D ≤ ENNReal.ofReal u * ν C := (measure_mono hupperball).trans
      (full_buffer_volume_comparison B i t ht hα hsC hinC).2
    rw [heC] at hle
    have hm := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvfin) hle
    change (μ D).toReal ≤ u*(ballVolume h z b).toReal
    simpa only [u,c,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] using hm

end RicciFlowStacksProject
end

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology DifferentialGeometry.Integral.Measure
open GC.LongTime
open scoped Manifold ContDiff ENNReal Topology

namespace RicciFlowStacksProject
universe u
variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : GC.Interface.RawSurgery P g} {K : ℕ}

-- The lower/upper metric and density factors below tend to one independently
-- of the size of the model ball volume. This remains effective after dividing
-- by a normalization that itself tends to zero.
/-- Transfer a normalized ball-volume limit at moving model points to full
ambient balls in the rescaled manifold, using the factor-two chart buffer. -/
theorem buffered_moving_ball_normalized_volume (B : Ch12.BufferedPersistentCores F K)
    (i : Fin B.count) {ι : Type*} {l : Filter ι} (t : ι → ℝ) (ht : ∀ j, B.start ≤ t j)
    (late : Tendsto t l atTop) (z : ι → (B.model i).Carrier)
    (hz : ∀ᶠ j in l, z j ∈ riemannianBallOf (B.model i).metric (B.model i).basepoint (B.accuracy (t j))⁻¹)
    (weight : ι → ℝ) (hw : ∀ᶠ j in l, 0 < weight j) {R C : ℝ} (hR : 0 < R)
    (hmodel : ∀ d : ι → ℝ, Tendsto d l (𝓝 R) →
      Tendsto (fun j => (ballVolume (B.model i).metric (z j) (d j)).toReal / weight j) l (𝓝 C))
    (r : ι → ℝ) (hr : Tendsto r l (𝓝 R)) :
    Tendsto (fun j => (ballVolume (rescaledStageMetric F.observation (t j) (B.start_pos.trans_le (ht j)))
      (B.map i (t j) (ht j) (z j)) (r j)).toReal / weight j) l (𝓝 C) := by
  let T (j : ι) : Ioi (0:ℝ) := ⟨t j,B.start_pos.trans_le (ht j)⟩
  let c (j : ι) := B.accuracy (t j)
  let V (j : ι) (s : ℝ) := (ballVolume (B.model i).metric (z j) s).toReal / weight j
  let m (j : ι) := (ballVolume (rescaledStageMetric F.observation (t j) (B.start_pos.trans_le (ht j)))
    (B.map i (t j) (ht j) (z j)) (r j)).toReal
  have ht' : Tendsto T l atTop := tendsto_Ioi_atTop.mpr (show Tendsto (fun j => (T j : ℝ)) l atTop from late)
  have hc : Tendsto c l (𝓝 0) := (persistent_accuracy_tendsto_zero B.toCores).comp ht'
  let u (j : ι) := Real.sqrt (1+c j)+c j
  let v (j : ι) := Real.sqrt (1-c j)
  let lower (j : ι) := r j/u j
  let upper (j : ι) := r j/v j
  have hp := (tendsto_const_nhds (x:=(1:ℝ))).add hc
  have hm := (tendsto_const_nhds (x:=(1:ℝ))).sub hc
  have hu : Tendsto u l (𝓝 1) := by simpa only [u,add_zero,Real.sqrt_one] using hp.sqrt.add hc
  have hv : Tendsto v l (𝓝 1) := by simpa only [v,sub_zero,Real.sqrt_one] using hm.sqrt
  have hl : Tendsto lower l (𝓝 R) := by simpa only [lower,Pi.div_def,div_one] using hr.div hu one_ne_zero
  have hh : Tendsto upper l (𝓝 R) := by simpa only [upper,Pi.div_def,div_one] using hr.div hv one_ne_zero
  have hf : Tendsto (fun j => coreDensityFactor (c j)) l (𝓝 1) := by
    simpa only [coreDensityFactor,sub_zero,inv_one,one_pow,Real.sqrt_one] using ((hm.inv₀ (by norm_num)).pow 3).sqrt
  have hf' : Tendsto (fun j => Real.sqrt ((1+c j)^3)) l (𝓝 1) := by
    simpa only [add_zero,one_pow,Real.sqrt_one] using (hp.pow 3).sqrt
  have hlo : Tendsto (fun j => V j (lower j)/coreDensityFactor (c j)) l (𝓝 C) := by
    simpa only [V,Pi.div_def,div_one] using (hmodel lower hl).div hf one_ne_zero
  have hhi : Tendsto (fun j => Real.sqrt ((1+c j)^3)*V j (upper j)) l (𝓝 C) := by
    simpa only [V,Pi.mul_def,one_mul] using hf'.mul (hmodel upper hh)
  let bound := R+1
  have hb : R < bound := by dsimp [bound]; linarith
  have hlen := (advertised_radius_tendsto_atTop B.toCores).comp ht'
  have hpair : ∀ᶠ j in l, V j (lower j)/coreDensityFactor (c j) ≤ m j/weight j ∧
      m j/weight j ≤ Real.sqrt ((1+c j)^3)*V j (upper j) := by
    filter_upwards [hz,hw,tendsto_atTop.mp hlen bound,hl.eventually_const_lt hR,hh.eventually_const_lt hR,
      hl.eventually_lt_const hb,hh.eventually_lt_const hb,hc.eventually_lt_const zero_lt_one]
      with j hx hpos hn h₁ h₂ hb₁ hb₂ hcj
    have hcp : 0 < c j := B.accuracy_pos _ (ht j)
    have hpu : 0 < u j := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hcp
    have hpv : 0 < v j := Real.sqrt_pos.mpr (sub_pos.mpr hcj)
    have pair := full_buffer_ambient_ball_volume_between B i (t j) (ht j) (z j) h₁ h₂ hb₁ hb₂.le hx hn hcj
      (show u j * (r j/u j) ≤ r j by rw [mul_div_cancel₀ _ hpu.ne'])
      (show r j ≤ (r j/v j)*(v j) by rw [div_mul_cancel₀ _ hpv.ne'])
    obtain ⟨lo,hi⟩ := pair
    constructor
    · exact (by simpa only [V,div_right_comm] using div_le_div_of_nonneg_right lo hpos.le)
    · exact (by simpa only [V,mul_div_assoc] using div_le_div_of_nonneg_right hi hpos.le)
  exact hlo.squeeze' hhi (hpair.mono fun _ h => h.1) (hpair.mono fun _ h => h.2)

end RicciFlowStacksProject
end

/-! # The ambient ball measured in the area units of its actual cutting torus -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open GC.Endpoint GC.LongTime
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlowStacksProject
universe u
variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : GC.Interface.RawSurgery P g} {K : ℕ}
variable {slices : ℕ → RegularSlice F.observation}
private local instance (P : OrientedThreeStage.{u}) : MeasurableSpace P.Carrier := borel P.Carrier
private local instance (P : OrientedThreeStage.{u}) : BorelSpace P.Carrier := ⟨rfl⟩

/-- A cusp label in the fixed model names exactly one boundary torus in its
truncation at depth S. -/
def deepenedCuspPort {Y : FiniteVolumeHyperbolicModel.{u}} (base U : HyperbolicTruncation Y)
    {S : ℝ} (hS : 2 ≤ S) (heq : U = Ch12.truncationAtLevel_C1 base hS) (q : Fin base.count) : Fin U.count :=
  ⟨q.val,by rw [heq]; exact q.isLt⟩

theorem deepened_cusp_rim_eq {Y : FiniteVolumeHyperbolicModel.{u}} (base U : HyperbolicTruncation Y)
    {S : ℝ} (hS : 2 ≤ S) (heq : U = Ch12.truncationAtLevel_C1 base hS) (q : Fin base.count) (x : Torus) :
    modelCuspRim U (deepenedCuspPort base U hS heq q) x = cuspPointAt base q x S := by
  subst U
  exact Ch12.truncationAtLevel_cusp_zero_C1 base hS q x

/-- The reference expression Area(q) exp(−S) equals the actual area induced
by the exact hyperbolic metric on the model horotorus at depth S. -/
theorem deepened_cusp_area_eq {Y : FiniteVolumeHyperbolicModel.{u}} (base U : HyperbolicTruncation Y)
    {S : ℝ} (hS : 2 ≤ S) (heq : U = Ch12.truncationAtLevel_C1 base hS) (q : Fin base.count) :
    cuspTorusArea (U.cusp (deepenedCuspPort base U hS heq q)).torusMetric = cuspSectionAreaAt base q S := by
  subst U
  let c := Real.exp (-S)
  have he : ((Ch12.truncationAtLevel_C1 base hS).cusp q).torusMetric = scaleMetric c (Real.exp_pos _) (base.cusp q).torusMetric := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    exact Ch12.truncationAtLevel_cusp_torusMetric_C1 base hS q x v w
  change cuspTorusArea ((Ch12.truncationAtLevel_C1 base hS).cusp q).torusMetric = _
  rw [he,cuspTorusArea,volume_scale_apply,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2 := by
    rw [Module.finrank_prod,finrank_euclideanSpace_fin]
  rw [hdim,Real.sq_sqrt (Real.exp_pos _).le]
  exact mul_comm _ _

/-- The reference normalization converts complete-model cusp balls to full
rescaled-slice balls at moving points. Model depth and flow time may grow at
different rates, provided that the moving center stays in the selected chart. -/
theorem persistent_cusp_ball_per_model_area (C : PersistentHyperbolicCores F K)
    (buffered : ∃ B : Ch12.BufferedPersistentCores F K, B.toCores = C)
    (i : Fin C.count) (base : HyperbolicTruncation (C.model i)) (q : Fin base.count)
    {ι : Type*} {l : Filter ι} (t s : ι → ℝ) (θ : ι → Torus) (ht : ∀ j, C.start ≤ t j)
    (late : Tendsto t l atTop) (deep : Tendsto s l atTop)
    (hz : ∀ᶠ j in l, cuspPointAt base q (θ j) (s j) ∈ (C.ballOpen_BD i (t j)).carrier)
    (r : ι → ℝ) {R : ℝ} (hR : 0 < R) (hr : Tendsto r l (𝓝 R)) :
    Tendsto (fun j => (ballVolume (rescaledStageMetric F.observation (t j) (C.start_pos.trans_le (ht j)))
      (C.map i (t j) (ht j) (cuspPointAt base q (θ j) (s j))) (r j)).toReal / cuspSectionAreaAt base q (s j)) l
        (𝓝 (2*Real.sinh R)) := by
  obtain ⟨B,rfl⟩ := buffered
  apply buffered_moving_ball_normalized_volume B i t ht late (fun j => cuspPointAt base q (θ j) (s j)) hz
    (fun j => cuspSectionAreaAt base q (s j)) (Eventually.of_forall (fun _ => cuspSectionAreaAt_pos _ _ _)) hR _ r hr
  exact fun d hd => deep_cusp_ball_volume_per_area base q s d θ hR deep hd

/-- Along the selected observations the area factor in the denominator can
be taken in the actual rescaled slice. Every point of that transported
horotorus gives the same limiting coefficient. -/
theorem moving_cusp_ball_per_actual_area (L : LateCutFamily F K slices) (buffered : HasBufferedCutCharts L)
    (levels : CuspCutLevels L) (time_late : Tendsto (fun j => (slices j).time) atTop atTop)
    (i : Fin L.cores.count) (q : Fin (levels.base i).count)
    {ι : Type*} {l : Filter ι} (j : ι → ℕ) (cofinal : Tendsto j l atTop)
    (hj : ∀ k, L.first ≤ j k) (ha : ∀ k, L.cores.accuracy (slices (j k)).time < 1)
    (θ : ι → Torus) (r : ι → ℝ) {R : ℝ} (hR : 0 < R) (hr : Tendsto r l (𝓝 R)) :
    let q' := fun k => deepenedCuspPort (levels.base i) (L.truncation (j k) i) (levels.two_le _) (levels.atLevel _ i) q
    let p := fun k => transportedCuspRim L (hj k) i (q' k) (θ k)
    let b := fun k => rescaledStageMetric F.observation (slices (j k)).time (slices (j k)).positive
    let area := fun k => cuspTorusArea (transportedCuspRimMetric L (hj k) (ha k) i (q' k))
    Tendsto (fun k => (ballVolume (b k) (p k) (r k)).toReal / area k) l (𝓝 (2*Real.sinh R)) := by
  let base := levels.base i
  let t k := (slices (j k)).time
  let s k := levels.depth (j k)
  let c k := L.cores.accuracy (t k)
  let a k := cuspSectionAreaAt base q (s k)
  let port k := deepenedCuspPort base (L.truncation (j k) i) (levels.two_le _) (levels.atLevel _ i) q
  let y k := modelCuspRim (L.truncation (j k) i) (port k) (θ k)
  let area k := cuspTorusArea (transportedCuspRimMetric L (hj k) (ha k) i (port k))
  let b k := rescaledStageMetric F.observation (t k) (slices (j k)).positive
  let p k := transportedCuspRim L (hj k) i (port k) (θ k)
  have hy (k : ι) : y k = cuspPointAt base q (θ k) (s k) :=
    deepened_cusp_rim_eq base (L.truncation (j k) i) (levels.two_le _) (levels.atLevel _ i) q (θ k)
  have hArea (k : ι) : cuspTorusArea ((L.truncation (j k) i).cusp (port k)).torusMetric = a k :=
    deepened_cusp_area_eq base (L.truncation (j k) i) (levels.two_le _) (levels.atLevel _ i) q
  have htime : Tendsto t l atTop := time_late.comp cofinal
  have depth : Tendsto s l atTop := (cusp_cut_depth_tendsto_atTop L levels time_late).comp cofinal
  have hchart (k : ι) : y k ∈ (L.cores.ballOpen_BD i (t k)).carrier := by
    apply L.core_in_ball (j k) (hj k) i
    exact ⟨(L.truncation (j k) i).boundary.torusMap (port k) (θ k),((L.truncation (j k) i).cusp_zero (port k) (θ k)).symm⟩
  have hmain := persistent_cusp_ball_per_model_area L.cores buffered i base q t s θ
    (fun k => L.time_late _ (hj k)) htime depth (Eventually.of_forall fun k => (hy k) ▸ hchart k) r hR hr
  have hV : Tendsto (fun k => (ballVolume (b k) (p k) (r k)).toReal/a k) l (𝓝 (2*Real.sinh R)) := by
    apply hmain.congr'
    filter_upwards with k
    change _ = (ballVolume (b k) (L.cores.map i (t k) (L.time_late _ (hj k)) (y k)) (r k)).toReal/a k
    rw [hy]
  let post k : Ioi (0:ℝ) := ⟨t k,(slices (j k)).positive⟩
  have hc : Tendsto c l (𝓝 0) := (persistent_accuracy_tendsto_zero L.cores).comp
    (tendsto_Ioi_atTop.mpr (show Tendsto (fun k => (post k:ℝ)) l atTop from htime))
  have harea (k : ι) : 1-c k ≤ area k/a k ∧ area k/a k ≤ 1+c k := by
    have ap : 0 < a k := cuspSectionAreaAt_pos _ _ _
    have he := transportedCuspRim_area_bounds L (hj k) (ha k) i (port k)
    dsimp only at he
    rw [hArea] at he
    exact ⟨(le_div_iff₀ ap).mpr he.1,(div_le_iff₀ ap).mpr he.2⟩
  have hA : Tendsto (fun k => area k/a k) l (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g:=fun k => 1-c k) (h:=fun k => 1+c k)
    · simpa only [sub_zero] using tendsto_const_nhds.sub hc
    · simpa only [add_zero] using tendsto_const_nhds.add hc
    · exact fun k => (harea k).1
    · exact fun k => (harea k).2
  have ratio := hV.div hA one_ne_zero
  apply (show Tendsto (fun k => ((ballVolume (b k) (p k) (r k)).toReal/a k)/(area k/a k)) l (𝓝 (2*Real.sinh R))
    by simpa only [Pi.div_def,div_one] using ratio).congr'
  filter_upwards with k
  exact div_div_div_cancel_right₀ (cuspSectionAreaAt_pos base q (s k)).ne' _ _

end RicciFlowStacksProject
end

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open GC.Endpoint GC.LongTime
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlowStacksProject
universe u
variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : GC.Interface.RawSurgery P g} {K : ℕ}
variable {slices : ℕ → RegularSlice F.observation}

/-- Full ambient ball volume at the actual lower curvature radius, divided
by the induced area of the transported torus through the marked point. -/
def rimBallVolumePerArea (L : LateCutFamily F K slices) {j : ℕ} (hj : L.first ≤ j)
    (ha : L.cores.accuracy (slices j).time < 1) (i : Fin L.cores.count)
    (q : Fin (L.truncation j i).count) (x : Torus) : ℝ :=
  let b := rescaledStageMetric F.observation (slices j).time (slices j).positive
  let p := transportedCuspRim L hj i q x
  (ballVolume b p (curvatureRadius b p).toReal).toReal / cuspTorusArea (transportedCuspRimMetric L hj ha i q)

/-- Every selection of points on one coherently identified cutting torus has
the same ball-volume coefficient at the actual curvature radius. -/
theorem moving_curvature_ball_per_actual_area (L : LateCutFamily F K slices) (buffered : HasBufferedCutCharts L)
    (levels : CuspCutLevels L) (late : Tendsto (fun j => (slices j).time) atTop atTop)
    (i : Fin L.cores.count) (q : Fin (levels.base i).count)
    {ι : Type*} {l : Filter ι} (j : ι → ℕ) (cofinal : Tendsto j l atTop)
    (hj : ∀ k, L.first ≤ j k) (ha : ∀ k, L.cores.accuracy (slices (j k)).time < 1)
    (θ : ι → Torus) :
    let port := fun k => deepenedCuspPort (levels.base i) (L.truncation (j k) i) (levels.two_le _) (levels.atLevel _ i) q
    Tendsto (fun k => rimBallVolumePerArea L (hj k) (ha k) i (port k) (θ k)) l (𝓝 (2*Real.sinh 2)) := by
  let port k := deepenedCuspPort (levels.base i) (L.truncation (j k) i) (levels.two_le _) (levels.atLevel _ i) q
  let p k := transportedCuspRim L (hj k) i (port k) (θ k)
  let b k := rescaledStageMetric F.observation (slices (j k)).time (slices (j k)).positive
  let r k := (curvatureRadius (b k) (p k)).toReal
  have hr : Tendsto r l (𝓝 2) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [cofinal.eventually (moving_rim_curvature_radius_two_and_collapse L levels buffered late ε hε)] with k hk
    obtain ⟨hk',_,hall⟩ := hk
    obtain ⟨v,hv,he,hclose,_,_⟩ := hall i (port k) (θ k)
    change |(curvatureRadius (b k) (p k)).toReal-2| < ε
    rw [he,ENNReal.toReal_ofReal hv.le]
    exact hclose
  exact moving_cusp_ball_per_actual_area L buffered levels late i q j cofinal hj ha θ r (by norm_num) hr

/-- A single late index works uniformly for every geometric seam and every
point on each seam. The proof allows the pointed torus to vary with the index. -/
theorem all_moving_tori_ball_volume_per_area (L : LateCutFamily F K slices) (buffered : HasBufferedCutCharts L)
    (levels : CuspCutLevels L) (late : Tendsto (fun j => (slices j).time) atTop atTop) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∃ (hj : L.first ≤ j) (ha : L.cores.accuracy (slices j).time < 1),
      ∀ (i : Fin L.cores.count) (q : Fin (L.truncation j i).count) (x : Torus),
        |rimBallVolumePerArea L hj ha i q x - 2*Real.sinh 2| < ε := by
  classical
  intro ε hε
  obtain ⟨m,hm⟩ := eventually_atTop.mp (moving_rim_curvature_radius_two_and_collapse L levels buffered late 1 zero_lt_one)
  let J := Ici m
  have hj (k : J) : L.first ≤ (k:ℕ) := (hm k k.2).choose
  have ha (k : J) : L.cores.accuracy (slices k).time < 1 := (hm k k.2).choose_spec.choose
  let port (k : J) (i : Fin L.cores.count) (q : Fin (levels.base i).count) :=
    deepenedCuspPort (levels.base i) (L.truncation k i) (levels.two_le k) (levels.atLevel k i) q
  let f (k : J) (i : Fin L.cores.count) (q : Fin (levels.base i).count) (x : Torus) :=
    rimBallVolumePerArea L (hj k) (ha k) i (port k i q) x
  have cofinal : Tendsto (fun k : J => (k:ℕ)) atTop atTop :=
    tendsto_Ici_atTop.mp (tendsto_id : Tendsto (id : J → J) atTop atTop)
  have uniform (i : Fin L.cores.count) (q : Fin (levels.base i).count) :
      ∀ᶠ k : J in atTop, ∀ x : Torus, |f k i q x-2*Real.sinh 2| < ε := by
    let bad (k : J) : Prop := ∃ x : Torus, ¬ |f k i q x-2*Real.sinh 2| < ε
    let θ (k : J) : Torus := if h : bad k then h.choose else Classical.choice (inferInstance : Nonempty Torus)
    have ht := moving_curvature_ball_per_actual_area L buffered levels late i q Subtype.val cofinal hj ha θ
    have he := Metric.tendsto_nhds.mp ht ε hε
    filter_upwards [he] with k hk
    intro x
    by_contra hcon
    have hbad : bad k := ⟨x,hcon⟩
    have badp : ¬ |f k i q (θ k)-2*Real.sinh 2| < ε := by simpa only [θ,dite_eq_left hbad] using hbad.choose_spec
    exact badp (by simpa only [Real.dist_eq] using hk)
  have all : ∀ᶠ k : J in atTop, ∀ i : Fin L.cores.count, ∀ q : Fin (levels.base i).count,
      ∀ x : Torus, |f k i q x-2*Real.sinh 2| < ε :=
    Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (uniform i))
  obtain ⟨N,hN⟩ := eventually_atTop.mp all
  filter_upwards [eventually_ge_atTop (N:ℕ)] with n hn
  let k : J := ⟨n,N.2.trans hn⟩
  refine ⟨hj k,ha k,?_⟩
  intro i p x
  let q : Fin (levels.base i).count := ⟨p.val,by
    have hcount := congrArg (fun T : HyperbolicTruncation (L.cores.model i) => T.count) (levels.atLevel n i)
    exact lt_of_lt_of_eq p.isLt hcount⟩
  have eqport : port k i q = p := Fin.ext rfl
  have h := hN k hn i q x
  change |rimBallVolumePerArea L (hj k) (ha k) i (port k i q) x - 2*Real.sinh 2| < ε at h
  rwa [eqport] at h

/-- Starting from the given metric, one flow with surgery has the sharp
volume-per-area limit on every moving cutting torus of its deep family. -/
theorem exists_surgery_with_sharp_cusp_ball_volume (P : OrientedThreeStage.{u}) (g : P.Metric) :
    ∃ (δ : ℝ → ℝ) (F : GC.Interface.RawSurgery P g) (_ : Ch11.EnhancedSurgeryProfileFull_C11F F δ),
      ∀ (K : ℕ), lateDerivativeOrder ≤ K → ∀ slices : ℕ → RegularSlice F.observation,
        (∀ j : ℕ, (j:ℝ) < (slices j).time) → (∀ j : ℕ, Nonempty (slices j).stage.Carrier) →
        ∃ L : LateCutFamily F K slices, HasBufferedCutCharts L ∧ Nonempty (CuspCutLevels L) ∧
          ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∃ (hj : L.first ≤ j) (ha : L.cores.accuracy (slices j).time < 1),
            ∀ (i : Fin L.cores.count) (q : Fin (L.truncation j i).count) (x : Torus),
              |rimBallVolumePerArea L hj ha i q x - 2*Real.sinh 2| < ε := by
  obtain ⟨δ,F,E,htower⟩ := exists_surgery_with_fixed_and_moving_observers P g
  refine ⟨δ,F,E,?_⟩
  intro K hK slices ht hne
  obtain ⟨L,hbuf,⟨level⟩,_,_⟩ := htower K hK slices ht hne
  have late : Tendsto (fun j => (slices j).time) atTop atTop := tendsto_atTop_mono (fun j => (ht j).le) tendsto_natCast_atTop_atTop
  exact ⟨L,hbuf,⟨level⟩,all_moving_tori_ball_volume_per_area L hbuf level late⟩

end RicciFlowStacksProject
end

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open GC.Endpoint GC.LongTime
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlowStacksProject
universe u
variable {Y : FiniteVolumeHyperbolicModel.{u}} (T : HyperbolicTruncation Y) (q : Fin T.count)
private local instance (Y : FiniteVolumeHyperbolicModel.{u}) : MeasurableSpace Y.Carrier := borel Y.Carrier
private local instance (Y : FiniteVolumeHyperbolicModel.{u}) : BorelSpace Y.Carrier := ⟨rfl⟩

/-- The full cusp sections with relative heights in the open interval (a,b). -/
def cuspDepthSlab (S a b : ℝ) : Set Y.Carrier :=
  T.cuspMap q '' {p : CuspHalfSpace | S+a < p.2.val 0 ∧ p.2.val 0 < S+b}

theorem cuspDepthSlab_mono (S : ℝ) {a a' b b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) :
    cuspDepthSlab T q S a' b' ⊆ cuspDepthSlab T q S a b := by
  apply image_mono
  intro x hx
  change S+a' < x.2.val 0 ∧ x.2.val 0 < S+b' at hx
  exact ⟨(by linarith : S+a ≤ S+a').trans_lt hx.1,hx.2.trans_le (by linarith)⟩

theorem measurableSet_cuspDepthSlab (S a b : ℝ) : MeasurableSet (cuspDepthSlab T q S a b) := by
  let _ : MeasurableSpace CuspHalfSpace := borel CuspHalfSpace
  let _ : BorelSpace CuspHalfSpace := ⟨rfl⟩
  apply (T.cuspMap_isClosedEmbedding q).measurableEmbedding.measurableSet_image.mpr
  have h := (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 1)).continuous.comp
    (continuous_subtype_val.comp (continuous_snd : Continuous (Prod.snd : CuspHalfSpace → _)))
  exact ((isOpen_lt continuous_const h).inter (isOpen_lt h continuous_const)).measurableSet

/-- The model mass of a depth strip, divided by the area of the middle
torus, is independent of the lattice and of the depth. -/
theorem cuspDepthSlab_volume (S a b : ℝ) (hS : 0 ≤ S+a) (hab : a ≤ b) :
    (riemannianVolumeMeasure ThreeModel Y.Carrier Y.metric (cuspDepthSlab T q S a b)).toReal =
      cuspSectionAreaAt T q S * (Real.exp (-a)-Real.exp (-b)) := by
  have hn := sub_nonneg.mpr (Real.exp_le_exp.mpr (show -(S+b) ≤ -(S+a) by linarith))
  rw [cuspDepthSlab,cusp_slab_volume T q hS (by linarith),ENNReal.toReal_mul,ENNReal.toReal_ofReal hn]
  simp only [neg_add,Real.exp_add,cuspSectionAreaAt]
  ring

/-- Each height in the strip lies within the smaller full slab supplied by
the cusp distance proof, so that its whole torus is inside the model ball. -/
theorem cuspDepthSlab_inside_ball {S r a b gap : ℝ} (x : Torus)
    (hin : T.cuspMap q '' {p : CuspHalfSpace | |p.2.val 0-S| < r-gap} ⊆
      riemannianBallOf Y.metric (cuspPointAt T q x S) r)
    (ha : -(r-gap) ≤ a) (hb : b ≤ r-gap) :
    cuspDepthSlab T q S a b ⊆ riemannianBallOf Y.metric (cuspPointAt T q x S) r := by
  apply Set.Subset.trans _ hin
  apply image_mono
  intro p hp
  change S+a<p.2.val 0 ∧ p.2.val 0<S+b at hp
  change |p.2.val 0-S|<r-gap
  exact abs_lt.mpr ⟨by linarith [hp.1],by linarith [hp.2]⟩

end RicciFlowStacksProject
end

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open GC.Endpoint GC.LongTime
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlowStacksProject
universe u
variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : GC.Interface.RawSurgery P g} {K : ℕ}
private local instance (P : OrientedThreeStage.{u}) : MeasurableSpace P.Carrier := borel P.Carrier
private local instance (P : OrientedThreeStage.{u}) : BorelSpace P.Carrier := ⟨rfl⟩
private local instance (Y : FiniteVolumeHyperbolicModel.{u}) : MeasurableSpace Y.Carrier := borel Y.Carrier
private local instance (Y : FiniteVolumeHyperbolicModel.{u}) : BorelSpace Y.Carrier := ⟨rfl⟩

/-- Converting the buffered volume comparison to finite real volumes
retains both density factors for an arbitrary measurable set in the buffer. -/
theorem full_buffer_real_image_volume (B : Ch12.BufferedPersistentCores F K)
    (i : Fin B.count) (t : ℝ) (ht : B.start ≤ t) (hc : B.accuracy t < 1)
    {A : Set (B.model i).Carrier} (hA : MeasurableSet A)
    (hsub : A ⊆ riemannianBallOf (B.model i).metric (B.model i).basepoint (2*(B.accuracy t)⁻¹)) :
    let ν := riemannianVolumeMeasure ThreeModel (B.model i).Carrier (B.model i).metric
    let μ := riemannianVolumeMeasure ThreeModel (postStage F.observation t).Carrier
      (rescaledStageMetric F.observation t (B.start_pos.trans_le ht))
    (ν A).toReal/coreDensityFactor (B.accuracy t) ≤ (μ (B.map i t ht '' A)).toReal ∧
      (μ (B.map i t ht '' A)).toReal ≤ Real.sqrt ((1+B.accuracy t)^3)*(ν A).toReal := by
  let c := B.accuracy t
  let g' := rescaledStageMetric F.observation t (B.start_pos.trans_le ht)
  let μ := riemannianVolumeMeasure ThreeModel (postStage F.observation t).Carrier g'
  let _ : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g'
  let ν := riemannianVolumeMeasure ThreeModel (B.model i).Carrier (B.model i).metric
  have hmfin : μ (B.map i t ht '' A) ≠ ⊤ := measure_ne_top _ _
  have hnfin : ν A ≠ ⊤ := ne_top_of_le_ne_top (B.model i).finite_volume.ne (measure_mono (subset_univ _))
  have hp : 0 < coreDensityFactor c := Real.sqrt_pos.mpr (pow_pos (inv_pos.mpr (sub_pos.mpr hc)) _)
  obtain ⟨hl,hu⟩ := full_buffer_volume_comparison B i t ht hc hA hsub
  constructor
  · apply (div_le_iff₀ hp).mpr
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmfin) hl
    change (ν A).toReal ≤ (ENNReal.ofReal (coreDensityFactor c)*μ (B.map i t ht '' A)).toReal at h
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hp.le,mul_comm] using h
  · have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hnfin) hu
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] using h

/-- Angular travel along a horotorus has an exponentially small cost deep in the cusp. -/
theorem cusp_horizontal_error_tendsto {ι : Type*} {l : Filter ι} {s : ι → ℝ}
    (deep : Tendsto s l atTop) (D : ℝ) : Tendsto (fun j => Real.exp (-(s j)/2)*D) l (𝓝 0) := by
  have hhalf : Tendsto (fun j => s j/2) l atTop := by
    apply tendsto_atTop.mpr
    intro v
    filter_upwards [tendsto_atTop.mp deep (2*v)] with j hj
    linarith
  simpa only [neg_div,Function.comp_def,zero_mul] using
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hhalf)).mul_const D

/-- The slice volume of the image of a full height strip. The comparison
applies on all sufficiently late buffered charts accommodating the strip. -/
def observedCuspSlabVolume (C : PersistentHyperbolicCores F K) (i : Fin C.count)
    (T : HyperbolicTruncation (C.model i)) (q : Fin T.count) (t : ℝ) (ht : C.start ≤ t)
    (S a b : ℝ) : ℝ :=
  (riemannianVolumeMeasure ThreeModel (postStage F.observation t).Carrier
    (rescaledStageMetric F.observation t (C.start_pos.trans_le ht))
    (C.map i t ht '' cuspDepthSlab T q S a b)).toReal

/-- Moving strips, with both endpoints allowed to vary, retain the model
exponential density after division by the reference middle-torus area. -/
theorem persistent_cusp_slab_per_model_area (C : PersistentHyperbolicCores F K)
    (buffered : ∃ B : Ch12.BufferedPersistentCores F K, B.toCores = C)
    (i : Fin C.count) (T : HyperbolicTruncation (C.model i)) (q : Fin T.count)
    {ι : Type*} {l : Filter ι} (t s : ι → ℝ) (θ : ι → Torus) (ht : ∀ j, C.start ≤ t j)
    (late : Tendsto t l atTop) (deep : Tendsto s l atTop)
    (hz : ∀ᶠ j in l, cuspPointAt T q (θ j) (s j) ∈ (C.ballOpen_BD i (t j)).carrier)
    (a b : ι → ℝ) {A B' : ℝ} (hAB : A < B') (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B')) :
    Tendsto (fun j => observedCuspSlabVolume C i T q (t j) (ht j) (s j) (a j) (b j) / cuspSectionAreaAt T q (s j))
      l (𝓝 (Real.exp (-A)-Real.exp (-B'))) := by
  obtain ⟨B,rfl⟩ := buffered
  let C := B.toCores
  let post (j : ι) : Ioi (0:ℝ) := ⟨t j,C.start_pos.trans_le (ht j)⟩
  have ht' := tendsto_Ioi_atTop.mpr (show Tendsto (fun j => (post j:ℝ)) l atTop from late)
  let c (j : ι) := B.accuracy (t j)
  have hc : Tendsto c l (𝓝 0) := (persistent_accuracy_tendsto_zero C).comp ht'
  have hN := (advertised_radius_tendsto_atTop C).comp ht'
  have hf : Tendsto (fun j => coreDensityFactor (c j)) l (𝓝 1) := by
    simpa only [coreDensityFactor,sub_zero,inv_one,one_pow,Real.sqrt_one] using
      ((((tendsto_const_nhds (x:=(1:ℝ))).sub hc).inv₀ (by norm_num)).pow 3).sqrt
  have hf' : Tendsto (fun j => Real.sqrt ((1+c j)^3)) l (𝓝 1) := by
    simpa only [add_zero,one_pow,Real.sqrt_one] using (((tendsto_const_nhds (x:=(1:ℝ))).add hc).pow 3).sqrt
  let E (j : ι) := Real.exp (-(a j))-Real.exp (-(b j))
  have hE : Tendsto E l (𝓝 (Real.exp (-A)-Real.exp (-B'))) :=
    (Real.continuous_exp.continuousAt.tendsto.comp ha.neg).sub (Real.continuous_exp.continuousAt.tendsto.comp hb.neg)
  have low : Tendsto (fun j => E j/coreDensityFactor (c j)) l (𝓝 (Real.exp (-A)-Real.exp (-B'))) := by
    simpa only [Pi.div_def,div_one] using hE.div hf one_ne_zero
  have upper : Tendsto (fun j => Real.sqrt ((1+c j)^3)*E j) l (𝓝 (Real.exp (-A)-Real.exp (-B'))) := by
    simpa only [Pi.mul_def,one_mul] using hf'.mul hE
  obtain ⟨D,_,hslabs⟩ := cusp_ball_slab_bounds T q
  let K' := |A|+|B'|+3
  have hK : 0 < K' := by dsimp [K'];positivity
  have hKA : -(K'-1)<A := by dsimp [K'];linarith [neg_abs_le A,abs_nonneg B']
  have hKB : B'<K'-1 := by dsimp [K'];linarith [le_abs_self B',abs_nonneg A]
  have hgap := cusp_horizontal_error_tendsto deep D
  let V j := observedCuspSlabVolume C i T q (t j) (ht j) (s j) (a j) (b j)/cuspSectionAreaAt T q (s j)
  have comparisons : ∀ᶠ j in l, E j/coreDensityFactor (c j) ≤ V j ∧ V j ≤ Real.sqrt ((1+c j)^3)*E j := by
    filter_upwards [hz,tendsto_atTop.mp hN K',tendsto_atTop.mp deep (K'+2),hc.eventually_lt_const zero_lt_one,
      ha.eventually_lt hb hAB,ha.eventually_const_lt hKA,hb.eventually_lt_const hKB,hgap.eventually_lt_const zero_lt_one]
      with j hj hn hsj hcj hab haj hbj hdj
    let A' : Set (B.model i).Carrier := cuspDepthSlab T q (s j) (a j) (b j)
    let z : (B.model i).Carrier := cuspPointAt T q (θ j) (s j)
    have inball : A' ⊆ riemannianBallOf (B.model i).metric z K' :=
      cuspDepthSlab_inside_ball T q (θ j) (a:=a j) (b:=b j) (hslabs _ hK (by linarith : 2 ≤ s j-K')).1 (by linarith) (by linarith)
    have room := Ch12.closedBall_subset_buffer_S40 B i (t j) (ht j) z hj hn
    have hsub : A' ⊆ riemannianBallOf (B.model i).metric (B.model i).basepoint (2*(c j)⁻¹) :=
      fun x hx => room ((show riemannianEDistOf (B.model i).metric z x < _ from inball hx).le)
    obtain ⟨hl,hu⟩ := full_buffer_real_image_volume B i (t j) (ht j) hcj (measurableSet_cuspDepthSlab T q _ _ _) hsub
    let weight := cuspSectionAreaAt T q (s j)
    have hw : 0 < weight := cuspSectionAreaAt_pos _ _ _
    have hm : (riemannianVolumeMeasure ThreeModel (B.model i).Carrier (B.model i).metric A').toReal / weight = E j := by
      have hmodel : (riemannianVolumeMeasure ThreeModel (B.model i).Carrier (B.model i).metric A').toReal = weight*E j :=
        cuspDepthSlab_volume T q (s j) (a j) (b j) (by linarith) hab.le
      rw [hmodel]
      exact mul_div_cancel_left₀ _ hw.ne'
    have hl' := div_le_div_of_nonneg_right hl hw.le
    have hu' := div_le_div_of_nonneg_right hu hw.le
    change (riemannianVolumeMeasure ThreeModel _ _ A').toReal/coreDensityFactor (c j)/weight ≤ V j at hl'
    change V j ≤ Real.sqrt ((1+c j)^3)*(riemannianVolumeMeasure ThreeModel _ _ A').toReal/weight at hu'
    rw [div_right_comm,hm] at hl'
    rw [mul_div_assoc,hm] at hu'
    exact ⟨hl',hu'⟩
  exact low.squeeze' upper (comparisons.mono fun _ h => h.1) (comparisons.mono fun _ h => h.2)

end RicciFlowStacksProject
end

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open GC.Endpoint GC.LongTime
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlowStacksProject
universe u
variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : GC.Interface.RawSurgery P g} {K : ℕ}
private local instance (P : OrientedThreeStage.{u}) : MeasurableSpace P.Carrier := borel P.Carrier
private local instance (P : OrientedThreeStage.{u}) : BorelSpace P.Carrier := ⟨rfl⟩

/-- Slice volume actually lying both in the ambient open ball centered at the observed
torus point and in the transported open strip of relative heights (a,b). -/
def observedCuspWindowVolume (C : PersistentHyperbolicCores F K) (i : Fin C.count)
    (T : HyperbolicTruncation (C.model i)) (q : Fin T.count) (t : ℝ) (ht : C.start ≤ t)
    (θ : Torus) (S r a b : ℝ) : ℝ :=
  let b' := rescaledStageMetric F.observation t (C.start_pos.trans_le ht)
  let p := C.map i t ht (cuspPointAt T q θ S)
  (riemannianVolumeMeasure ThreeModel (postStage F.observation t).Carrier b'
    (riemannianBallOf b' p r ∩ C.map i t ht '' cuspDepthSlab T q S a b)).toReal

/-- The true observed ball has the exponential relative-height density,
including intervals touching its limiting endpoints. The lower comparison
fills a slightly shorter strip and the upper comparison measures the whole strip. -/
theorem observed_cusp_window_per_model_area (C : PersistentHyperbolicCores F K)
    (buffered : ∃ B : Ch12.BufferedPersistentCores F K, B.toCores = C)
    (i : Fin C.count) (T : HyperbolicTruncation (C.model i)) (q : Fin T.count)
    {ι : Type*} {l : Filter ι} (t s : ι → ℝ) (θ : ι → Torus) (ht : ∀ j, C.start ≤ t j)
    (late : Tendsto t l atTop) (deep : Tendsto s l atTop)
    (hz : ∀ᶠ j in l, cuspPointAt T q (θ j) (s j) ∈ (C.ballOpen_BD i (t j)).carrier)
    (r : ι → ℝ) {R a b : ℝ} (hR : 0 < R) (hr : Tendsto r l (𝓝 R)) (ha : -R ≤ a) (hab : a < b) (hb : b ≤ R) :
    Tendsto (fun j => observedCuspWindowVolume C i T q (t j) (ht j) (θ j) (s j) (r j) a b /
      cuspSectionAreaAt T q (s j)) l (𝓝 (Real.exp (-a)-Real.exp (-b))) := by
  obtain ⟨B,rfl⟩ := buffered
  let C := B.toCores
  let post (j : ι) : Ioi (0:ℝ) := ⟨t j,C.start_pos.trans_le (ht j)⟩
  have ht' := tendsto_Ioi_atTop.mpr (show Tendsto (fun j => (post j:ℝ)) l atTop from late)
  let c (j : ι) := B.accuracy (t j)
  let v (j : ι) := Real.sqrt (1+c j)+c j
  let d (j : ι) := r j/v j
  have hc : Tendsto c l (𝓝 0) := (persistent_accuracy_tendsto_zero C).comp ht'
  have hN := (advertised_radius_tendsto_atTop C).comp ht'
  have hv : Tendsto v l (𝓝 1) := by
    simpa only [v,add_zero,Real.sqrt_one] using ((tendsto_const_nhds (x:=(1:ℝ))).add hc).sqrt.add hc
  have hd : Tendsto d l (𝓝 R) := by simpa only [d,Pi.div_def,div_one] using hr.div hv one_ne_zero
  obtain ⟨D,_,slabs⟩ := cusp_ball_slab_bounds T q
  let gap j := Real.exp (-(s j)/2)*D
  let w j := d j-gap j
  let a' j := max a (-(w j))
  let b' j := min b (w j)
  have hgap : Tendsto gap l (𝓝 0) := cusp_horizontal_error_tendsto deep D
  have hw : Tendsto w l (𝓝 R) := by simpa only [w,sub_zero] using hd.sub hgap
  have ha' : Tendsto a' l (𝓝 a) := by simpa only [a',max_eq_left ha] using (tendsto_const_nhds (x:=a)).max hw.neg
  have hb' : Tendsto b' l (𝓝 b) := by simpa only [b',min_eq_left hb] using (tendsto_const_nhds (x:=b)).min hw
  have lower := persistent_cusp_slab_per_model_area C ⟨B,rfl⟩ i T q t s θ ht late deep hz a' b' hab ha' hb'
  have upper := persistent_cusp_slab_per_model_area C ⟨B,rfl⟩ i T q t s θ ht late deep hz
    (fun _ => a) (fun _ => b) hab tendsto_const_nhds tendsto_const_nhds
  apply lower.squeeze' upper
  · filter_upwards [hz,hd.eventually_const_lt hR,hd.eventually_lt_const (by linarith : R<R+1),
      tendsto_atTop.mp hN (R+1),tendsto_atTop.mp deep (R+3)] with j hzj hd0 hdR hn hsj
    let b'j := rescaledStageMetric F.observation (t j) (C.start_pos.trans_le (ht j))
    let μ := riemannianVolumeMeasure ThreeModel (postStage F.observation (t j)).Carrier b'j
    let _ : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace b'j
    let z : (B.model i).Carrier := cuspPointAt T q (θ j) (s j)
    let Φ := B.map i (t j) (ht j)
    let inner : Set (B.model i).Carrier := cuspDepthSlab T q (s j) (a' j) (b' j)
    let outer : Set (B.model i).Carrier := cuspDepthSlab T q (s j) a b
    have hslab : inner ⊆ riemannianBallOf (B.model i).metric z (d j) :=
      cuspDepthSlab_inside_ball T q (θ j) (a:=a' j) (b:=b' j) (slabs _ hd0 (by linarith : 2 ≤ s j-d j)).1
        (le_max_right _ _) (min_le_right _ _)
    have h1 : inner ⊆ outer := cuspDepthSlab_mono T q _ (le_max_left _ _) (min_le_left _ _)
    have hvpos : 0 < v j := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (B.accuracy_pos _ (ht j))
    have he : (Real.sqrt (1+B.accuracy (t j))+B.accuracy (t j))*d j = r j := mul_div_cancel₀ _ hvpos.ne'
    have h2 := buffered_inner_ball_image B i (t j) (ht j) z hzj hd0 hdR hn
    dsimp only at h2
    rw [he] at h2
    have subset : Φ '' inner ⊆ riemannianBallOf b'j (Φ z) (r j) ∩ Φ '' outer :=
      subset_inter ((image_mono hslab).trans h2) (image_mono h1)
    have vol := ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (μ:=μ) subset)
    exact div_le_div_of_nonneg_right vol (cuspSectionAreaAt_pos T q _).le
  · filter_upwards with j
    let b'j := rescaledStageMetric F.observation (t j) (C.start_pos.trans_le (ht j))
    let μ := riemannianVolumeMeasure ThreeModel (postStage F.observation (t j)).Carrier b'j
    let _ : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace b'j
    let z := cuspPointAt T q (θ j) (s j)
    let Φ := B.map i (t j) (ht j)
    let outer : Set (B.model i).Carrier := cuspDepthSlab T q (s j) a b
    have subset : riemannianBallOf b'j (Φ z) (r j) ∩ Φ '' outer ⊆ Φ '' outer := inter_subset_right
    have vol := ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (μ:=μ) subset)
    exact div_le_div_of_nonneg_right vol (cuspSectionAreaAt_pos T q _).le

/-- The volumes of actual subsets of the observed balls converge as
fractions of the total ball volume to the normalized exponential law. -/
theorem observed_cusp_window_fraction (C : PersistentHyperbolicCores F K)
    (buffered : ∃ B : Ch12.BufferedPersistentCores F K, B.toCores = C)
    (i : Fin C.count) (T : HyperbolicTruncation (C.model i)) (q : Fin T.count)
    {ι : Type*} {l : Filter ι} (t s : ι → ℝ) (θ : ι → Torus) (ht : ∀ j, C.start ≤ t j)
    (late : Tendsto t l atTop) (deep : Tendsto s l atTop)
    (hz : ∀ᶠ j in l, cuspPointAt T q (θ j) (s j) ∈ (C.ballOpen_BD i (t j)).carrier)
    (r : ι → ℝ) {R a b : ℝ} (hR : 0 < R) (hr : Tendsto r l (𝓝 R)) (ha : -R ≤ a) (hab : a < b) (hb : b ≤ R) :
    Tendsto (fun j => observedCuspWindowVolume C i T q (t j) (ht j) (θ j) (s j) (r j) a b /
      (ballVolume (rescaledStageMetric F.observation (t j) (C.start_pos.trans_le (ht j)))
        (C.map i (t j) (ht j) (cuspPointAt T q (θ j) (s j))) (r j)).toReal) l
      (𝓝 ((Real.exp (-a)-Real.exp (-b))/(2*Real.sinh R))) := by
  have hw := observed_cusp_window_per_model_area C buffered i T q t s θ ht late deep hz r hR hr ha hab hb
  have hball := persistent_cusp_ball_per_model_area C buffered i T q t s θ ht late deep hz r hR hr
  apply (hw.div hball (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr hR)).ne').congr'
  filter_upwards with j
  exact div_div_div_cancel_right₀ (cuspSectionAreaAt_pos T q (s j)).ne' _ _

end RicciFlowStacksProject
end

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry.Integral.Measure
open scoped ENNReal NNReal Topology

namespace RicciFlowStacksProject

/-- Normalize the restriction of a measure to a finite, positive-mass window.
The indicated marked point supplies a probability measure for empty windows. -/
def probabilityOn {X : Type*} [MeasurableSpace X] (μ : Measure X) (p : X) (W : Set X) :
    ProbabilityMeasure X :=
  if h : μ W ≠ 0 ∧ μ W ≠ ⊤ then
    ⟨(μ W)⁻¹ • μ.restrict W,⟨by
      rw [Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul,ENNReal.inv_mul_cancel h.1 h.2]⟩⟩
  else ⟨Measure.dirac p, inferInstance⟩

theorem probabilityOn_real_apply {X : Type*} [MeasurableSpace X] (μ : Measure X) (p : X) (W : Set X)
    (hn : μ W ≠ 0) (hf : μ W ≠ ⊤) {A : Set X} (hA : MeasurableSet A) :
    ((probabilityOn μ p W A : ℝ≥0) : ℝ) = (μ (W ∩ A)).toReal/(μ W).toReal := by
  have eqp : probabilityOn μ p W = (⟨(μ W)⁻¹ • μ.restrict W,⟨by
    rw [Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul,ENNReal.inv_mul_cancel hn hf]⟩⟩ : ProbabilityMeasure X) :=
    dite_eq_left (show μ W ≠ 0 ∧ μ W ≠ ⊤ from ⟨hn,hf⟩)
  rw [eqp]
  change (((μ W)⁻¹ • μ.restrict W) A).toReal = _
  rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hA,inter_comm,ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_inv_mul]

/-- The unnormalized exponential height measure dν(u) = exp(−u)du. -/
def cuspHeightMeasure : Measure ℝ :=
  (volume : Measure ℝ).withDensity fun u => ENNReal.ofReal (Real.exp (-u))

theorem cuspHeightMeasure_Ioo (a b : ℝ) :
    cuspHeightMeasure (Ioo a b) = ENNReal.ofReal (Real.exp (-a)-Real.exp (-b)) := by
  let ν := cuspHeightMeasure
  have tail (t : ℝ) : ν (Ioi t) = ENNReal.ofReal (Real.exp (-t)) :=
    (withDensity_apply _ measurableSet_Ioi).trans (lintegral_exp_neg_Ioi t)
  have closed : ν (Ici b) = ν (Ioi b) := by
    rw [show ν = (volume : Measure ℝ).withDensity (fun u => ENNReal.ofReal (Real.exp (-u))) from rfl,
      withDensity_apply _ measurableSet_Ici,withDensity_apply _ measurableSet_Ioi,restrict_Ioi_eq_restrict_Ici]
  rcases lt_or_ge a b with hab | hab
  · have sub : Ici b ⊆ Ioi a := fun x hx => hab.trans_le hx
    have eqs : Ioo a b = Ioi a \ Ici b := by ext x;simp
    have fin : ν (Ici b) ≠ ⊤ := by rw [closed,tail];exact ENNReal.ofReal_ne_top
    change ν _ = _
    rw [eqs,measure_sdiff sub measurableSet_Ici.nullMeasurableSet fin,closed,tail,tail,ENNReal.ofReal_sub _ (Real.exp_pos _).le]
  · rw [Ioo_eq_empty_of_le hab,measure_empty,ENNReal.ofReal_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr (neg_le_neg hab)))]

/-- The exponential height law on the limiting interval [−R,R], viewed as a
Borel probability on the real line. Its endpoints have zero measure. -/
def cuspIntervalLaw (R : ℝ) : ProbabilityMeasure ℝ :=
  probabilityOn cuspHeightMeasure 0 (Ioo (-R) R)

theorem cuspIntervalLaw_Ioo {R : ℝ} (hR : 0 < R) (a b : ℝ) :
    ((cuspIntervalLaw R (Ioo a b) : ℝ≥0) : ℝ) =
      (cuspHeightMeasure (Ioo (max (-R) a) (min R b))).toReal/(2*Real.sinh R) := by
  have eqm : cuspHeightMeasure (Ioo (-R) R) = ENNReal.ofReal (2*Real.sinh R) := by
    rw [cuspHeightMeasure_Ioo,neg_neg,Real.sinh_eq];congr 1;ring
  have hpos := mul_pos (by norm_num : (0:ℝ)<2) (Real.sinh_pos_iff.mpr hR)
  rw [cuspIntervalLaw,probabilityOn_real_apply _ _ _ (by rw [eqm];exact (ENNReal.ofReal_pos.mpr hpos).ne')
    (by rw [eqm];exact ENNReal.ofReal_ne_top) measurableSet_Ioo,Ioo_inter_Ioo,eqm,ENNReal.toReal_ofReal hpos.le]

theorem cuspIntervalLaw_inner_window {R a b : ℝ} (hR : 0 < R) (ha : -R ≤ a) (hab : a ≤ b) (hb : b ≤ R) :
    ((cuspIntervalLaw R (Ioo a b) : ℝ≥0) : ℝ) = (Real.exp (-a)-Real.exp (-b))/(2*Real.sinh R) := by
  rw [cuspIntervalLaw_Ioo hR,max_eq_right ha,min_eq_right hb,cuspHeightMeasure_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hab)))]

theorem cuspIntervalLaw_inward_half {R : ℝ} (hR : 0 < R) :
    ((cuspIntervalLaw R (Ioo (-R) 0) : ℝ≥0) : ℝ) = Real.exp R/(1+Real.exp R) := by
  rw [cuspIntervalLaw_inner_window hR le_rfl (neg_nonpos.mpr hR.le) hR.le,neg_neg,neg_zero,Real.exp_zero]
  apply (div_eq_div_iff (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr hR)).ne' (by positivity)).mpr
  rw [Real.sinh_eq,Real.exp_neg]
  field_simp
  ring

/-- The point that divides the limiting volume in half is shifted toward the core. -/
theorem cuspIntervalLaw_median {R : ℝ} (hR : 0 < R) :
    let m := -Real.log (Real.cosh R);
    -R < m ∧ m < 0 ∧ ((cuspIntervalLaw R (Ioo (-R) m) : ℝ≥0) : ℝ) = 1/2 := by
  have hp := Real.cosh_pos R
  have hs := Real.sinh_pos_iff.mpr hR
  have ex : Real.exp R = Real.cosh R+Real.sinh R := by rw [Real.cosh_eq,Real.sinh_eq];ring
  have hl := (Real.log_lt_iff_lt_exp hp).mpr (show Real.cosh R < Real.exp R by linarith)
  have hu := Real.log_pos (Real.one_lt_cosh.mpr hR.ne')
  dsimp only
  refine ⟨by linarith,by linarith,?_⟩
  rw [cuspIntervalLaw_inner_window hR le_rfl (by linarith) (by linarith),neg_neg,neg_neg,Real.exp_log hp]
  apply (div_eq_div_iff (mul_pos (by norm_num) hs).ne' (by norm_num : (2:ℝ)≠0)).mpr
  linarith

/-- Checking all open intervals is enough for weak convergence of real-valued probability
measures. This uses the π-system version of the Portmanteau theorem. -/
theorem weak_height_law_of_intervals {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (μ : ι → ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ)
    (h : ∀ a b : ℝ, Tendsto (fun j => ((μ j (Ioo a b) : ℝ≥0) : ℝ)) l (𝓝 ((ν (Ioo a b) : ℝ≥0) : ℝ))) :
    Tendsto μ l (𝓝 ν) := by
  let S : Set (Set ℝ) := {s | ∃ a b : ℝ, s = Ioo a b}
  have pi : IsPiSystem S := by
    rintro _ ⟨a,b,rfl⟩ _ ⟨c,d,rfl⟩ _
    exact ⟨max a c,min b d,Ioo_inter_Ioo⟩
  apply pi.tendsto_probabilityMeasure_of_tendsto_of_mem
  · rintro _ ⟨a,b,rfl⟩;exact measurableSet_Ioo
  · intro U hu x hx
    obtain ⟨a,b,hx',hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hu.mem_nhds hx)
    exact ⟨Ioo a b,⟨a,b,rfl⟩,Ioo_mem_nhds hx'.1 hx'.2,hs⟩
  · rintro _ ⟨a,b,rfl⟩
    exact NNReal.tendsto_coe.mp (h a b)

end RicciFlowStacksProject
end

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open GC.Endpoint GC.LongTime
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlowStacksProject
universe u
variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : GC.Interface.RawSurgery P g} {K : ℕ}
private local instance (P : OrientedThreeStage.{u}) : MeasurableSpace P.Carrier := borel P.Carrier
private local instance (P : OrientedThreeStage.{u}) : BorelSpace P.Carrier := ⟨rfl⟩
private local instance (Y : FiniteVolumeHyperbolicModel.{u}) : MeasurableSpace Y.Carrier := borel Y.Carrier
private local instance (Y : FiniteVolumeHyperbolicModel.{u}) : BorelSpace Y.Carrier := ⟨rfl⟩
private local instance : MeasurableSpace CuspHalfSpace := borel CuspHalfSpace
private local instance : BorelSpace CuspHalfSpace := ⟨rfl⟩

/-- Read relative height in the model cusp by inverting its closed embedding;
use zero off the cusp. -/
def cuspRelativeHeight {Y : FiniteVolumeHyperbolicModel.{u}} (T : HyperbolicTruncation Y)
    (q : Fin T.count) (S : ℝ) : Y.Carrier → ℝ :=
  Function.extend (T.cuspMap q) (fun p : CuspHalfSpace => p.2.val 0-S) (fun _ => 0)

/-- Transfer the actual height coordinate by inverting the embedded comparison
chart. Its off-chart value is zero. Late balls are entirely inside the chart. -/
def observedCuspHeight (C : PersistentHyperbolicCores F K) (i : Fin C.count)
    (T : HyperbolicTruncation (C.model i)) (q : Fin T.count) (t : ℝ) (ht : C.start ≤ t) (S : ℝ) :
    (postStage F.observation t).Carrier → ℝ :=
  Function.extend (fun y : C.domain i t => C.map i t ht y)
    (fun y : C.domain i t => cuspRelativeHeight T q S y) (fun _ => 0)

theorem observedCuspHeight_on_chart (C : PersistentHyperbolicCores F K) (i : Fin C.count)
    (T : HyperbolicTruncation (C.model i)) (q : Fin T.count) (t : ℝ) (ht : C.start ≤ t) (S : ℝ)
    (v : CuspHalfSpace) (hv : T.cuspMap q v ∈ C.domain i t) :
    observedCuspHeight C i T q t ht S (C.map i t ht (T.cuspMap q v)) = v.2.val 0-S := by
  let f := fun y : C.domain i t => C.map i t ht y
  change Function.extend f _ _ (f ⟨T.cuspMap q v,hv⟩) = _
  rw [(C.embedding i t ht).isEmbedding.injective.extend_apply]
  exact (T.cuspEmbedding q).isEmbedding.injective.extend_apply _ _ v

theorem observedCuspHeight_measurable (C : PersistentHyperbolicCores F K)
    (buffered : ∃ B : Ch12.BufferedPersistentCores F K, B.toCores = C) (i : Fin C.count)
    (T : HyperbolicTruncation (C.model i)) (q : Fin T.count) (t : ℝ) (ht : C.start ≤ t) (S : ℝ) :
    Measurable (observedCuspHeight C i T q t ht S) := by
  obtain ⟨B,rfl⟩ := buffered
  let U := B.domain i t
  let _ : MeasurableSpace (B.model i).Carrier := borel _
  let _ : BorelSpace (B.model i).Carrier := ⟨rfl⟩
  let _ : MeasurableSpace U := borel U
  let _ : BorelSpace U := ⟨rfl⟩
  obtain ⟨hf,hin⟩ := Ch12.bufferedMap_localDiffeo_S35 B i t ht
  have cont : Continuous (fun v : CuspHalfSpace => v.2.val 0-S) :=
    ((EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 1)).continuous.comp (continuous_subtype_val.comp continuous_snd)).sub continuous_const
  have hcoords : Measurable (fun v : CuspHalfSpace => v.2.val 0-S) := cont.borel_measurable
  have hbase : Measurable (cuspRelativeHeight T q S) := (T.cuspMap_isClosedEmbedding q).measurableEmbedding.measurable_extend hcoords measurable_const
  exact (hf.isLocalHomeomorph.isOpenEmbedding_of_injective hin).measurableEmbedding.measurable_extend
    (hbase.comp (continuous_subtype_val : Continuous (Subtype.val : U → (B.model i).Carrier)).borel_measurable) measurable_const

/-- For every bounded height window the selected chart eventually contains all
its model tori, uniformly around their angular directions. -/
theorem persistent_window_inside_chart (C : PersistentHyperbolicCores F K)
    (buffered : ∃ B : Ch12.BufferedPersistentCores F K, B.toCores = C)
    (i : Fin C.count) (T : HyperbolicTruncation (C.model i)) (q : Fin T.count)
    {ι : Type*} {l : Filter ι} (t s : ι → ℝ) (θ : ι → Torus) (ht : ∀ j, C.start ≤ t j)
    (late : Tendsto t l atTop) (deep : Tendsto s l atTop)
    (hz : ∀ᶠ j in l, cuspPointAt T q (θ j) (s j) ∈ (C.ballOpen_BD i (t j)).carrier)
    {R : ℝ} (hR : 0 < R) :
    ∀ᶠ j in l, cuspDepthSlab T q (s j) (-R) R ⊆ (C.domain i (t j) : Set (C.model i).Carrier) := by
  obtain ⟨B,rfl⟩ := buffered
  let post (j : ι) : Ioi (0:ℝ) := ⟨t j,B.start_pos.trans_le (ht j)⟩
  have ht' := tendsto_Ioi_atTop.mpr (show Tendsto (fun j => (post j:ℝ)) l atTop from late)
  have hn := (advertised_radius_tendsto_atTop B.toCores).comp ht'
  obtain ⟨D,_,slabs⟩ := cusp_ball_slab_bounds T q
  have gap := cusp_horizontal_error_tendsto deep D
  filter_upwards [hz,tendsto_atTop.mp hn (R+1),tendsto_atTop.mp deep (R+3),gap.eventually_lt_const zero_lt_one] with j hj hnj hsj hgap
  let z : (B.model i).Carrier := cuspPointAt T q (θ j) (s j)
  have subset := cuspDepthSlab_inside_ball T q (θ j) (a:=-R) (b:=R)
    (slabs _ (by linarith : 0 < R+1) (by linarith : 2 ≤ s j-(R+1))).1 (by linarith) (by linarith)
  have room := Ch12.closedBall_subset_buffer_S40 B i (t j) (ht j) z hj hnj
  intro x hx
  exact B.buffer_domain i (t j) (ht j) (room ((show riemannianEDistOf (B.model i).metric z x < _ from subset hx).le))

theorem measurableSet_transported_cuspDepthSlab (C : PersistentHyperbolicCores F K)
    (buffered : ∃ B : Ch12.BufferedPersistentCores F K, B.toCores = C) (i : Fin C.count)
    (T : HyperbolicTruncation (C.model i)) (q : Fin T.count) (t : ℝ) (ht : C.start ≤ t) (S a b : ℝ)
    (inside : cuspDepthSlab T q S a b ⊆ (C.domain i t : Set (C.model i).Carrier)) :
    MeasurableSet (C.map i t ht '' cuspDepthSlab T q S a b) := by
  obtain ⟨B,rfl⟩ := buffered
  let U := B.domain i t
  let _ : MeasurableSpace (B.model i).Carrier := borel _
  let _ : BorelSpace (B.model i).Carrier := ⟨rfl⟩
  let _ : MeasurableSpace U := borel U
  let _ : BorelSpace U := ⟨rfl⟩
  let f := fun y : U => B.map i t ht y
  let A := cuspDepthSlab T q S a b
  have meas : MeasurableSet ((Subtype.val : U → _) ⁻¹' A) := (continuous_subtype_val : Continuous (Subtype.val : U → (B.model i).Carrier)).borel_measurable (measurableSet_cuspDepthSlab T q S a b)
  have he : B.map i t ht '' A = f '' ((Subtype.val : U → _) ⁻¹' A) := by
    ext y
    constructor
    · rintro ⟨v,hv,rfl⟩; exact ⟨⟨v,inside hv⟩,hv,rfl⟩
    · rintro ⟨v,hv,rfl⟩; exact ⟨v.val,hv,rfl⟩
  obtain ⟨hs,hi⟩ := Ch12.bufferedMap_localDiffeo_S35 B i t ht
  change MeasurableSet (B.map i t ht '' A)
  rw [he]
  exact (hs.isLocalHomeomorph.isOpenEmbedding_of_injective hi).measurableEmbedding.measurableSet_image.mpr meas

/-- Cutting the entire central chart strip by an actual-height reading picks
out precisely the clipped open interval in the model coordinates. -/
theorem observedCuspHeight_cut_window (C : PersistentHyperbolicCores F K) (i : Fin C.count)
    (T : HyperbolicTruncation (C.model i)) (q : Fin T.count) (t : ℝ) (ht : C.start ≤ t) (S R a b : ℝ)
    (room : cuspDepthSlab T q S (-R) R ⊆ (C.domain i t : Set (C.model i).Carrier)) :
    let Φ := C.map i t ht
    Φ '' cuspDepthSlab T q S (-R) R ∩ observedCuspHeight C i T q t ht S ⁻¹' Ioo a b =
      Φ '' cuspDepthSlab T q S (max (-R) a) (min R b) := by
  dsimp only
  ext y
  constructor
  · rintro ⟨⟨z,⟨v,hv,rfl⟩,rfl⟩,hv'⟩
    change S+(-R)<v.2.val 0 ∧ v.2.val 0 < S+R at hv
    have hd := room (show T.cuspMap q v ∈ cuspDepthSlab T q S (-R) R from ⟨v,hv,rfl⟩)
    change observedCuspHeight C i T q t ht S _ ∈ Ioo a b at hv'
    rw [observedCuspHeight_on_chart C i T q t ht S v hd] at hv'
    refine ⟨T.cuspMap q v,⟨v,?_,rfl⟩,rfl⟩
    change S+max (-R) a < v.2.val 0 ∧ v.2.val 0 < S+min R b
    constructor
    · exact (lt_sub_iff_add_lt'.mp (max_lt (by linarith [hv.1]) hv'.1))
    · exact (sub_lt_iff_lt_add'.mp (lt_min (by linarith [hv.2]) hv'.2))
  · rintro ⟨z,⟨v,hv,rfl⟩,rfl⟩
    change S+max (-R) a < v.2.val 0 ∧ v.2.val 0 < S+min R b at hv
    have hl : max (-R) a < v.2.val 0-S := by linarith [hv.1]
    have hu : v.2.val 0-S < min R b := by linarith [hv.2]
    have hm : T.cuspMap q v ∈ cuspDepthSlab T q S (-R) R := by
      exact ⟨v,⟨by linarith [(max_lt_iff.mp hl).1],by linarith [(lt_min_iff.mp hu).1]⟩,rfl⟩
    refine ⟨⟨T.cuspMap q v,hm,rfl⟩,?_⟩
    change observedCuspHeight C i T q t ht S _ ∈ Ioo a b
    rw [observedCuspHeight_on_chart C i T q t ht S v (room hm)]
    exact ⟨(max_lt_iff.mp hl).2,(lt_min_iff.mp hu).2⟩

end RicciFlowStacksProject
end

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open GC.Endpoint GC.LongTime
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlowStacksProject
universe u
variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : GC.Interface.RawSurgery P g} {K : ℕ}

/-- Eventually the whole observed closed ball has honest cusp coordinates
in a single bounded-height strip of the embedded comparison chart. Thus the
probability calculation can evaluate height even at the farthest points. -/
theorem observed_closed_ball_has_cusp_height (C : PersistentHyperbolicCores F K)
    (buffered : ∃ B : Ch12.BufferedPersistentCores F K, B.toCores = C)
    (i : Fin C.count) (T : HyperbolicTruncation (C.model i)) (q : Fin T.count)
    {ι : Type*} {l : Filter ι} (t s : ι → ℝ) (θ : ι → Torus) (ht : ∀ j, C.start ≤ t j)
    (late : Tendsto t l atTop) (deep : Tendsto s l atTop)
    (hz : ∀ᶠ j in l, cuspPointAt T q (θ j) (s j) ∈ (C.ballOpen_BD i (t j)).carrier)
    (r : ι → ℝ) {R : ℝ} (hR : 0 < R) (hr : Tendsto r l (𝓝 R)) :
    ∀ᶠ j in l,
      let b := rescaledStageMetric F.observation (t j) (C.start_pos.trans_le (ht j))
      let Φ := C.map i (t j) (ht j)
      let p := Φ (cuspPointAt T q (θ j) (s j))
      ∀ x ∈ riemannianClosedBallOf b p (r j), ∃ v : CuspHalfSpace,
        |v.2.val 0-s j| < R+2 ∧ T.cuspMap q v ∈ C.domain i (t j) ∧
          x = Φ (T.cuspMap q v) ∧ observedCuspHeight C i T q (t j) (ht j) (s j) x = v.2.val 0-s j := by
  have hlarge : 0 < R+2 := by linarith
  have room := persistent_window_inside_chart C buffered i T q t s θ ht late deep hz hlarge
  obtain ⟨B,rfl⟩ := buffered
  let post (j : ι) : Ioi (0:ℝ) := ⟨t j,B.start_pos.trans_le (ht j)⟩
  have ht' := tendsto_Ioi_atTop.mpr (show Tendsto (fun j => (post j:ℝ)) l atTop from late)
  have hn := (advertised_radius_tendsto_atTop B.toCores).comp ht'
  let c j := B.accuracy (t j)
  have hc : Tendsto c l (𝓝 0) := (persistent_accuracy_tendsto_zero B.toCores).comp ht'
  have hmargin : Tendsto (fun j => (R+1)*Real.sqrt (1-c j)) l (𝓝 (R+1)) := by
    simpa only [sub_zero,Real.sqrt_one,mul_one] using (((tendsto_const_nhds (x:=(1:ℝ))).sub hc).sqrt.const_mul (R+1))
  obtain ⟨_,_,slabs⟩ := cusp_ball_slab_bounds T q
  filter_upwards [room,hz,hc.eventually_lt_const zero_lt_one,tendsto_atTop.mp hn (R+1),
    tendsto_atTop.mp deep (R+4),hr.eventually_lt hmargin (by linarith : R<R+1)] with j hj hzj hcj hnj hsj hrj
  let z : (B.model i).Carrier := cuspPointAt T q (θ j) (s j)
  let b := rescaledStageMetric F.observation (t j) (B.start_pos.trans_le (ht j))
  let Φ := B.map i (t j) (ht j)
  dsimp only
  intro x hx
  have half := Ch12.bufferedMap_ball_subset_image_S40 B i (t j) (ht j) z hzj (by linarith : 0<R+1) hnj hcj
  have hp : 0 < (R+1)*Real.sqrt (1-c j) := mul_pos (by linarith) (Real.sqrt_pos.mpr (sub_pos.mpr hcj))
  obtain ⟨y,hy,rfl⟩ := half (show x ∈ riemannianBallOf b (Φ z) ((R+1)*Real.sqrt (1-c j)) from
    (show riemannianEDistOf b (Φ z) x ≤ _ from hx).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hp).mpr hrj))
  have hupper : y ∈ riemannianBallOf (B.model i).metric z (R+2) := (show riemannianEDistOf (B.model i).metric z y ≤ _ from hy).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff hlarge).mpr (by linarith))
  obtain ⟨v,hv,rfl⟩ := (slabs (θ j) hlarge (by linarith : 2 ≤ s j-(R+2))).2 hupper
  change |v.2.val 0-s j| < R+2 at hv
  have hdom := hj (show T.cuspMap q v ∈ cuspDepthSlab T q (s j) (-(R+2)) (R+2) from
    ⟨v,⟨by linarith [(abs_lt.mp hv).1],by linarith [(abs_lt.mp hv).2]⟩,rfl⟩)
  exact ⟨v,hv,hdom,rfl,observedCuspHeight_on_chart _ i T q _ (ht j) _ v hdom⟩

end RicciFlowStacksProject
end

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open GC.Endpoint GC.LongTime
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlowStacksProject
universe u
variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : GC.Interface.RawSurgery P g} {K : ℕ}
private local instance (P : OrientedThreeStage.{u}) : MeasurableSpace P.Carrier := borel P.Carrier
private local instance (P : OrientedThreeStage.{u}) : BorelSpace P.Carrier := ⟨rfl⟩

/-- The uniform probability law obtained by normalizing Riemannian volume on a stage ball. -/
def stageBallProbability (P : OrientedThreeStage.{u}) (g : P.Metric) (p : P.Carrier) (r : ℝ) :
    ProbabilityMeasure P.Carrier :=
  probabilityOn (riemannianVolumeMeasure ThreeModel P.Carrier g) p (riemannianBallOf g p r)

theorem stageBallProbability_real_apply (P : OrientedThreeStage.{u}) (g : P.Metric) (p : P.Carrier)
    {r : ℝ} (hr : 0 < r) {A : Set P.Carrier} (hA : MeasurableSet A) :
    ((stageBallProbability P g p r A : ℝ≥0) : ℝ) =
      (riemannianVolumeMeasure ThreeModel P.Carrier g (riemannianBallOf g p r ∩ A)).toReal / (ballVolume g p r).toReal := by
  let μ := riemannianVolumeMeasure ThreeModel P.Carrier g
  let _ : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let _ : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  have hb : p ∈ riemannianBallOf g p r := by
    change riemannianEDistOf g p p < _
    rw [riemannianEDistOf_self];exact ENNReal.ofReal_pos.mpr hr
  exact probabilityOn_real_apply μ p _ (ne_of_gt ((isOpen_riemannianBallOf g p r).measure_pos μ ⟨p,hb⟩))
    (measure_ne_top μ _) hA

/-- The actual pushed-forward probability measure of relative height in a
three-dimensional observed ball. Its domain is the full ambient rescaled ball. -/
def observedCuspHeightLaw (C : PersistentHyperbolicCores F K) (i : Fin C.count)
    (T : HyperbolicTruncation (C.model i)) (q : Fin T.count) (t : ℝ) (ht : C.start ≤ t)
    (θ : Torus) (S r : ℝ) : ProbabilityMeasure ℝ :=
  let b := rescaledStageMetric F.observation t (C.start_pos.trans_le ht)
  let p := C.map i t ht (cuspPointAt T q θ S)
  (stageBallProbability _ b p r).map (observedCuspHeight C i T q t ht S)

/-- A window of probability tending to one makes the choice of height reading
off that window immaterial for weak convergence. -/
theorem probability_window_bounds {X : Type*} [MeasurableSpace X] (μ : ProbabilityMeasure X)
    (E : Set X) {W : Set X} (hW : MeasurableSet W) :
    ((μ (W ∩ E) : ℝ≥0) : ℝ) ≤ (μ E : ℝ≥0) ∧
      ((μ E : ℝ≥0) : ℝ) ≤ ((μ (W ∩ E) : ℝ≥0) : ℝ) + (1-((μ W : ℝ≥0) : ℝ)) := by
  let ν : Measure X := μ
  have hsub : E ⊆ (W ∩ E) ∪ Wᶜ := by
    intro x hx
    by_cases hw : x ∈ W
    · exact Or.inl ⟨hw,hx⟩
    · exact Or.inr hw
  have hl := measureReal_mono (μ:=ν) (inter_subset_right (s:=W) (t:=E))
  have hu := (measureReal_mono (μ:=ν) hsub).trans (measureReal_union_le (μ:=ν) _ _)
  rw [measureReal_compl hW] at hu
  simpa only [ν,ProbabilityMeasure.measureReal_eq_coe_coeFn,ProbabilityMeasure.coeFn_univ,
    NNReal.coe_one] using And.intro hl hu

theorem cuspDepthSlab_empty {Y : FiniteVolumeHyperbolicModel.{u}} (T : HyperbolicTruncation Y)
    (q : Fin T.count) (S : ℝ) {a b : ℝ} (hle : b ≤ a) : cuspDepthSlab T q S a b = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨v,hv,rfl⟩
  change S+a < v.2.val 0 ∧ v.2.val 0 < S+b at hv
  linarith [hv.1,hv.2]

/-- Probabilities of all chart strips inside the limiting interval. Empty
strips are allowed, so the formula includes clipped out-of-range observations. -/
theorem observed_cusp_strip_probability (C : PersistentHyperbolicCores F K)
    (buffered : ∃ B : Ch12.BufferedPersistentCores F K, B.toCores = C)
    (i : Fin C.count) (T : HyperbolicTruncation (C.model i)) (q : Fin T.count)
    {ι : Type*} {l : Filter ι} (t s : ι → ℝ) (θ : ι → Torus) (ht : ∀ j, C.start ≤ t j)
    (late : Tendsto t l atTop) (deep : Tendsto s l atTop)
    (hz : ∀ᶠ j in l, cuspPointAt T q (θ j) (s j) ∈ (C.ballOpen_BD i (t j)).carrier)
    (r : ι → ℝ) {R a b : ℝ} (hR : 0 < R) (hr : Tendsto r l (𝓝 R)) (ha : -R ≤ a) (hb : b ≤ R) :
    Tendsto (fun j => ((stageBallProbability _ (rescaledStageMetric F.observation (t j) (C.start_pos.trans_le (ht j)))
      (C.map i (t j) (ht j) (cuspPointAt T q (θ j) (s j))) (r j)
      (C.map i (t j) (ht j) '' cuspDepthSlab T q (s j) a b) : ℝ≥0) : ℝ)) l
      (𝓝 ((cuspHeightMeasure (Ioo a b)).toReal / (2*Real.sinh R))) := by
  by_cases hab : a<b
  · have h := observed_cusp_window_fraction C buffered i T q t s θ ht late deep hz r hR hr ha hab hb
    rw [cuspHeightMeasure_Ioo,ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hab.le)))]
    apply h.congr'
    filter_upwards [persistent_window_inside_chart C buffered i T q t s θ ht late deep hz hR,
      hr.eventually_const_lt hR] with j hroom hrj
    have sub := (cuspDepthSlab_mono T q (s j) ha hb).trans hroom
    have m := measurableSet_transported_cuspDepthSlab C buffered i T q (t j) (ht j) (s j) a b sub
    exact (stageBallProbability_real_apply _ _ _ hrj m).symm
  · have hle := le_of_not_gt hab
    simp only [cuspDepthSlab_empty T q _ hle,image_empty,ProbabilityMeasure.coeFn_empty,NNReal.coe_zero,
      Ioo_eq_empty_of_le hle,measure_empty,ENNReal.toReal_zero,zero_div]
    exact tendsto_const_nhds

/-- On every open test interval, the observed probability tends to the
corresponding mass of the exponential law, including intervals that cross an endpoint. -/
theorem observed_cusp_height_probability_interval (C : PersistentHyperbolicCores F K)
    (buffered : ∃ B : Ch12.BufferedPersistentCores F K, B.toCores = C)
    (i : Fin C.count) (T : HyperbolicTruncation (C.model i)) (q : Fin T.count)
    {ι : Type*} {l : Filter ι} (t s : ι → ℝ) (θ : ι → Torus)
    (ht : ∀ j, C.start ≤ t j) (late : Tendsto t l atTop) (deep : Tendsto s l atTop)
    (hz : ∀ᶠ j in l, cuspPointAt T q (θ j) (s j) ∈ (C.ballOpen_BD i (t j)).carrier)
    (r : ι → ℝ) {R : ℝ} (hR : 0 < R) (hr : Tendsto r l (𝓝 R)) :
    ∀ a b : ℝ, Tendsto (fun j => ((observedCuspHeightLaw C i T q (t j) (ht j) (θ j) (s j) (r j) (Ioo a b) : ℝ≥0) : ℝ))
      l (𝓝 ((cuspIntervalLaw R (Ioo a b) : ℝ≥0) : ℝ)) := by
  intro a b
  let A := max (-R) a
  let B := min R b
  let Φ j := C.map i (t j) (ht j)
  let ψ j := observedCuspHeight C i T q (t j) (ht j) (s j)
  let μ j := stageBallProbability _ (rescaledStageMetric F.observation (t j) (C.start_pos.trans_le (ht j)))
    (Φ j (cuspPointAt T q (θ j) (s j))) (r j)
  let W j := Φ j '' cuspDepthSlab T q (s j) (-R) R
  let V j := Φ j '' cuspDepthSlab T q (s j) A B
  let g j := ((μ j (V j) : ℝ≥0) : ℝ)
  let w j := ((μ j (W j) : ℝ≥0) : ℝ)
  let L := (cuspHeightMeasure (Ioo A B)).toReal/(2*Real.sinh R)
  have hg : Tendsto g l (𝓝 L) := observed_cusp_strip_probability C buffered i T q t s θ ht late deep hz r hR hr (le_max_left _ _) (min_le_left _ _)
  have hw : Tendsto w l (𝓝 1) := by
    have e := observed_cusp_strip_probability C buffered i T q t s θ ht late deep hz r hR hr (a:=-R) (b:=R) le_rfl le_rfl
    have pos := mul_pos (by norm_num : (0:ℝ)<2) (Real.sinh_pos_iff.mpr hR)
    have eqm : cuspHeightMeasure (Ioo (-R) R) = ENNReal.ofReal (2*Real.sinh R) := by
      rw [cuspHeightMeasure_Ioo,neg_neg,Real.sinh_eq];congr 1;ring
    rwa [eqm,ENNReal.toReal_ofReal pos.le,div_self pos.ne'] at e
  have upper : Tendsto (fun j => g j+(1-w j)) l (𝓝 L) := by
    simpa only [sub_self,add_zero] using hg.add ((tendsto_const_nhds (x:=(1:ℝ))).sub hw)
  let f j := ((observedCuspHeightLaw C i T q (t j) (ht j) (θ j) (s j) (r j) (Ioo a b) : ℝ≥0) : ℝ)
  have bounds : ∀ᶠ j in l, g j ≤ f j ∧ f j ≤ g j+(1-w j) := by
    filter_upwards [persistent_window_inside_chart C buffered i T q t s θ ht late deep hz hR] with j hroom
    have m := measurableSet_transported_cuspDepthSlab C buffered i T q (t j) (ht j) (s j) (-R) R hroom
    have hψ := observedCuspHeight_measurable C buffered i T q (t j) (ht j) (s j)
    have cut : W j ∩ ψ j ⁻¹' Ioo a b = V j := observedCuspHeight_cut_window C i T q (t j) (ht j) (s j) R a b hroom
    have h := probability_window_bounds (μ j) (ψ j ⁻¹' Ioo a b) m
    change ((μ j (W j ∩ ψ j ⁻¹' Ioo a b) : ℝ≥0):ℝ) ≤ (μ j (ψ j ⁻¹' Ioo a b) : ℝ≥0) ∧
      ((μ j (ψ j ⁻¹' Ioo a b) : ℝ≥0):ℝ) ≤ ((μ j (W j ∩ ψ j ⁻¹' Ioo a b) : ℝ≥0):ℝ)+(1-w j) at h
    rw [cut] at h
    have e : f j = ((μ j (ψ j ⁻¹' Ioo a b) : ℝ≥0) : ℝ) := congrArg ((↑) : ℝ≥0 → ℝ) ((μ j).map_apply_of_aemeasurable hψ.aemeasurable measurableSet_Ioo)
    rw [e]
    exact h
  rw [cuspIntervalLaw_Ioo hR]
  exact hg.squeeze' upper (bounds.mono fun _ h => h.1) (bounds.mono fun _ h => h.2)


/-- The relative-height pushforwards of normalized volume on the actual balls
converge weakly, in Mathlib's topology of probability measures, to the
truncated density exp(−u)/(2 sinh R) on [−R,R]. -/
theorem observed_cusp_height_law_weak (C : PersistentHyperbolicCores F K)
    (buffered : ∃ B : Ch12.BufferedPersistentCores F K, B.toCores = C)
    (i : Fin C.count) (T : HyperbolicTruncation (C.model i)) (q : Fin T.count)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] (t s : ι → ℝ) (θ : ι → Torus)
    (ht : ∀ j, C.start ≤ t j) (late : Tendsto t l atTop) (deep : Tendsto s l atTop)
    (hz : ∀ᶠ j in l, cuspPointAt T q (θ j) (s j) ∈ (C.ballOpen_BD i (t j)).carrier)
    (r : ι → ℝ) {R : ℝ} (hR : 0 < R) (hr : Tendsto r l (𝓝 R)) :
    Tendsto (fun j => observedCuspHeightLaw C i T q (t j) (ht j) (θ j) (s j) (r j)) l (𝓝 (cuspIntervalLaw R)) := by
  exact weak_height_law_of_intervals _ _ (observed_cusp_height_probability_interval C buffered i T q t s θ ht late deep hz r hR hr)

end RicciFlowStacksProject
end

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open GC.Endpoint GC.LongTime
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlowStacksProject
universe u
variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : GC.Interface.RawSurgery P g} {K : ℕ}
variable {slices : ℕ → RegularSlice F.observation}

/-- The labels of the fixed model cusps and of the current boundary tori are
in bijection at every depth. -/
def truncationCuspLabels {Y : FiniteVolumeHyperbolicModel.{u}} (T U : HyperbolicTruncation Y)
    {S : ℝ} (hS : 2 ≤ S) (hU : U = Ch12.truncationAtLevel_C1 T hS) : Fin T.count ≃ Fin U.count :=
  finCongr (by rw [hU];rfl)

theorem truncationCuspLabels_apply {Y : FiniteVolumeHyperbolicModel.{u}} (T U : HyperbolicTruncation Y)
    {S : ℝ} (hS : 2 ≤ S) (hU : U = Ch12.truncationAtLevel_C1 T hS) (q : Fin T.count) :
    truncationCuspLabels T U hS hU q = deepenedCuspPort T U hS hU q := Fin.ext rfl

/-- The true curvature-radius ball has normalized slice volume, pushed
forward by the actual measured height on its cusp neighborhood. -/
def rimCurvatureHeightLaw (L : LateCutFamily F K slices) (levels : CuspCutLevels L) {j : ℕ}
    (hj : L.first ≤ j) (i : Fin L.cores.count) (q : Fin (L.truncation j i).count) (x : Torus) : ProbabilityMeasure ℝ :=
  let base := levels.base i
  let old := (truncationCuspLabels base (L.truncation j i) (levels.two_le j) (levels.atLevel j i)).symm q
  let b := rescaledStageMetric F.observation (slices j).time (slices j).positive
  let p := transportedCuspRim L hj i q x
  observedCuspHeightLaw L.cores i base old (slices j).time (L.time_late j hj) x (levels.depth j) (curvatureRadius b p).toReal

/-- For an arbitrary moving point of a chosen cusp, genuine probability
measures of the rescaled curvature-radius balls converge weakly to the
height distribution on the interval [−2,2]. -/
theorem moving_curvature_ball_height_law_weak (L : LateCutFamily F K slices) (buffered : HasBufferedCutCharts L)
    (levels : CuspCutLevels L) (late : Tendsto (fun j => (slices j).time) atTop atTop)
    (i : Fin L.cores.count) (q : Fin (levels.base i).count)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] (j : ι → ℕ) (cofinal : Tendsto j l atTop)
    (hj : ∀ k, L.first ≤ j k) (θ : ι → Torus) :
    let port := fun k => deepenedCuspPort (levels.base i) (L.truncation (j k) i) (levels.two_le _) (levels.atLevel _ i) q
    Tendsto (fun k => rimCurvatureHeightLaw L levels (hj k) i (port k) (θ k)) l (𝓝 (cuspIntervalLaw 2)) := by
  let base := levels.base i
  let t k := (slices (j k)).time
  let s k := levels.depth (j k)
  let port k := deepenedCuspPort base (L.truncation (j k) i) (levels.two_le _) (levels.atLevel _ i) q
  let y k := modelCuspRim (L.truncation (j k) i) (port k) (θ k)
  let p k := transportedCuspRim L (hj k) i (port k) (θ k)
  let b k := rescaledStageMetric F.observation (t k) (slices (j k)).positive
  let r k := (curvatureRadius (b k) (p k)).toReal
  have hr : Tendsto r l (𝓝 2) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [cofinal.eventually (moving_rim_curvature_radius_two_and_collapse L levels buffered late ε hε)] with k hk
    obtain ⟨hk',_,hall⟩ := hk
    obtain ⟨v,hv,he,hclose,_,_⟩ := hall i (port k) (θ k)
    change |(curvatureRadius (b k) (p k)).toReal-2| < ε
    rw [he,ENNReal.toReal_ofReal hv.le]
    exact hclose
  have hy (k : ι) : y k = cuspPointAt base q (θ k) (s k) :=
    deepened_cusp_rim_eq base (L.truncation (j k) i) (levels.two_le _) (levels.atLevel _ i) q (θ k)
  have hchart (k : ι) : y k ∈ (L.cores.ballOpen_BD i (t k)).carrier := by
    apply L.core_in_ball (j k) (hj k) i
    exact ⟨(L.truncation (j k) i).boundary.torusMap (port k) (θ k),((L.truncation (j k) i).cusp_zero (port k) (θ k)).symm⟩
  have h := observed_cusp_height_law_weak L.cores buffered i base q t s θ (fun k => L.time_late _ (hj k))
    (late.comp cofinal) ((cusp_cut_depth_tendsto_atTop L levels late).comp cofinal)
    (Eventually.of_forall fun k => (hy k) ▸ hchart k) r (by norm_num) hr
  apply h.congr'
  filter_upwards with k
  let e := truncationCuspLabels base (L.truncation (j k) i) (levels.two_le _) (levels.atLevel _ i)
  have hport : e.symm (port k) = q := by
    rw [show port k = e q from (truncationCuspLabels_apply ..).symm,e.symm_apply_apply]
  change _ = observedCuspHeightLaw L.cores i base (e.symm (port k)) (t k) _ (θ k) (s k) (r k)
  rw [hport]

/-- Uniformity in the weak topology across all current cutting tori and all
marked points on one admissible sequence of regular slices. -/
theorem all_moving_tori_cusp_height_law (L : LateCutFamily F K slices) (buffered : HasBufferedCutCharts L)
    (levels : CuspCutLevels L) (late : Tendsto (fun j => (slices j).time) atTop atTop) :
    ∀ U ∈ 𝓝 (cuspIntervalLaw 2), ∀ᶠ j in atTop, ∃ hj : L.first ≤ j,
      ∀ (i : Fin L.cores.count) (q : Fin (L.truncation j i).count) (x : Torus), rimCurvatureHeightLaw L levels hj i q x ∈ U := by
  classical
  intro U hU
  let J := Ici L.first
  let port (k : J) (i : Fin L.cores.count) (q : Fin (levels.base i).count) :=
    deepenedCuspPort (levels.base i) (L.truncation k i) (levels.two_le k) (levels.atLevel k i) q
  let f (k : J) (i : Fin L.cores.count) (q : Fin (levels.base i).count) (x : Torus) :=
    rimCurvatureHeightLaw L levels k.2 i (port k i q) x
  have cofinal : Tendsto (fun k : J => (k:ℕ)) atTop atTop :=
    tendsto_Ici_atTop.mp (tendsto_id : Tendsto (id : J → J) atTop atTop)
  have uniform (i : Fin L.cores.count) (q : Fin (levels.base i).count) :
      ∀ᶠ k : J in atTop, ∀ x : Torus, f k i q x ∈ U := by
    let bad (k : J) : Prop := ∃ x : Torus, f k i q x ∉ U
    let θ (k : J) : Torus := if h : bad k then h.choose else Classical.choice (inferInstance : Nonempty Torus)
    have conv := moving_curvature_ball_height_law_weak L buffered levels late i q Subtype.val cofinal (fun k => k.2) θ
    filter_upwards [conv.eventually hU] with k hk
    intro x
    by_contra hcon
    have hbad : bad k := ⟨x,hcon⟩
    have badp : f k i q (θ k) ∉ U := by simpa only [θ,dite_eq_left hbad] using hbad.choose_spec
    exact badp hk
  have all : ∀ᶠ k : J in atTop, ∀ i : Fin L.cores.count, ∀ q : Fin (levels.base i).count,
      ∀ x : Torus, f k i q x ∈ U := Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (uniform i))
  obtain ⟨N,hN⟩ := eventually_atTop.mp all
  filter_upwards [eventually_ge_atTop (N:ℕ)] with n hn
  let k : J := ⟨n,N.2.trans hn⟩
  refine ⟨k.2,?_⟩
  intro i p x
  let e := truncationCuspLabels (levels.base i) (L.truncation n i) (levels.two_le n) (levels.atLevel n i)
  have eqport : port k i (e.symm p) = p := (truncationCuspLabels_apply ..).symm.trans (e.apply_symm_apply _)
  have h := hN k hn i (e.symm p) x
  change rimCurvatureHeightLaw L levels k.2 i (port k i (e.symm p)) x ∈ U at h
  rwa [eqport] at h

/-- One enhanced flow from each initial closed oriented metric supplies the
actual curvature-radius balls with the uniform limiting height distribution. -/
theorem exists_surgery_with_cusp_height_law (P : OrientedThreeStage.{u}) (g : P.Metric) :
    ∃ (δ : ℝ → ℝ) (F : GC.Interface.RawSurgery P g) (_ : Ch11.EnhancedSurgeryProfileFull_C11F F δ),
      ∀ (K : ℕ), lateDerivativeOrder ≤ K → ∀ slices : ℕ → RegularSlice F.observation,
        (∀ j : ℕ, (j:ℝ) < (slices j).time) → (∀ j : ℕ, Nonempty (slices j).stage.Carrier) →
        ∃ (L : LateCutFamily F K slices) (levels : CuspCutLevels L), HasBufferedCutCharts L ∧
          ∀ U ∈ 𝓝 (cuspIntervalLaw 2), ∀ᶠ j in atTop, ∃ hj : L.first ≤ j,
            ∀ (i : Fin L.cores.count) (q : Fin (L.truncation j i).count) (x : Torus), rimCurvatureHeightLaw L levels hj i q x ∈ U := by
  obtain ⟨δ,F,E,htower⟩ := exists_surgery_with_fixed_and_moving_observers P g
  refine ⟨δ,F,E,?_⟩
  intro K hK slices ht hne
  obtain ⟨L,hbuf,⟨level⟩,_,_⟩ := htower K hK slices ht hne
  have late : Tendsto (fun j => (slices j).time) atTop atTop := tendsto_atTop_mono (fun j => (ht j).le) tendsto_natCast_atTop_atTop
  exact ⟨L,level,hbuf,all_moving_tori_cusp_height_law L hbuf level late⟩

end RicciFlowStacksProject
end

#print axioms RicciFlowStacksProject.cuspDepthSlab_volume
#print axioms RicciFlowStacksProject.full_buffer_real_image_volume
#print axioms RicciFlowStacksProject.persistent_cusp_slab_per_model_area
#print axioms RicciFlowStacksProject.observed_cusp_window_per_model_area
#print axioms RicciFlowStacksProject.observed_cusp_window_fraction
#print axioms RicciFlowStacksProject.cuspIntervalLaw_inner_window
#print axioms RicciFlowStacksProject.cuspIntervalLaw_inward_half
#print axioms RicciFlowStacksProject.cuspIntervalLaw_median
#print axioms RicciFlowStacksProject.observedCuspHeight_on_chart
#print axioms RicciFlowStacksProject.observedCuspHeight_measurable
#print axioms RicciFlowStacksProject.observed_closed_ball_has_cusp_height
#print axioms RicciFlowStacksProject.observed_cusp_height_probability_interval
#print axioms RicciFlowStacksProject.observed_cusp_height_law_weak
#print axioms RicciFlowStacksProject.moving_curvature_ball_height_law_weak
#print axioms RicciFlowStacksProject.all_moving_tori_cusp_height_law
#print axioms RicciFlowStacksProject.exists_surgery_with_cusp_height_law
