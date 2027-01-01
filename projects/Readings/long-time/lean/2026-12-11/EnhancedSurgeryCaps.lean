/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
/-
Chapter 16. Lean 4.35.0-rc3, mathlib c55e6e78,
DifferentialGeometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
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
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RegularSlice
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.A12Enhanced
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.EventVolumeAssembly_S14
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutoffRecordHistoryRestriction.BasicPortC11P
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import DifferentialGeometry.Geometry.Collapse.CurvatureScale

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

#print axioms GC.LongTime.exists_surgery_with_decaying_accuracy_enhanced
#print axioms GC.LongTime.Ch12.event_volume_le_compact_S14
#print axioms RicciFlowStacksProject.observedCutoffsOfAnalyticProfile
#print axioms RicciFlowStacksProject.compactCapVolume_of_analyticProfile
#print axioms RicciFlowStacksProject.initialScalarBarrier_of_analyticProfile
#print axioms RicciFlowStacksProject.normalizedVolume_of_analyticProfile
#print axioms DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservationTower.rescaledSliceVolume_eq_curve
#print axioms RicciFlowStacksProject.rescaledSliceVolumes_of_analyticProfile
#print axioms RicciFlowStacksProject.tendsto_late_regular_slice_volumes
#print axioms RicciFlowStacksProject.zero_limit_forces_collapse_above_scale
#print axioms RicciFlowStacksProject.exists_enhanced_surgery_with_cap_volume
