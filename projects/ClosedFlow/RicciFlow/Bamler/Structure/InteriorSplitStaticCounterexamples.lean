/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ClosedUnitSourceRegularPole
import RicciFlow.Bamler.Structure.SplitStaticPoleTransfer
import RicciFlow.Bamler.Structure.StrongSplittingScaling
import RicciFlow.Bamler.Structure.AlmostStaticUnitRescaling
import RicciFlow.Bamler.Regularity.CurvatureRadiusContinuity
import RicciFlow.Bamler.Entropy.NashFixedEarlierContinuity

/-! # Moving actual split/static bad poles into regular kernel slabs

The new physical radius preserves the original earlier entropy reference time.
The entire original Ricci carrier is retained throughout; a regular-slab kernel
is constructed and identified with the supplied kernel by overlap uniqueness.
This reduction permits an earlier pole and is distinct from a comparison that
would require the transformed pole to map to the ORIGINAL terminal time.
-/
set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Topology
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-- The physical radius that keeps the original unit earlier entropy time
fixed while the terminal pole moves to an earlier time. -/
def shiftedUnitRadius (T τ : ℝ) : ℝ := Real.sqrt (τ - (T - 1))

private theorem exists_fixed_interior_band_for_shifted_poles
    {T δ : ℝ} (hδ : 0 < δ) (hsmall : δ < 1 / 4) :
    ∃ u v : ℝ, splittingStart T δ 1 < u ∧ v < splittingEnd T δ 1 ∧ v < T ∧
      ∀ᶠ τ in 𝓝[<] T,
        shiftedUnitRadius T τ ∈ Ioc (0 : ℝ) 1 ∧
        (3 / 4 : ℝ) ≤ shiftedUnitRadius T τ ^ 2 ∧
        Icc (splittingStart τ (2 * δ) (shiftedUnitRadius T τ))
            (splittingEnd τ (2 * δ) (shiftedUnitRadius T τ)) ⊆ Icc u v ∧
        splittingStart τ (2 * δ) (shiftedUnitRadius T τ) < T - 1 ∧
        τ - shiftedUnitRadius T τ ^ 2 = T - 1 := by
  have hε : 2 * δ ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by linarith only [hsmall]⟩
  have hδone : δ < 1 := by linarith only [hsmall]
  have hstartgap : splittingStart T δ 1 < splittingStart T (2 * δ) 1 := by
    have hh := (inv_lt_inv₀ hε.1 hδ).mpr (by linarith only [hδ] : δ < 2 * δ)
    simpa only [splittingStart, one_pow, mul_one] using sub_lt_sub_left hh T
  have hendgap : splittingEnd T (2 * δ) 1 < splittingEnd T δ 1 := by
    simpa only [splittingEnd, one_pow, mul_one] using
      sub_lt_sub_left (by linarith only [hδ] : δ < 2 * δ) T
  let u := (splittingStart T δ 1 + splittingStart T (2 * δ) 1) / 2
  let v := (splittingEnd T (2 * δ) 1 + splittingEnd T δ 1) / 2
  have hu : splittingStart T δ 1 < u ∧ u < splittingStart T (2 * δ) 1 := by
    dsimp only [u]; constructor <;> linarith only [hstartgap]
  have hv : splittingEnd T (2 * δ) 1 < v ∧ v < splittingEnd T δ 1 := by
    dsimp only [v]; constructor <;> linarith only [hendgap]
  have hvT : v < T := hv.2.trans (splitting_time_order (T := T) hδ hδone (by norm_num)).2
  have hrT : shiftedUnitRadius T T = 1 := by
    simp only [shiftedUnitRadius, sub_sub_cancel, Real.sqrt_one]
  have hstartref : splittingStart T (2 * δ) 1 < T - 1 := by
    have hh := (one_lt_inv₀ hε.1).mpr hε.2
    simp only [splittingStart, one_pow, mul_one]
    linarith only [hh]
  have hscont : Continuous (fun τ => splittingStart τ (2 * δ) (shiftedUnitRadius T τ)) := by
    unfold splittingStart shiftedUnitRadius
    fun_prop
  have hecont : Continuous (fun τ => splittingEnd τ (2 * δ) (shiftedUnitRadius T τ)) := by
    unfold splittingEnd shiftedUnitRadius
    fun_prop
  have hsnear : ∀ᶠ τ in 𝓝 T, u < splittingStart τ (2 * δ) (shiftedUnitRadius T τ) :=
    hscont.continuousAt.eventually (eventually_gt_nhds (by simpa only [hrT] using hu.2))
  have henear : ∀ᶠ τ in 𝓝 T, splittingEnd τ (2 * δ) (shiftedUnitRadius T τ) < v :=
    hecont.continuousAt.eventually (eventually_lt_nhds (by simpa only [hrT] using hv.1))
  have hrefnear : ∀ᶠ τ in 𝓝 T, splittingStart τ (2 * δ) (shiftedUnitRadius T τ) < T - 1 :=
    hscont.continuousAt.eventually (eventually_lt_nhds (by simpa only [hrT] using hstartref))
  refine ⟨u, v, hu.1, hv.2, hvT, ?_⟩
  filter_upwards [nhdsWithin_le_nhds hsnear, nhdsWithin_le_nhds henear,
    nhdsWithin_le_nhds hrefnear,
    nhdsWithin_le_nhds (eventually_gt_nhds
      (sub_lt_self T (by norm_num : (0 : ℝ) < 1 / 4))), self_mem_nhdsWithin]
    with τ hsτ heτ hrefτ hnearτ hτT
  change τ < T at hτT
  have harg : 0 < τ - (T - 1) := by linarith only [hnearτ]
  have hrpos : 0 < shiftedUnitRadius T τ := Real.sqrt_pos.mpr harg
  have hrsq : shiftedUnitRadius T τ ^ 2 = τ - (T - 1) := Real.sq_sqrt harg.le
  have hrone : shiftedUnitRadius T τ ≤ 1 := by
    nlinarith only [hrsq, hτT, hrpos, sq_nonneg (shiftedUnitRadius T τ - 1)]
  refine ⟨⟨hrpos, hrone⟩, ?_, Icc_subset_Icc hsτ.le heτ.le, hrefτ, ?_⟩
  · linarith only [hrsq, hnearτ]
  · linarith only [hrsq]

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]

/-- An actual interior-pole replacement of a bad row. The comparison starts
from the ORIGINAL full solution with a newly CONSTRUCTED regular-pole kernel;
it does not identify the earlier pole with the original terminal pole. -/
structure InteriorPoleCounterexample {A : ℝ}
    (X : UnitOneSplitStaticCounterexample.{u} E A) where
  start : ℝ
  time : ℝ
  time_lt : time < X.source.time
  ordered : start < time
  regular : Icc start time ⊆ X.source.domain.regular
  radius : ℝ
  radius_mem : radius ∈ Ioc (0 : ℝ) 1
  reference : time - radius ^ 2 = X.source.time - 1
  row : UnitOneSplitStaticCounterexample.{u} E (A + 1)
  tolerance_eq : row.tolerance = 2 * X.tolerance
  comparison : ParabolicCoverComparison
    (X.source.atRegularPole start time ordered regular) row.source
  scale_eq : comparison.scale = radius⁻¹ ^ 2
  pole_zero : row.source.time = 0
  regular_slab : Icc row.source.kernelStart row.source.time ⊆ row.source.domain.regular

set_option maxHeartbeats 1000000 in
-- Check the full dependent source construction and its kernel/scaling comparisons together.
/-- Every sufficiently small actual bad row has a genuine regular-pole
counterexample with tolerance 2δ and entropy budget A+1. No endpoint metric
extension, lifted kernel, desired radius bound or new split/static test is an
input. The entropy reference is kept exactly at the original T−1. -/
theorem exists_interior_pole_counterexample
    {A : ℝ} (X : UnitOneSplitStaticCounterexample.{u} E A)
    (hsmall : X.tolerance < 1 / 4) : Nonempty (InteriorPoleCounterexample X) := by
  let C := X.source
  let δ := X.tolerance
  have hδ : 0 < δ := X.positive
  have hsmallδ : δ < 1 / 4 := hsmall
  have hε : 2 * δ ∈ Ioo (0 : ℝ) 1 :=
    ⟨mul_pos (by norm_num) hδ, by linarith only [hsmallδ]⟩
  obtain ⟨u, v, hu, hv, hvT, hgeom⟩ :=
    exists_fixed_interior_band_for_shifted_poles (T := C.time) hδ hsmallδ
  have hdom : ∀ᶠ τ in 𝓝[≤] C.time, ∀ t ∈ Icc u v,
      conjugateKernelMeasure C.data.S.base.metric C.kernel τ C.data.basepoint t ≤
        ENNReal.ofReal (3 / 2 : ℝ) •
          conjugateKernelMeasure C.data.S.base.metric C.kernel C.time C.data.basepoint t :=
    C.isKernel.eventually_conjugateKernelMeasure_le_smul_on_compact_band
      (T := C.time) (u := u) (v := v) (weightFactor := 3 / 2)
      (X.kernel_start_before.trans hu.le) hvT le_rfl
      (by norm_num : (1 : ℝ) < 3 / 2) C.data.basepoint
  have hdomPast := Filter.Eventually.filter_mono
    (nhdsWithin_mono C.time Iio_subset_Iic_self) hdom
  have hOldOrder := splitting_time_order (T := C.time) hδ X.small (by norm_num : (0 : ℝ) < 1)
  have hOldStart : splittingStart C.time δ 1 < C.time := hOldOrder.1.trans hOldOrder.2
  have hTC : C.time ∈ C.domain.carrier := X.static.time_domain ⟨hOldStart.le, le_rfl⟩
  have hopen : Ioo (splittingStart C.time δ 1) C.time ⊆ interior C.domain.carrier :=
    (isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans X.static.time_domain)
  have hcarrierPast : ∀ᶠ τ in 𝓝[<] C.time, τ ∈ C.domain.carrier := by
    filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds hOldStart), self_mem_nhdsWithin]
      with τ hτa hτT
    exact X.static.time_domain ⟨hτa.le, hτT.le⟩
  have hId : Tendsto (id : ℝ → ℝ) (𝓝[<] C.time) (𝓝[C.domain.carrier] C.time) :=
    tendsto_nhdsWithin_iff.mpr ⟨nhdsWithin_le_nhds, hcarrierPast⟩
  have hRc : ContinuousOn (fun τ => curvatureRadius C.data.S C.data.basepoint τ) C.domain.carrier :=
    (continuousOn_curvatureRadius C.data.S C.data.isSolution C.interval C.regular).comp
      (f := fun τ : ℝ => (τ, C.data.basepoint))
      (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht, mem_univ _⟩)
  have hRlim : Tendsto (fun τ => curvatureRadius C.data.S C.data.basepoint τ)
      (𝓝[<] C.time) (𝓝 C.radius) := Filter.Tendsto.comp (hRc C.time hTC) hId
  have hRpoint : C.radius < ENNReal.ofReal ((3 / 2 : ℝ) * δ) :=
    X.bad_radius.trans ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [hδ]))
  have hRnear := hRlim.eventually (eventually_lt_nhds hRpoint)
  let cN := C.time - 1 / 2
  have hcN : cN < C.time := by dsimp only [cN]; linarith
  have hscN : C.time - 1 < cN := by dsimp only [cN]; linarith
  have hNlim : Tendsto (fun τ => pointedNashEntropy C.data.S.base.metric C.kernel
      (C.time - 1) τ C.data.basepoint) (𝓝[<] C.time) (𝓝 C.entropy) := by
    have hh := pointedNashEntropy_continuousOn_fixed_earlier_time C.isKernel
      X.kernel_start_before_unit hscN C.data.basepoint C.time ⟨hcN.le, le_rfl⟩
    change Tendsto _ (𝓝[Icc cN C.time] C.time) (𝓝 C.entropy) at hh
    rw [nhdsWithin_Icc_eq_nhdsLE hcN] at hh
    exact hh.mono_left (nhdsWithin_mono C.time Iio_subset_Iic_self)
  have hNpoint : -(A + 1) < C.entropy := by linarith only [X.entropy_lower]
  have hNnear := hNlim.eventually (eventually_gt_nhds hNpoint)
  have hproduce : ∀ᶠ τ in 𝓝[<] C.time, Nonempty (InteriorPoleCounterexample X) := by
    filter_upwards [hgeom, hdomPast, hRnear, hNnear, self_mem_nhdsWithin]
      with τ hgeo hdomτ hRτ hNτ hτT
    rcases hgeo with ⟨hr, hrsq, hbandB, hstartref, hreference⟩
    let r := shiftedUnitRadius C.time τ
    let a := splittingStart τ (2 * δ) r
    have horder := splitting_time_order (T := τ) hε.1 hε.2 hr.1
    have hab : a < τ := horder.1.trans horder.2
    have haOld : splittingStart C.time δ 1 < a :=
      hu.trans_le ((hbandB ⟨le_rfl, horder.1.le⟩).1)
    have ha : C.kernelStart ≤ a := X.kernel_start_before.trans haOld.le
    have hJ : Icc a τ ⊆ C.domain.regular := by
      intro t ht
      exact C.regular (hopen ⟨haOld.trans_le ht.1, ht.2.trans_lt hτT⟩)
    have hτC : τ ∈ C.domain.carrier := C.domain.regular_subset (hJ ⟨hab.le, le_rfl⟩)
    have hRefτ : C.time - 1 < τ := by
      rw [← hreference]
      exact sub_lt_self _ (sq_pos_of_pos hr.1)
    let Z := C.atRegularPole a τ hab hJ
    have hband : Icc (splittingStart τ (2 * δ) r) (splittingEnd τ (2 * δ) r) ⊆
        Icc (splittingStart C.time δ 1) (splittingEnd C.time δ 1) :=
      hbandB.trans (Icc_subset_Icc hu.le hv.le)
    have hdomZ : ∀ t ∈ Icc (splittingStart τ (2 * δ) r) (splittingEnd τ (2 * δ) r),
        conjugateKernelMeasure C.data.S.base.metric Z.kernel τ C.data.basepoint t ≤
          ENNReal.ofReal (3 / 2 : ℝ) •
            conjugateKernelMeasure C.data.S.base.metric C.kernel C.time C.data.basepoint t := by
      intro t ht
      rw [C.atRegularPole_conjugateKernelMeasure_eq a τ hab hJ ha hτT.le ht.1
        (ht.2.trans_lt horder.2) C.data.basepoint]
      exact hdomτ t (hbandB ht)
    obtain ⟨hsplit, hstatic⟩ := oneSplit_static_transfer_pole_two_mul X.split X.static C.isKernel
      Z.isKernel X.kernel_start_before le_rfl le_rfl le_rfl
      (by linarith only [hsmall] : δ < 1 / 2) hr hrsq hτT.le hband hdomZ
    have hNpre : -(A + 1) ≤ pointedNashEntropy Z.data.S.base.metric Z.kernel
        (τ - r ^ 2) τ Z.data.basepoint := by
      change -(A + 1) ≤ pointedNashEntropy C.data.S.base.metric
        (C.atRegularPole a τ hab hJ).kernel (τ - r ^ 2) τ C.data.basepoint
      rw [hreference]
      rw [pointedNashEntropy_eq_of_kernel_row_eq C.data.S.base.metric
        (fun y => C.atRegularPole_kernel_eq a τ hab hJ ha hτT.le hstartref.le hRefτ le_rfl
          C.data.basepoint y)]
      exact hNτ.le
    let c := r⁻¹ ^ 2
    have hc : 0 < c := pow_pos (inv_pos.mpr hr.1) 2
    have hsqrt : Real.sqrt c = r⁻¹ := Real.sqrt_sq (inv_nonneg.mpr hr.1.le)
    have hscale : Real.sqrt c * r = 1 := by rw [hsqrt, inv_mul_cancel₀ hr.1.ne']
    have hg := Z.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
    let W := Z.parabolicAtPole c hc hτC hab hg
    have hstartW : W.kernelStart = splittingStart W.time (2 * δ) 1 := by
      have hh := splittingStart_rescaled hc τ τ (2 * δ) r
      simpa only [sub_self, mul_zero, hscale, a, Z, W,
        ClosedUnitRicciSource.atRegularPole, ClosedUnitRicciSource.parabolicAtPole] using hh.symm
    have hclock : c * (τ - r ^ 2 - τ) = -1 := by
      calc
        c * (τ - r ^ 2 - τ) = -((r⁻¹ * r) ^ 2) := by dsimp only [c]; ring
        _ = -1 := by rw [inv_mul_cancel₀ (show r ≠ 0 from hr.1.ne')]; norm_num
    have hNunit : -(A + 1) ≤ W.entropy := by
      have he : W.entropy = pointedNashEntropy Z.data.S.base.metric Z.kernel
          (τ - r ^ 2) Z.time Z.data.basepoint :=
        Z.parabolicAtPole_entropy_eq c hc hτC hab hg
          (show Z.kernelStart ≤ τ - r ^ 2 by
            change a ≤ τ - r ^ 2
            rw [hreference]
            exact hstartref.le)
          (show τ - r ^ 2 < Z.time from sub_lt_self _ (sq_pos_of_pos hr.1))
          (show c * (τ - r ^ 2 - Z.time) = -1 from hclock)
      rw [he]
      exact hNpre
    have hsplitZ : IsStronglySplit Z.data.S.base.metric Z.kernel Z.time (2 * δ) r
        Z.data.basepoint 1 := hsplit
    have hstaticZ : IsAlmostStatic Z.data.S Z.kernel Z.time (2 * δ) r Z.data.basepoint := hstatic
    have hsplitUnit : W.oneSplit (2 * δ) :=
      Z.parabolicAtPole_oneSplit c hc hτC hab hg hε hr.1 hscale hsplitZ
    have hstaticUnit : W.almostStatic (2 * δ) :=
      Z.parabolicAtPole_almostStatic c hc hτC hab hg hr.2 rfl hstaticZ
    have hr34 : (3 / 4 : ℝ) < r := by nlinarith only [hrsq, hr.1]
    have hRphysical : Z.radius < ENNReal.ofReal ((2 * δ) * r) := by
      apply hRτ.trans
      apply (ENNReal.ofReal_lt_ofReal_iff (mul_pos hε.1 hr.1)).mpr
      nlinarith only [mul_pos hε.1 (sub_pos.mpr hr34)]
    have hbadUnit : W.radius < ENNReal.ofReal (2 * δ) := by
      rw [(Z.parabolicAtPoleComparison c hc hτC hab hg).radius]
      change ENNReal.ofReal (Real.sqrt c) * Z.radius < ENNReal.ofReal (2 * δ)
      rw [hsqrt]
      have hh : ENNReal.ofReal r⁻¹ * Z.radius <
          ENNReal.ofReal r⁻¹ * ENNReal.ofReal ((2 * δ) * r) := by
        simpa only [mul_comm] using ENNReal.mul_lt_mul_left
          (ENNReal.ofReal_pos.mpr (inv_pos.mpr hr.1)).ne' ENNReal.ofReal_ne_top hRphysical
      apply hh.trans_eq
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hr.1.le)]
      congr 1
      calc
        r⁻¹ * (2 * δ * r) = 2 * δ * (r⁻¹ * r) := by ring
        _ = 2 * δ := by rw [inv_mul_cancel₀ (show r ≠ 0 from hr.1.ne'), mul_one]
    let Y : UnitOneSplitStaticCounterexample.{u} E (A + 1) :=
      ⟨2 * δ, hε.1, hε.2, W, hstartW.le, hNunit, hsplitUnit, hstaticUnit, hbadUnit⟩
    exact ⟨⟨a, τ, hτT, hab, hJ, r, hr, hreference, Y, rfl,
      Z.parabolicAtPoleComparison c hc hτC hab hg, rfl, rfl,
      Z.parabolicAtPole_regular_slab c hc hτC hab hg hJ⟩⟩
  obtain ⟨τ, hτ⟩ := hproduce.exists
  exact hτ

/-- Failure of the literal unit theorem produces actual bad rows whose FULL
kernel slabs are regular. The new rows have strictly decreasing doubled
tolerances tending to zero and a single uniform budget A+1. The original
solution carrier is retained by the interior-pole construction. -/
theorem exists_regular_counterexample_sequence_of_unit_bound_failure
    {A : ℝ} (hfail : ¬ UnitOneSplitStaticRadiusBound.{u} E A) :
    ∃ Y : ℕ → UnitOneSplitStaticCounterexample.{u} E (A + 1),
      StrictAnti (fun i => (Y i).tolerance) ∧
      Tendsto (fun i => (Y i).tolerance) atTop (𝓝 0) ∧
      Tendsto (fun i => (Y i).source.radius) atTop (𝓝 0) ∧
      (∀ i, Icc (Y i).source.kernelStart (Y i).source.time ⊆ (Y i).source.domain.regular) ∧
      (∀ i, (Y i).source.time = 0) := by
  classical
  obtain ⟨X, hanti, hlim, _⟩ := exists_oneSplitStatic_counterexample_sequence hfail
  obtain ⟨ν, hν, hsmall⟩ := extraction_of_eventually_atTop
    (hlim.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4))
  let Z (i : ℕ) := Classical.choice (exists_interior_pole_counterexample (X (ν i)) (hsmall i))
  let Y (i : ℕ) := (Z i).row
  have heq (i : ℕ) : (Y i).tolerance = 2 * (X (ν i)).tolerance := (Z i).tolerance_eq
  have htol : Tendsto (fun i => (Y i).tolerance) atTop (𝓝 0) := by
    have hh := (tendsto_const_nhds (x := (2 : ℝ))).mul (hlim.comp hν.tendsto_atTop)
    have hh' : Tendsto (fun i => 2 * (X (ν i)).tolerance) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using hh
    exact hh'.congr' (Filter.Eventually.of_forall fun i => (heq i).symm)
  refine ⟨Y, ?_, htol, UnitOneSplitStaticCounterexample.radius_tendsto_zero Y htol,
    fun i => (Z i).regular_slab, fun i => (Z i).pole_zero⟩
  intro i j hij
  change (Y j).tolerance < (Y i).tolerance
  rw [heq i, heq j]
  exact mul_lt_mul_of_pos_left (hanti (hν hij)) (by norm_num)

end RicciFlow.Bamler.Structure
