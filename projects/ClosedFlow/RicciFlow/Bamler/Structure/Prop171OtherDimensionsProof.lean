/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop171TransportProof
import RicciFlow.Bamler.Structure.CodimTwoFrontierGeneric

/-! # Proposition 17.1 in the dimensions `n ≥ 2`, `n ≠ 4`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, §17: `Prop_reg_codim_4`
(Proposition 17.1, line 5984) and the reduction proof (lines 6011–6044).

The reduction proof is dimension independent up to its last step. This file carries the
dimension-independent part out in every dimension `n ≥ 1`, at the static split dimension
`k = n - 3` (no splitting coordinate for `n ≤ 3`, by the signed convention):

* alternative (i) is `Prop_eps_reg_codim_2` (Proposition 16.1), taken from the existing
  frontier `canonicalCodimTwoRegularity_frontier_viaGen` (three geometric children at `n`);
* alternative (ii) at every scale `r` follows from its unit-scale form
  `UnitSplitStaticRadiusBound (ℝⁿ) (n - 3)` (source: "Without loss of generality, we may
  assume `r = 1` and `t₀ = 0`", line 6026), by parabolic rescaling and earlier shifted
  regular poles: `splitStaticRadiusBoundAllScales_of_unit`, the argument of
  `oneSplitStaticRadiusBoundAllScales_of_unit` (`Prop171Assembly`) with the split dimension
  `1` replaced by an arbitrary `k`;
* the closed-unit statement is moved to the canonical frame by the proved transport
  `prop171CanonicalTransport`.

**Headline.** `prop171OtherDimensions_frontier : Prop171OtherDimensionsStatement` over the
three Prop 16.1 children in each dimension `n ≥ 2`, `n ≠ 4`, and the child
`UnitStaticSplitOtherDimensionsStatement`, the unit-scale static alternative.
`unitSplitStaticRadiusBound_iff_prop171` shows that this child is exactly the static
content of the closed-unit Proposition 17.1, so it is not stronger than the target.

The `n = 4` cone-chart route (`Prop 17.3 → Δ = 3 → cone charts`) is not generalised here:
its inputs (`ConeChartsOfWorkingAssumptionThreeStatement`, the Prop 17.3 frontier at
`(n - 2)`-splitting) are stated only over `ℝ⁴`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The static alternative at unit scale and at every scale, split dimension `k` -/

/-- **The unit-scale static alternative with `k` split coordinates.** One tolerance `η₀` for
the entropy budget `A`: a closed unit source that is strongly `(k, η, 1)`-split and literally
`(η, 1)`-static, `η ≤ η₀`, has `r_Rm ≥ η` at the pole. At `k = 1` this is
`UnitOneSplitStaticRadiusBound` (`unitSplitStaticRadiusBound_one_iff`). -/
def UnitSplitStaticRadiusBound (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℤ) (A : ℝ) : Prop :=
  ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, ∀ X : ClosedUnitRicciSource.{u} E,
    X.kernelStart ≤ splittingStart X.time η 1 →
    -A ≤ X.entropy →
    IsStronglySplit X.data.S.base.metric X.kernel X.time η 1 X.data.basepoint k →
    X.almostStatic η →
      ENNReal.ofReal η ≤ X.radius

/-- At one split coordinate the bound is the four-dimensional one. -/
theorem unitSplitStaticRadiusBound_one_iff (A : ℝ) :
    UnitSplitStaticRadiusBound.{u} E 1 A ↔ UnitOneSplitStaticRadiusBound.{u} E A :=
  Iff.rfl

/-- **The static alternative at every scale, `k` split coordinates.** At `k = 1` this is
`OneSplitStaticRadiusBoundAllScales`. -/
def SplitStaticRadiusBoundAllScales (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℤ) (A : ℝ) : Prop :=
  ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, ∀ X : ClosedUnitRicciSource.{u} E, ∀ r : ℝ, 0 < r →
    X.kernelStart ≤ splittingStart X.time η r →
    -A ≤ pointedNashEntropy X.data.S.base.metric X.kernel (X.time - r ^ 2) X.time
      X.data.basepoint →
    IsStronglySplit X.data.S.base.metric X.kernel X.time η r X.data.basepoint k →
    IsScaleNormalizedAlmostStatic X.data.S X.kernel X.time η r X.data.basepoint →
      ENNReal.ofReal (η * r) ≤ X.radius


/-- The radius of an earlier pole keeping the reference time `T - r²`. -/
private def shiftedPoleRadius (T r τ : ℝ) : ℝ := Real.sqrt (τ - (T - r ^ 2))

/-- Bands for shifted earlier poles keeping the reference time `T - r²`
(the scale-`r` form of the band lemma of `Prop173Corollaries`). -/
private theorem exists_band_for_shiftedPole_at_scale
    {T δ r : ℝ} (hδ : 0 < δ) (hsmall : δ < 1 / 4) (hr : 0 < r) :
    ∃ u v : ℝ, splittingStart T δ r < u ∧ v < splittingEnd T δ r ∧ v < T ∧
      ∀ᶠ τ in 𝓝[<] T,
        shiftedPoleRadius T r τ ∈ Ioc (0 : ℝ) r ∧
        (3 / 4 : ℝ) * r ^ 2 ≤ shiftedPoleRadius T r τ ^ 2 ∧
        Icc (splittingStart τ (2 * δ) (shiftedPoleRadius T r τ))
            (splittingEnd τ (2 * δ) (shiftedPoleRadius T r τ)) ⊆ Icc u v ∧
        splittingStart τ (2 * δ) (shiftedPoleRadius T r τ) < T - r ^ 2 ∧
        τ - shiftedPoleRadius T r τ ^ 2 = T - r ^ 2 := by
  have hε : 2 * δ ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by linarith only [hsmall]⟩
  have hδone : δ < 1 := by linarith only [hsmall]
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hstartgap : splittingStart T δ r < splittingStart T (2 * δ) r := by
    have hh := (inv_lt_inv₀ hε.1 hδ).mpr (by linarith only [hδ] : δ < 2 * δ)
    exact sub_lt_sub_left (mul_lt_mul_of_pos_right hh hr2) T
  have hendgap : splittingEnd T (2 * δ) r < splittingEnd T δ r :=
    sub_lt_sub_left (mul_lt_mul_of_pos_right (by linarith only [hδ] : δ < 2 * δ) hr2) T
  let u := (splittingStart T δ r + splittingStart T (2 * δ) r) / 2
  let v := (splittingEnd T (2 * δ) r + splittingEnd T δ r) / 2
  have hu : splittingStart T δ r < u ∧ u < splittingStart T (2 * δ) r := by
    dsimp only [u]; constructor <;> linarith only [hstartgap]
  have hv : splittingEnd T (2 * δ) r < v ∧ v < splittingEnd T δ r := by
    dsimp only [v]; constructor <;> linarith only [hendgap]
  have hvT : v < T := hv.2.trans (splitting_time_order (T := T) hδ hδone hr).2
  have hrT : shiftedPoleRadius T r T = r := by
    simp only [shiftedPoleRadius, sub_sub_cancel, Real.sqrt_sq hr.le]
  have hstartref : splittingStart T (2 * δ) r < T - r ^ 2 := by
    have hh := (one_lt_inv₀ hε.1).mpr hε.2
    simp only [splittingStart]
    nlinarith only [hh, hr2]
  have hscont : Continuous (fun τ => splittingStart τ (2 * δ) (shiftedPoleRadius T r τ)) := by
    unfold splittingStart shiftedPoleRadius
    fun_prop
  have hecont : Continuous (fun τ => splittingEnd τ (2 * δ) (shiftedPoleRadius T r τ)) := by
    unfold splittingEnd shiftedPoleRadius
    fun_prop
  have hsnear : ∀ᶠ τ in 𝓝 T, u < splittingStart τ (2 * δ) (shiftedPoleRadius T r τ) :=
    hscont.continuousAt.eventually (eventually_gt_nhds (by simpa only [hrT] using hu.2))
  have henear : ∀ᶠ τ in 𝓝 T, splittingEnd τ (2 * δ) (shiftedPoleRadius T r τ) < v :=
    hecont.continuousAt.eventually (eventually_lt_nhds (by simpa only [hrT] using hv.1))
  have hrefnear : ∀ᶠ τ in 𝓝 T, splittingStart τ (2 * δ) (shiftedPoleRadius T r τ) < T - r ^ 2 :=
    hscont.continuousAt.eventually (eventually_lt_nhds (by simpa only [hrT] using hstartref))
  refine ⟨u, v, hu.1, hv.2, hvT, ?_⟩
  filter_upwards [nhdsWithin_le_nhds hsnear, nhdsWithin_le_nhds henear,
    nhdsWithin_le_nhds hrefnear,
    nhdsWithin_le_nhds (eventually_gt_nhds
      (sub_lt_self T (by positivity : (0 : ℝ) < r ^ 2 / 4))), self_mem_nhdsWithin]
    with τ hsτ heτ hrefτ hnearτ hτT
  change τ < T at hτT
  have harg : 0 < τ - (T - r ^ 2) := by linarith only [hnearτ, hr2]
  have hrpos : 0 < shiftedPoleRadius T r τ := Real.sqrt_pos.mpr harg
  have hrsq : shiftedPoleRadius T r τ ^ 2 = τ - (T - r ^ 2) := Real.sq_sqrt harg.le
  have hrle : shiftedPoleRadius T r τ ≤ r := by
    calc
      shiftedPoleRadius T r τ ≤ Real.sqrt (r ^ 2) :=
        Real.sqrt_le_sqrt (by linarith only [hτT])
      _ = r := Real.sqrt_sq hr.le
  refine ⟨⟨hrpos, hrle⟩, ?_, Icc_subset_Icc hsτ.le heτ.le, hrefτ, ?_⟩
  · linarith only [hrsq, hnearτ]
  · linarith only [hrsq]

/-- **Smooth-slab rescaling step.** When the supplied kernel slab is locally
smooth, the unit bound applies after rescaling the radius `r` to one. -/
private theorem split_radius_lower_of_unit_at_scale [NeZero (Module.finrank ℝ E)]
    {k : ℤ} {B η₀ : ℝ}
    (hbound : ∀ η ∈ Ioc 0 η₀, ∀ X : ClosedUnitRicciSource.{u} E,
      X.kernelStart ≤ splittingStart X.time η 1 →
      -B ≤ X.entropy → IsStronglySplit X.data.S.base.metric X.kernel X.time η 1 X.data.basepoint k →
      X.almostStatic η → ENNReal.ofReal η ≤ X.radius)
    {η r : ℝ} (hη : η ∈ Ioc 0 η₀) (hr : 0 < r) (X : ClosedUnitRicciSource.{u} E)
    (hT : X.time ∈ X.domain.carrier) (hab : X.kernelStart < X.time)
    (hg : MetricFamilyLocallySmoothOn X.data.S.base.metric X.kernelStart X.time)
    (ha : X.kernelStart ≤ splittingStart X.time η r)
    (hN : -B ≤ pointedNashEntropy X.data.S.base.metric X.kernel (X.time - r ^ 2) X.time
      X.data.basepoint)
    (hsplit : IsStronglySplit X.data.S.base.metric X.kernel X.time η r X.data.basepoint k)
    (hst : IsScaleNormalizedAlmostStatic X.data.S X.kernel X.time η r X.data.basepoint) :
    ENNReal.ofReal (η * r) ≤ X.radius := by
  have hη1 : η ∈ Ioo (0 : ℝ) 1 := ⟨hη.1, hst.epsilon_lt_one⟩
  let c := r⁻¹ ^ 2
  have hc : 0 < c := pow_pos (inv_pos.mpr hr) 2
  have hsqrt : Real.sqrt c = r⁻¹ := Real.sqrt_sq (inv_nonneg.mpr hr.le)
  have hscale : Real.sqrt c * r = 1 := by rw [hsqrt, inv_mul_cancel₀ hr.ne']
  let Z := X.parabolicAtPole c hc hT hab hg
  have hnewstart : Z.kernelStart ≤ splittingStart Z.time η 1 := by
    have hh := mul_le_mul_of_nonneg_left (sub_le_sub_right ha X.time) hc.le
    have he := splittingStart_rescaled hc X.time X.time η r
    simpa only [sub_self, mul_zero, hscale, ClosedUnitRicciSource.parabolicAtPole,
      Z] using (hh.trans_eq he.symm)
  have hage : X.kernelStart ≤ X.time - r ^ 2 := by
    have hi := (one_le_inv₀ hη1.1).mpr hη1.2.le
    have hh := mul_le_mul_of_nonneg_right hi (sq_nonneg r)
    dsimp only [splittingStart] at ha
    linarith only [ha, hh]
  have hclock : c * (X.time - r ^ 2 - X.time) = -1 := by
    calc
      c * (X.time - r ^ 2 - X.time) = -((r⁻¹ * r) ^ 2) := by dsimp only [c]; ring
      _ = -1 := by rw [inv_mul_cancel₀ hr.ne']; norm_num
  have hNZ : -B ≤ Z.entropy := by
    rw [X.parabolicAtPole_entropy_eq c hc hT hab hg hage
      (sub_lt_self _ (sq_pos_of_pos hr)) hclock]
    exact hN
  have hsplitZ : IsStronglySplit Z.data.S.base.metric Z.kernel Z.time η 1 Z.data.basepoint k := by
    change IsStronglySplit (rescaledMetricFamily X.data.S.base.metric c hc X.time)
      (rescaledKernel (Module.finrank ℝ E) X.kernel c X.time) 0 η 1 X.data.basepoint k
    simpa only [sub_self, mul_zero, hscale] using hsplit.rescaled hc X.time hη1 hr
  have hstaticZ : Z.almostStatic η := by
    change IsAlmostStatic (parabolicSolution X.data.S X.time c hc hT)
      (rescaledKernel (Module.finrank ℝ E) X.kernel c X.time) 0 η 1 X.data.basepoint
    apply (isScaleNormalizedAlmostStatic_one_iff _ _ _ _ _).mp
    simpa only [sub_self, mul_zero, hscale] using hst.rescaled hc X.time hT
  have hZ := hbound η hη Z hnewstart hNZ hsplitZ hstaticZ
  rw [(X.parabolicAtPoleComparison c hc hT hab hg).radius] at hZ
  change ENNReal.ofReal η ≤ ENNReal.ofReal (Real.sqrt c) * X.radius at hZ
  rw [hsqrt] at hZ
  calc
    ENNReal.ofReal (η * r) = ENNReal.ofReal r * ENNReal.ofReal η := by
      rw [mul_comm, ENNReal.ofReal_mul hr.le]
    _ ≤ ENNReal.ofReal r * (ENNReal.ofReal r⁻¹ * X.radius) := mul_le_mul_right hZ _
    _ = X.radius := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hr.le, mul_inv_cancel₀ hr.ne',
        ENNReal.ofReal_one, one_mul]

/-- **The unit bound implies the every-scale bound.** The unit bound at budget
`A + 1` is applied at nearby earlier regular poles `τ` at radii `ρ` with
`τ - ρ² = T - r²`; the tests transfer at tolerance `2η`, and continuity of the
curvature radius from the left returns the bound at the original pole. -/
theorem splitStaticRadiusBoundAllScales_of_unit [NeZero (Module.finrank ℝ E)] {k : ℤ}
    (h : ∀ A : ℝ, UnitSplitStaticRadiusBound.{u} E k A) (A : ℝ) :
    SplitStaticRadiusBoundAllScales.{u} E k A := by
  obtain ⟨η₀, hη₀, hbound⟩ := h (A + 1)
  refine ⟨min (1 / 8) (η₀ / 2), lt_min (by norm_num) (by positivity), ?_⟩
  intro δ hδI C r hr hstart0 hN hsplit hstatic
  have hδ : 0 < δ := hδI.1
  have hsmallδ : δ < 1 / 4 := (hδI.2.trans (min_le_left _ _)).trans_lt (by norm_num)
  have hδhalf : δ ≤ η₀ / 2 := hδI.2.trans (min_le_right _ _)
  have h2δ : 2 * δ ≤ η₀ := by linarith only [hδhalf]
  have hε : 2 * δ ∈ Ioo (0 : ℝ) 1 :=
    ⟨mul_pos (by norm_num) hδ, by linarith only [hsmallδ]⟩
  have hδ1 : δ < 1 := by linarith only [hsmallδ]
  have hunit : C.kernelStart ≤ C.time - r ^ 2 := by
    refine hstart0.trans ?_
    have hi : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).mpr hδ1.le
    have hh := mul_le_mul_of_nonneg_right hi (sq_nonneg r)
    simp only [splittingStart]
    linarith only [hh]
  obtain ⟨u, v, hu, hv, hvT, hgeom⟩ :=
    exists_band_for_shiftedPole_at_scale (T := C.time) hδ hsmallδ hr
  have hdom : ∀ᶠ τ in 𝓝[≤] C.time, ∀ t ∈ Icc u v,
      conjugateKernelMeasure C.data.S.base.metric C.kernel τ C.data.basepoint t ≤
        ENNReal.ofReal (3 / 2 : ℝ) •
          conjugateKernelMeasure C.data.S.base.metric C.kernel C.time C.data.basepoint t :=
    C.isKernel.eventually_conjugateKernelMeasure_le_smul_on_compact_band
      (T := C.time) (u := u) (v := v) (weightFactor := 3 / 2)
      (hstart0.trans hu.le) hvT le_rfl
      (by norm_num : (1 : ℝ) < 3 / 2) C.data.basepoint
  have hdomPast := Filter.Eventually.filter_mono
    (nhdsWithin_mono C.time Iio_subset_Iic_self) hdom
  have hOldOrder := splitting_time_order (T := C.time) hδ hδ1 hr
  have hOldStart : splittingStart C.time δ r < C.time := hOldOrder.1.trans hOldOrder.2
  have hTC : C.time ∈ C.domain.carrier := hstatic.time_domain ⟨hOldStart.le, le_rfl⟩
  have hopen : Ioo (splittingStart C.time δ r) C.time ⊆ interior C.domain.carrier :=
    (isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hstatic.time_domain)
  have hcarrierPast : ∀ᶠ τ in 𝓝[<] C.time, τ ∈ C.domain.carrier := by
    filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds hOldStart), self_mem_nhdsWithin]
      with τ hτa hτT
    exact hstatic.time_domain ⟨hτa.le, hτT.le⟩
  have hId : Tendsto (id : ℝ → ℝ) (𝓝[<] C.time) (𝓝[C.domain.carrier] C.time) :=
    tendsto_nhdsWithin_iff.mpr ⟨nhdsWithin_le_nhds, hcarrierPast⟩
  have hRc : ContinuousOn (fun τ => curvatureRadius C.data.S C.data.basepoint τ)
      C.domain.carrier :=
    (continuousOn_curvatureRadius C.data.S C.data.isSolution C.interval C.regular).comp
      (f := fun τ : ℝ => (τ, C.data.basepoint))
      (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht, mem_univ _⟩)
  have hRlim : Tendsto (fun τ => curvatureRadius C.data.S C.data.basepoint τ)
      (𝓝[<] C.time) (𝓝 C.radius) := Filter.Tendsto.comp (hRc C.time hTC) hId
  let cN := C.time - r ^ 2 / 2
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hcN : cN < C.time := by dsimp only [cN]; linarith only [hr2]
  have hscN : C.time - r ^ 2 < cN := by dsimp only [cN]; linarith only [hr2]
  have hNlim : Tendsto (fun τ => pointedNashEntropy C.data.S.base.metric C.kernel
      (C.time - r ^ 2) τ C.data.basepoint) (𝓝[<] C.time)
      (𝓝 (pointedNashEntropy C.data.S.base.metric C.kernel (C.time - r ^ 2) C.time
        C.data.basepoint)) := by
    have hh := pointedNashEntropy_continuousOn_fixed_earlier_time C.isKernel
      hunit hscN C.data.basepoint C.time ⟨hcN.le, le_rfl⟩
    change Tendsto _ (𝓝[Icc cN C.time] C.time) _ at hh
    rw [nhdsWithin_Icc_eq_nhdsLE hcN] at hh
    exact hh.mono_left (nhdsWithin_mono C.time Iio_subset_Iic_self)
  have hNpoint : -(A + 1) < pointedNashEntropy C.data.S.base.metric C.kernel
      (C.time - r ^ 2) C.time C.data.basepoint := by linarith only [hN]
  have hNnear := hNlim.eventually (eventually_gt_nhds hNpoint)
  have hlower : ∀ᶠ τ in 𝓝[<] C.time,
      ENNReal.ofReal (δ * r) ≤ curvatureRadius C.data.S C.data.basepoint τ := by
    filter_upwards [hgeom, hdomPast, hNnear, self_mem_nhdsWithin]
      with τ hgeo hdomτ hNτ hτT
    rcases hgeo with ⟨hρ, hρsq, hbandB, hstartref, hreference⟩
    let ρ := shiftedPoleRadius C.time r τ
    let a := splittingStart τ (2 * δ) ρ
    have horder := splitting_time_order (T := τ) hε.1 hε.2 hρ.1
    have hab : a < τ := horder.1.trans horder.2
    have haOld : splittingStart C.time δ r < a :=
      hu.trans_le ((hbandB ⟨le_rfl, horder.1.le⟩).1)
    have ha : C.kernelStart ≤ a := hstart0.trans haOld.le
    have hJ : Icc a τ ⊆ C.domain.regular := by
      intro t ht
      exact C.regular (hopen ⟨haOld.trans_le ht.1, ht.2.trans_lt hτT⟩)
    have hτC : τ ∈ C.domain.carrier := C.domain.regular_subset (hJ ⟨hab.le, le_rfl⟩)
    have hRefτ : C.time - r ^ 2 < τ := by
      rw [← hreference]
      exact sub_lt_self _ (sq_pos_of_pos hρ.1)
    let Z := C.atRegularPole a τ hab hJ
    have hband : Icc (splittingStart τ (2 * δ) ρ) (splittingEnd τ (2 * δ) ρ) ⊆
        Icc (splittingStart C.time δ r) (splittingEnd C.time δ r) :=
      hbandB.trans (Icc_subset_Icc hu.le hv.le)
    have hdomZ : ∀ t ∈ Icc (splittingStart τ (2 * δ) ρ) (splittingEnd τ (2 * δ) ρ),
        conjugateKernelMeasure C.data.S.base.metric Z.kernel τ C.data.basepoint t ≤
          ENNReal.ofReal (3 / 2 : ℝ) •
            conjugateKernelMeasure C.data.S.base.metric C.kernel C.time C.data.basepoint t := by
      intro t ht
      rw [C.atRegularPole_conjugateKernelMeasure_eq a τ hab hJ ha hτT.le ht.1
        (ht.2.trans_lt horder.2) C.data.basepoint]
      exact hdomτ t (hbandB ht)
    have hbudget : (3 / 2 : ℝ) * δ * r ^ 2 ≤ (2 * δ) * ρ ^ 2 := by
      have hh := mul_le_mul_of_nonneg_left hρsq hε.1.le
      nlinarith only [hh]
    have hsplitZ : IsStronglySplit Z.data.S.base.metric Z.kernel Z.time (2 * δ) ρ
        Z.data.basepoint k :=
      IsStronglySplit.transfer_pole_radius_of_measure_domination (k := k) hsplit Z.isKernel
        le_rfl le_rfl hε hr hρ.1 (by norm_num) hband hdomZ hbudget
    have hstaticZ : IsScaleNormalizedAlmostStatic Z.data.S Z.kernel Z.time (2 * δ) ρ
        Z.data.basepoint :=
      IsScaleNormalizedAlmostStatic.transfer_pole_two_mul_of_measure_domination hstatic
        C.isKernel Z.isKernel hstart0 le_rfl le_rfl le_rfl (by linarith only [hsmallδ])
        hρ.1 hρ.2 hτT.le hband hdomZ
    have hNZ : -(A + 1) ≤ pointedNashEntropy Z.data.S.base.metric Z.kernel
        (Z.time - ρ ^ 2) Z.time Z.data.basepoint := by
      change -(A + 1) ≤ pointedNashEntropy C.data.S.base.metric
        (C.atRegularPole a τ hab hJ).kernel (τ - ρ ^ 2) τ C.data.basepoint
      rw [hreference]
      rw [pointedNashEntropy_eq_of_kernel_row_eq C.data.S.base.metric
        (fun y => C.atRegularPole_kernel_eq a τ hab hJ ha hτT.le hstartref.le hRefτ le_rfl
          C.data.basepoint y)]
      exact hNτ.le
    have hg : MetricFamilyLocallySmoothOn Z.data.S.base.metric Z.kernelStart Z.time :=
      C.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
    have hW := split_radius_lower_of_unit_at_scale hbound ⟨hε.1, h2δ⟩ hρ.1 Z hτC hab hg le_rfl
      hNZ hsplitZ hstaticZ
    have hρr : r ≤ 2 * ρ := by nlinarith only [hρsq, hρ.1, hr]
    calc
      ENNReal.ofReal (δ * r) ≤ ENNReal.ofReal (2 * δ * ρ) :=
        ENNReal.ofReal_le_ofReal (by nlinarith only [mul_le_mul_of_nonneg_left hρr hδ.le])
      _ ≤ Z.radius := hW
  exact ge_of_tendsto hRlim hlower

/-! ## Proposition 17.1 on closed unit sources in every dimension -/

/-- **Proposition 17.1 from its two inputs** (the reduction at TeX lines 6014–6044), in every
dimension: alternative (i) is `Prop_eps_reg_codim_2`, alternative (ii) is the every-scale
static bound at `k = n - 3`. -/
theorem prop171_of_allScales_of_codimTwoGen (hCodim2 : EpsRegCodimTwoDomainStatement.{u} E)
    (hStatic : ∀ A : ℝ,
      SplitStaticRadiusBoundAllScales.{u} E ((Module.finrank ℝ E : ℤ) - 3) A) :
    Prop171Statement.{u} E := by
  intro Y
  obtain ⟨η₀, hη₀, hstatic⟩ := hStatic Y
  obtain ⟨ε₀, hε₀, hsplit⟩ := hCodim2 Y
  refine ⟨min η₀ ε₀, lt_min hη₀ hε₀, fun ε hε X r hr hstart hdom hN halt => ?_⟩
  have hεη : ε ∈ Ioc 0 η₀ := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  have hεε : ε ∈ Ioc 0 ε₀ := ⟨hε.1, hε.2.trans (min_le_right _ _)⟩
  rcases halt with h | ⟨hst, h⟩
  · exact hsplit ε hεε X r hr hstart hdom hN h
  · exact hstatic ε hεη X r hr hstart hN h hst

/-- **Proposition 17.1 on closed unit sources from the unit static bound** and
`Prop_eps_reg_codim_2`, in every positive dimension. -/
theorem prop171_of_unitGen [NeZero (Module.finrank ℝ E)]
    (hCodim2 : EpsRegCodimTwoDomainStatement.{u} E)
    (h : ∀ A : ℝ, UnitSplitStaticRadiusBound.{u} E ((Module.finrank ℝ E : ℤ) - 3) A) :
    Prop171Statement.{u} E :=
  prop171_of_allScales_of_codimTwoGen hCodim2 (splitStaticRadiusBoundAllScales_of_unit h)

/-- **Faithfulness of the child.** Closed-unit Proposition 17.1 gives the unit static bound
at `k = n - 3` (take `r = 1`; literal and scale-normalized staticity agree at `r = 1`). -/
theorem unitSplitStaticRadiusBound_of_prop171 (h : Prop171Statement.{u} E) (A : ℝ) :
    UnitSplitStaticRadiusBound.{u} E ((Module.finrank ℝ E : ℤ) - 3) A := by
  obtain ⟨ε₀, hε₀, hbound⟩ := h A
  refine ⟨ε₀, hε₀, fun η hη X hstart hN hsplit hstatic => ?_⟩
  have hN' : -A ≤ pointedNashEntropy X.data.S.base.metric X.kernel (X.time - 1 ^ 2) X.time
      X.data.basepoint := by
    rw [one_pow]
    exact hN
  have hstatic' := (isScaleNormalizedAlmostStatic_one_iff _ _ _ _ _).mpr hstatic
  have hb := hbound η hη X 1 one_pos hstart hstatic.time_domain hN' (Or.inr ⟨hstatic', hsplit⟩)
  rwa [mul_one] at hb

/-- Given `Prop_eps_reg_codim_2`, the unit static bound at `k = n - 3` for every budget is
equivalent to the closed-unit Proposition 17.1, in every positive dimension. -/
theorem unitSplitStaticRadiusBound_iff_prop171 [NeZero (Module.finrank ℝ E)]
    (hCodim2 : EpsRegCodimTwoDomainStatement.{u} E) :
    (∀ A : ℝ, UnitSplitStaticRadiusBound.{u} E ((Module.finrank ℝ E : ℤ) - 3) A) ↔
      Prop171Statement.{u} E :=
  ⟨prop171_of_unitGen hCodim2, unitSplitStaticRadiusBound_of_prop171⟩

/-! ## The canonical frame -/

/-- **Proposition 17.1 in dimension `n ≥ 1`, canonical frame**, over the three Prop 16.1
children at `n` and the unit static bound over `ℝⁿ` at `k = n - 3`. -/
theorem prop171Gen_of_unitStatic (n : ℕ) [NeZero n]
    (hFlat : CodimTwoFlatLimitScalarStatement.{u} n)
    (hConeLim : CodimTwoConeSliceLimitStatement.{u} n)
    (hDeg : CodimTwoHalfSpaceDegreeStatement.{u} n)
    (hUnit : ∀ A : ℝ,
      UnitSplitStaticRadiusBound.{u} (EuclideanSpace ℝ (Fin n)) ((n : ℤ) - 3) A) :
    Prop171StatementGen.{u} n := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := by rw [hdim]; infer_instance
  have hCodim2 : EpsRegCodimTwoDomainStatement.{u} (EuclideanSpace ℝ (Fin n)) :=
    epsRegCodimTwoDomain_of_native' (nativeCodimTwoRegularity_euclidean n
      (canonicalCodimTwoRegularity_frontier_viaGen hFlat hConeLim hDeg))
  refine prop171CanonicalTransport n (prop171_of_unitGen hCodim2 ?_)
  rw [hdim]
  exact hUnit

/-- **Faithfulness of the child over `ℝⁿ`.** Closed-unit Proposition 17.1 over `ℝⁿ` gives the
unit static bound at `k = n - 3`. -/
theorem unitSplitStaticRadiusBound_euclidean_of_prop171 (n : ℕ)
    (h : Prop171Statement.{u} (EuclideanSpace ℝ (Fin n))) (A : ℝ) :
    UnitSplitStaticRadiusBound.{u} (EuclideanSpace ℝ (Fin n)) ((n : ℤ) - 3) A := by
  have hb := unitSplitStaticRadiusBound_of_prop171 h A
  rwa [finrank_euclideanSpace_fin] at hb

/-! ## Children and headline -/

/-- **Child (the static alternative at unit scale, dimensions `n ≥ 2`, `n ≠ 4`).** For every
entropy budget `A` there is `η₀ > 0` such that a closed unit source over `ℝⁿ` that is strongly
`(n - 3, η, 1)`-split and `(η, 1)`-static with `η ≤ η₀` and `𝒩(1) ≥ -A` has `r_Rm ≥ η`.

*Source and why true.* This is alternative (ii) of `Prop_reg_codim_4` (line 5984) at
`r = 1`, `t₀ = 0`, the normalization of the reduction proof (line 6026); Proposition 17.1 is
stated for every `n`, and `unitSplitStaticRadiusBound_of_prop171` derives this child from the
closed-unit Proposition 17.1 at `ℝⁿ`. The source argument (lines 6014–6044): orientation
double cover, `Prop_NN_almost_constant_selfsimilar`, an `𝔽`-limit whose regular part is the
constant flow on `M'_∞ × ℝ^{n-3}` with `M'_∞` a Ricci-flat cone over a compact link `N²`,
hence flat with `sec_N ≡ 1`, orientable, and of volume `e^{W_∞} vol S² < vol S²`, which is
impossible. For `n ≤ 3` there is no split coordinate (`isStronglySplit_of_nonpos`), and the
content is: static unit sources over `ℝ²`, `ℝ³` are regular at scale `η` (singular sets of
noncollapsed limits have codimension at least four, hence are empty for `n ≤ 3`). -/
def UnitStaticSplitOtherDimensionsStatement : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≠ 4 → ∀ A : ℝ,
    UnitSplitStaticRadiusBound.{u} (EuclideanSpace ℝ (Fin n)) ((n : ℤ) - 3) A

/-- **Headline: Proposition 17.1 in the dimensions `n ≥ 2`, `n ≠ 4`** over the three
geometric children of Proposition 16.1 in those dimensions (`CodimTwoFlatLimitScalarStatement`,
`CodimTwoConeSliceLimitStatement`, `CodimTwoHalfSpaceDegreeStatement`, stated for every `n` in
`CodimTwoAlmostStatic` and `CodimTwoStaticCone`) and the unit static child
`UnitStaticSplitOtherDimensionsStatement`. -/
theorem prop171OtherDimensions_frontier
    (hFlat : ∀ n : ℕ, 2 ≤ n → n ≠ 4 → CodimTwoFlatLimitScalarStatement.{u} n)
    (hConeLim : ∀ n : ℕ, 2 ≤ n → n ≠ 4 → CodimTwoConeSliceLimitStatement.{u} n)
    (hDeg : ∀ n : ℕ, 2 ≤ n → n ≠ 4 → CodimTwoHalfSpaceDegreeStatement.{u} n)
    (hUnit : UnitStaticSplitOtherDimensionsStatement.{u}) :
    Prop171OtherDimensionsStatement.{u} := by
  intro n hn h4
  have : NeZero n := ⟨by omega⟩
  exact prop171Gen_of_unitStatic n (hFlat n hn h4) (hConeLim n hn h4) (hDeg n hn h4)
    (hUnit n hn h4)

end RicciFlow.Bamler.Structure
