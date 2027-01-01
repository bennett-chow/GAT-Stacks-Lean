/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173EveryScale
import RicciFlow.Bamler.Structure.Prop173WorkingAssumptionTwo
import RicciFlow.Bamler.Structure.Prop17ConeChartsReduction

/-! # Proposition 17.1 (`Prop_reg_codim_4`) and Corollary 17.2 (`Cor_working_ass_holds`)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Prop_reg_codim_4` (line 5984),
`Cor_working_ass_holds` (line 5996) and the reduction proof (lines 6014–6044).

`Prop171Statement` records `Prop_reg_codim_4` on the closed unit sources of this
directory, in exactly the shape of `WorkingAssumptionStatement E 4`: strong
`(n - 1, ε, r)`-splitting, or scale-normalized `(ε, r)`-staticity with strong
`(n - 3, ε, r)`-splitting, force `r_Rm ≥ ε r`. Corollary 17.2 is then integer
arithmetic on the split dimensions (`workingAssumptionFour_of_prop171`).

The reduction proof treats the first alternative by `Prop_eps_reg_codim_2`
(`EpsRegCodimTwoDomainStatement`) and the second, in dimension four, by the
one-coordinate static radius bound at every scale. That every-scale bound is
deduced here from the unit bound `UnitOneSplitStaticRadiusBound` exactly as in
`Prop173EveryScale` (earlier shifted regular poles and parabolic rescaling). The
unit bound itself (the orientation, selfsimilarity and cone-link argument) is a
hypothesis here; `prop171_of_oriented_cone_charts_production` takes it from the
cone-chart producer of `Prop17ConeChartsReduction`.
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

/-- **Bamler III, `Prop_reg_codim_4`** (Proposition 17.1), on closed unit sources, for
every scale `r` and every tolerance below the threshold: strong `(n - 1, ε, r)`-splitting,
or scale-normalized `(ε, r)`-staticity and strong `(n - 3, ε, r)`-splitting, give
`r_Rm ≥ ε r`. Hypotheses as in `WorkingAssumptionStatement`. -/
def Prop171Statement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ Y : ℝ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioc 0 ε₀, ∀ X : ClosedUnitRicciSource.{u} E,
    ∀ r : ℝ, 0 < r → X.kernelStart ≤ splittingStart X.time ε r →
    Icc (splittingStart X.time ε r) X.time ⊆ X.domain.carrier →
    -Y ≤ pointedNashEntropy X.data.S.base.metric X.kernel (X.time - r ^ 2) X.time
      X.data.basepoint →
    (IsStronglySplit X.data.S.base.metric X.kernel X.time ε r X.data.basepoint
        ((Module.finrank ℝ E : ℤ) - 1) ∨
      (IsScaleNormalizedAlmostStatic X.data.S X.kernel X.time ε r X.data.basepoint ∧
        IsStronglySplit X.data.S.base.metric X.kernel X.time ε r X.data.basepoint
          ((Module.finrank ℝ E : ℤ) - 3))) →
    ENNReal.ofReal (ε * r) ≤ X.radius

/-- **Bamler III, `Cor_working_ass_holds`** (Corollary 17.2): Proposition 17.1 gives the
working assumption at `Δ = 4`, in every dimension. -/
theorem workingAssumptionFour_of_prop171 (h : Prop171Statement.{u} E) :
    WorkingAssumptionStatement.{u} E 4 := by
  intro Y
  obtain ⟨ε₀, hε₀, hbound⟩ := h Y
  refine ⟨ε₀, hε₀, fun ε hε X r hr hstart hdom hN halt => hbound ε hε X r hr hstart hdom hN ?_⟩
  rcases halt with h1 | ⟨hst, h3⟩
  · exact Or.inl (h1.mono_dimension (by push_cast; omega))
  · exact Or.inr ⟨hst, h3.mono_dimension (by push_cast; omega)⟩

/-- **Bamler v2 `Prop_reg_codim_4` (ii), four-dimensional every-scale form.**
One tolerance `η₀` works for every closed row with `𝒩(r²) ≥ -A` at every radius
`r > 0`: strong `(1, η, r)`-splitting and scale-normalized `(η, r)`-staticity at
tolerance `η ≤ η₀` force `r_Rm ≥ η r` at the pole. At `r = 1` the hypotheses are
those of `UnitOneSplitStaticRadiusBound`. -/
def OneSplitStaticRadiusBoundAllScales (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (A : ℝ) : Prop :=
  ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, ∀ X : ClosedUnitRicciSource.{u} E, ∀ r : ℝ, 0 < r →
    X.kernelStart ≤ splittingStart X.time η r →
    -A ≤ pointedNashEntropy X.data.S.base.metric X.kernel (X.time - r ^ 2) X.time
      X.data.basepoint →
    IsStronglySplit X.data.S.base.metric X.kernel X.time η r X.data.basepoint 1 →
    IsScaleNormalizedAlmostStatic X.data.S X.kernel X.time η r X.data.basepoint →
      ENNReal.ofReal (η * r) ≤ X.radius

/-- The radius of an earlier pole keeping the reference time `T - r²`. -/
private def oneShiftedRadius (T r τ : ℝ) : ℝ := Real.sqrt (τ - (T - r ^ 2))

/-- Bands for shifted earlier poles keeping the reference time `T - r²`
(the scale-`r` form of the band lemma of `Prop173Corollaries`). -/
private theorem exists_band_for_oneShifted_poles_at_scale
    {T δ r : ℝ} (hδ : 0 < δ) (hsmall : δ < 1 / 4) (hr : 0 < r) :
    ∃ u v : ℝ, splittingStart T δ r < u ∧ v < splittingEnd T δ r ∧ v < T ∧
      ∀ᶠ τ in 𝓝[<] T,
        oneShiftedRadius T r τ ∈ Ioc (0 : ℝ) r ∧
        (3 / 4 : ℝ) * r ^ 2 ≤ oneShiftedRadius T r τ ^ 2 ∧
        Icc (splittingStart τ (2 * δ) (oneShiftedRadius T r τ))
            (splittingEnd τ (2 * δ) (oneShiftedRadius T r τ)) ⊆ Icc u v ∧
        splittingStart τ (2 * δ) (oneShiftedRadius T r τ) < T - r ^ 2 ∧
        τ - oneShiftedRadius T r τ ^ 2 = T - r ^ 2 := by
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
  have hrT : oneShiftedRadius T r T = r := by
    simp only [oneShiftedRadius, sub_sub_cancel, Real.sqrt_sq hr.le]
  have hstartref : splittingStart T (2 * δ) r < T - r ^ 2 := by
    have hh := (one_lt_inv₀ hε.1).mpr hε.2
    simp only [splittingStart]
    nlinarith only [hh, hr2]
  have hscont : Continuous (fun τ => splittingStart τ (2 * δ) (oneShiftedRadius T r τ)) := by
    unfold splittingStart oneShiftedRadius
    fun_prop
  have hecont : Continuous (fun τ => splittingEnd τ (2 * δ) (oneShiftedRadius T r τ)) := by
    unfold splittingEnd oneShiftedRadius
    fun_prop
  have hsnear : ∀ᶠ τ in 𝓝 T, u < splittingStart τ (2 * δ) (oneShiftedRadius T r τ) :=
    hscont.continuousAt.eventually (eventually_gt_nhds (by simpa only [hrT] using hu.2))
  have henear : ∀ᶠ τ in 𝓝 T, splittingEnd τ (2 * δ) (oneShiftedRadius T r τ) < v :=
    hecont.continuousAt.eventually (eventually_lt_nhds (by simpa only [hrT] using hv.1))
  have hrefnear : ∀ᶠ τ in 𝓝 T, splittingStart τ (2 * δ) (oneShiftedRadius T r τ) < T - r ^ 2 :=
    hscont.continuousAt.eventually (eventually_lt_nhds (by simpa only [hrT] using hstartref))
  refine ⟨u, v, hu.1, hv.2, hvT, ?_⟩
  filter_upwards [nhdsWithin_le_nhds hsnear, nhdsWithin_le_nhds henear,
    nhdsWithin_le_nhds hrefnear,
    nhdsWithin_le_nhds (eventually_gt_nhds
      (sub_lt_self T (by positivity : (0 : ℝ) < r ^ 2 / 4))), self_mem_nhdsWithin]
    with τ hsτ heτ hrefτ hnearτ hτT
  change τ < T at hτT
  have harg : 0 < τ - (T - r ^ 2) := by linarith only [hnearτ, hr2]
  have hrpos : 0 < oneShiftedRadius T r τ := Real.sqrt_pos.mpr harg
  have hrsq : oneShiftedRadius T r τ ^ 2 = τ - (T - r ^ 2) := Real.sq_sqrt harg.le
  have hrle : oneShiftedRadius T r τ ≤ r := by
    calc
      oneShiftedRadius T r τ ≤ Real.sqrt (r ^ 2) :=
        Real.sqrt_le_sqrt (by linarith only [hτT])
      _ = r := Real.sqrt_sq hr.le
  refine ⟨⟨hrpos, hrle⟩, ?_, Icc_subset_Icc hsτ.le heτ.le, hrefτ, ?_⟩
  · linarith only [hrsq, hnearτ]
  · linarith only [hrsq]

/-- **Smooth-slab rescaling step.** When the supplied kernel slab is locally
smooth, the unit bound applies after rescaling the radius `r` to one. -/
private theorem oneSplit_radius_lower_of_unit_at_scale [NeZero (Module.finrank ℝ E)] {B η₀ : ℝ}
    (hbound : ∀ η ∈ Ioc 0 η₀, ∀ X : ClosedUnitRicciSource.{u} E,
      X.kernelStart ≤ splittingStart X.time η 1 →
      -B ≤ X.entropy → X.oneSplit η → X.almostStatic η → ENNReal.ofReal η ≤ X.radius)
    {η r : ℝ} (hη : η ∈ Ioc 0 η₀) (hr : 0 < r) (X : ClosedUnitRicciSource.{u} E)
    (hT : X.time ∈ X.domain.carrier) (hab : X.kernelStart < X.time)
    (hg : MetricFamilyLocallySmoothOn X.data.S.base.metric X.kernelStart X.time)
    (ha : X.kernelStart ≤ splittingStart X.time η r)
    (hN : -B ≤ pointedNashEntropy X.data.S.base.metric X.kernel (X.time - r ^ 2) X.time
      X.data.basepoint)
    (hsplit : IsStronglySplit X.data.S.base.metric X.kernel X.time η r X.data.basepoint 1)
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
  have hsplitZ : Z.oneSplit η := by
    change IsStronglySplit (rescaledMetricFamily X.data.S.base.metric c hc X.time)
      (rescaledKernel (Module.finrank ℝ E) X.kernel c X.time) 0 η 1 X.data.basepoint 1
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
theorem oneSplitStaticRadiusBoundAllScales_of_unit [NeZero (Module.finrank ℝ E)]
    (h : ∀ A : ℝ, UnitOneSplitStaticRadiusBound.{u} E A) (A : ℝ) :
    OneSplitStaticRadiusBoundAllScales.{u} E A := by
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
    exists_band_for_oneShifted_poles_at_scale (T := C.time) hδ hsmallδ hr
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
    let ρ := oneShiftedRadius C.time r τ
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
        Z.data.basepoint 1 :=
      IsStronglySplit.transfer_pole_radius_of_measure_domination (k := 1) hsplit Z.isKernel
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
    have hW := oneSplit_radius_lower_of_unit_at_scale hbound ⟨hε.1, h2δ⟩ hρ.1 Z hτC hab hg le_rfl
      hNZ hsplitZ hstaticZ
    have hρr : r ≤ 2 * ρ := by nlinarith only [hρsq, hρ.1, hr]
    calc
      ENNReal.ofReal (δ * r) ≤ ENNReal.ofReal (2 * δ * ρ) :=
        ENNReal.ofReal_le_ofReal (by nlinarith only [mul_le_mul_of_nonneg_left hρr hδ.le])
      _ ≤ Z.radius := hW
  exact ge_of_tendsto hRlim hlower

/-- **Proposition 17.1 from its two inputs** (the reduction at TeX lines 6014–6044), in
dimension four: alternative (i) is `Prop_eps_reg_codim_2`, and alternative (ii), with
`n - 3 = 1`, is the every-scale one-coordinate static radius bound. -/
theorem prop171_of_allScales_of_codimTwo (hdim : Module.finrank ℝ E = 4)
    (hCodim2 : EpsRegCodimTwoDomainStatement.{u} E)
    (hOne : ∀ A : ℝ, OneSplitStaticRadiusBoundAllScales.{u} E A) :
    Prop171Statement.{u} E := by
  intro Y
  obtain ⟨η₀, hη₀, hstatic⟩ := hOne Y
  obtain ⟨ε₀, hε₀, hsplit⟩ := hCodim2 Y
  refine ⟨min η₀ ε₀, lt_min hη₀ hε₀, fun ε hε X r hr hstart hdom hN halt => ?_⟩
  have hεη : ε ∈ Ioc 0 η₀ := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  have hεε : ε ∈ Ioc 0 ε₀ := ⟨hε.1, hε.2.trans (min_le_right _ _)⟩
  rcases halt with h | ⟨hst, h⟩
  · exact hsplit ε hεε X r hr hstart hdom hN h
  · have hk : (Module.finrank ℝ E : ℤ) - 3 = 1 := by rw [hdim]; norm_num
    exact hstatic ε hεη X r hr hstart hN (by rw [← hk]; exact h) hst

/-- **Proposition 17.1 from the unit one-coordinate static bound** and
`Prop_eps_reg_codim_2`, in dimension four. -/
theorem prop171_of_unit (hdim : Module.finrank ℝ E = 4)
    (hCodim2 : EpsRegCodimTwoDomainStatement.{u} E)
    (h : ∀ A : ℝ, UnitOneSplitStaticRadiusBound.{u} E A) : Prop171Statement.{u} E := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  exact prop171_of_allScales_of_codimTwo hdim hCodim2
    (oneSplitStaticRadiusBoundAllScales_of_unit h)

/-- **Corollary 17.2 from the unit one-coordinate static bound** and
`Prop_eps_reg_codim_2`, in dimension four. -/
theorem workingAssumptionFour_of_unit (hdim : Module.finrank ℝ E = 4)
    (hCodim2 : EpsRegCodimTwoDomainStatement.{u} E)
    (h : ∀ A : ℝ, UnitOneSplitStaticRadiusBound.{u} E A) :
    WorkingAssumptionStatement.{u} E 4 :=
  workingAssumptionFour_of_prop171 (prop171_of_unit hdim hCodim2 h)

/-- Given `Prop_eps_reg_codim_2` in dimension four, the unit one-coordinate static bound
at every budget is equivalent to Proposition 17.1. -/
theorem unitOneSplitStaticRadiusBound_iff_prop171 (hdim : Module.finrank ℝ E = 4)
    (hCodim2 : EpsRegCodimTwoDomainStatement.{u} E) :
    (∀ A : ℝ, UnitOneSplitStaticRadiusBound.{u} E A) ↔ Prop171Statement.{u} E :=
  ⟨prop171_of_unit hdim hCodim2, fun h A =>
    unitOneSplitStaticRadiusBound_of_workingAssumption_four hdim
      (workingAssumptionFour_of_prop171 h) A⟩

/-- **Proposition 17.1 from the oriented cone-chart producer** of
`Prop17ConeChartsReduction` and `Prop_eps_reg_codim_2`, in dimension four. -/
theorem prop171_of_oriented_cone_charts_production (hdim : Module.finrank ℝ E = 4)
    (hCodim2 : EpsRegCodimTwoDomainStatement.{u} E)
    (hcharts : UnitOneSplitStaticOrientedConeChartsProduction.{max u uE} E) :
    Prop171Statement.{u} E :=
  prop171_of_unit hdim hCodim2
    (unitOneSplitStaticRadiusBound_of_oriented_cone_charts_production hdim hcharts)

/-- **Corollary 17.2 from the oriented cone-chart producer** and
`Prop_eps_reg_codim_2`, in dimension four. -/
theorem workingAssumptionFour_of_oriented_cone_charts_production
    (hdim : Module.finrank ℝ E = 4) (hCodim2 : EpsRegCodimTwoDomainStatement.{u} E)
    (hcharts : UnitOneSplitStaticOrientedConeChartsProduction.{max u uE} E) :
    WorkingAssumptionStatement.{u} E 4 :=
  workingAssumptionFour_of_prop171 (prop171_of_oriented_cone_charts_production hdim hCodim2
    hcharts)

end RicciFlow.Bamler.Structure
