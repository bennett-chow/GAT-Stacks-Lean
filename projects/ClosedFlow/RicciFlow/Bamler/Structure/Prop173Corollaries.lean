/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173Statement
import RicciFlow.Bamler.Structure.InteriorSplitStaticCounterexamples
import RicciFlow.Bamler.Structure.SelfsimilarGoodScale
import RicciFlow.Bamler.Structure.SelfsimilarScaling
import RicciFlow.Bamler.Structure.SplitStaticRadiusRestriction
import RicciFlow.Bamler.Structure.SplittingStaticRadiusRestriction
import RicciFlow.Bamler.Entropy.NashLowerTransport

/-! # Proposition 17.3 without the selfsimilarity hypothesis

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`. Alternative (ii) of
`Aspt_working_ass` (line ~4581) at `Δ = 3`, `n = 4` and unit scale: strong
`(n-2)`-splitting and staticity with an entropy bound force a curvature radius
bound. The deduction from `Prop_eps_reg_codim_4_weaker` (Proposition 17.3) follows
line ~6040: by `Prop_NN_almost_constant_selfsimilar`, after reducing the radius by
a bounded factor, the pole is also selfsimilar.

Here the bounded factor is the native uniform selfsimilar-scale count
`exists_selfsimilar_scale_in_uniform_interval`. The count needs a regular kernel
slab, so a possibly terminal pole is first moved to nearby earlier regular poles,
exactly as in `exists_interior_pole_counterexample`, and the bound is recovered at
the original pole by continuity of the curvature radius. No hypothesis beyond the
unit statement of Proposition 17.3 is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry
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

/-- **Bamler v2 `Aspt_working_ass` (ii), four-dimensional unit form.** One
tolerance `η₀` works for every closed row with entropy `≥ -A`: two strong
coordinates and staticity at tolerance `η ≤ η₀` force the curvature radius at the
pole to be at least `η`. This is `UnitTwoSplitStaticSelfsimilarRadiusBound`
without the selfsimilarity hypothesis. -/
def UnitTwoSplitStaticRadiusBound (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (A : ℝ) : Prop :=
  ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, ∀ X : ClosedUnitRicciSource.{u} E,
    X.kernelStart ≤ splittingStart X.time η 1 →
    -A ≤ X.entropy → X.twoSplit η → X.almostStatic η →
      ENNReal.ofReal η ≤ X.radius

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Bands for shifted earlier poles keeping the original reference time `T - 1`
(a copy of the private band lemma of `InteriorSplitStaticCounterexamples`). -/
private theorem exists_fixed_interior_band_for_shifted_poles'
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


/-- **Regular-slab step.** On rows whose full kernel slab is regular, the unit
Proposition 17.3 at budget `B` yields a uniform radius bound `κ` for two-split
static rows at every tolerance `δ ≤ δ₁`: choose a selfsimilar scale `ρ ∈ [θ, 1]`,
restrict both tests to `ρ`, rescale `ρ` to one and apply Proposition 17.3. -/
private theorem regular_two_split_static_radius_lower [NeZero (Module.finrank ℝ E)] {B : ℝ}
    (h : UnitTwoSplitStaticSelfsimilarRadiusBound.{u} E B) :
    ∃ κ δ₁ : ℝ, 0 < κ ∧ 0 < δ₁ ∧ δ₁ ≤ κ ∧
      ∀ δ ∈ Ioc 0 δ₁, ∀ W : ClosedUnitRicciSource.{u} E,
        W.kernelStart ≤ splittingStart W.time δ 1 →
        Icc W.kernelStart W.time ⊆ W.domain.regular →
        -B ≤ W.entropy → W.twoSplit δ → W.almostStatic δ →
          ENNReal.ofReal κ ≤ W.radius := by
  obtain ⟨η₀, hη₀, hbound⟩ := h
  let ε := min η₀ (1 / 2)
  have hε : ε ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min hη₀ (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  let θ := (1 / 2 : ℝ) ^ selfsimilarBadScaleBound (Module.finrank ℝ E) B ε (1 / 2)
  have hθ : 0 < θ := pow_pos (by norm_num) _
  have hθ1 : θ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  refine ⟨ε * θ, ε * θ ^ 2, mul_pos hε.1 hθ, mul_pos hε.1 (pow_pos hθ 2), ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_left (by nlinarith only [hθ, hθ1]) hε.1.le
  intro δ hδ W ha hJ hN hsplit hstatic
  have hδ1 : δ < 1 := hstatic.epsilon_lt_one
  have hunit : W.kernelStart ≤ W.time - 1 := by
    refine ha.trans ?_
    have hi : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ.1).mpr hδ1.le
    simp only [splittingStart, one_pow, mul_one]
    linarith only [hi]
  have hab : W.kernelStart < W.time := hunit.trans_lt (sub_lt_self _ one_pos)
  have hT : W.time ∈ W.domain.carrier := W.domain.regular_subset (hJ ⟨hab.le, le_rfl⟩)
  have hg := W.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  obtain ⟨ρ, hρ, hss⟩ := exists_selfsimilar_scale_in_uniform_interval W.data.S
    W.data.isSolution W.isKernel hg le_rfl (Ioo_subset_Icc_self.trans hJ)
    (hJ.trans W.domain.regular_subset) (by simpa only [one_pow] using hunit) hε one_pos
    (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1) W.data.basepoint
    (by simpa only [ClosedUnitRicciSource.entropy, one_pow] using hN)
  rw [mul_one] at hρ
  have hρ0 : 0 < ρ := hθ.trans_le hρ.1
  have hρI : ρ ∈ Ioc (0 : ℝ) 1 := ⟨hρ0, hρ.2⟩
  have hbudget : δ ≤ ε * ρ ^ 2 := hδ.2.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hθ.le hρ.1 2) hε.1.le)
  have hband := splitting_band_subset_of_unit_radius_budget (T := W.time) hδ.1 hε.1 hρI hbudget
  have hstart : W.kernelStart ≤ splittingStart W.time ε ρ :=
    ha.trans ((hband ⟨le_rfl, (splitting_time_order (T := W.time) hε.1 hε.2 hρ0).1.le⟩).1)
  let c := ρ⁻¹ ^ 2
  have hc : 0 < c := pow_pos (inv_pos.mpr hρ0) 2
  have hsqrt : Real.sqrt c = ρ⁻¹ := Real.sqrt_sq (inv_nonneg.mpr hρ0.le)
  have hscale : Real.sqrt c * ρ = 1 := by rw [hsqrt, inv_mul_cancel₀ hρ0.ne']
  let Z := W.parabolicAtPole c hc hT hab hg
  have hnewstart : Z.kernelStart ≤ splittingStart Z.time ε 1 := by
    have hh := mul_le_mul_of_nonneg_left (sub_le_sub_right hstart W.time) hc.le
    have he := splittingStart_rescaled hc W.time W.time ε ρ
    simpa only [sub_self, mul_zero, hscale, ClosedUnitRicciSource.parabolicAtPole,
      Z] using (hh.trans_eq he.symm)
  have hρsq : W.time - 1 ≤ W.time - ρ ^ 2 := by nlinarith only [hρ0, hρ.2]
  have hNold : -B ≤ pointedNashEntropy W.data.S.base.metric W.kernel
      (W.time - ρ ^ 2) W.time W.data.basepoint :=
    pointedNashEntropy_ge_of_reference_le W.data.S W.data.isSolution W.isKernel hg le_rfl
      (Ioo_subset_Icc_self.trans hJ) (hJ.trans W.domain.regular_subset) (NeZero.pos _)
      hunit hρsq (sub_lt_self _ (sq_pos_of_pos hρ0)) W.data.basepoint hN
  have hclock : c * (W.time - ρ ^ 2 - W.time) = -1 := by
    calc
      c * (W.time - ρ ^ 2 - W.time) = -((ρ⁻¹ * ρ) ^ 2) := by dsimp only [c]; ring
      _ = -1 := by rw [inv_mul_cancel₀ hρ0.ne']; norm_num
  have hNZ : -B ≤ Z.entropy := by
    rw [W.parabolicAtPole_entropy_eq c hc hT hab hg (hunit.trans hρsq)
      (sub_lt_self _ (sq_pos_of_pos hρ0)) hclock]
    exact hNold
  have hsplitρ : IsStronglySplit W.data.S.base.metric W.kernel W.time ε ρ W.data.basepoint 2 :=
    IsStronglySplit.restrict_unit_radius hsplit hδ.1 hρI hbudget
  have hsplitZ : Z.twoSplit ε := by
    change IsStronglySplit (rescaledMetricFamily W.data.S.base.metric c hc W.time)
      (rescaledKernel (Module.finrank ℝ E) W.kernel c W.time) 0 ε 1 W.data.basepoint 2
    simpa only [sub_self, mul_zero, hscale] using hsplitρ.rescaled hc W.time hε hρ0
  have hstaticZ : Z.almostStatic ε :=
    W.parabolicAtPole_almostStatic c hc hT hab hg hρ.2 rfl
      (IsAlmostStatic.restrict_radius hstatic hρ0 hρ.2
        (by simpa only [one_pow, mul_one] using hbudget) hε.2)
  have hssZ : Z.almostSelfsimilar ε := by
    change IsAlmostSelfsimilar (parabolicSolution W.data.S W.time c hc hT)
      (rescaledKernel (Module.finrank ℝ E) W.kernel c W.time) 0 ε 1 W.data.basepoint
    simpa only [sub_self, mul_zero, hscale] using
      hss.rescaled W.isKernel hstart le_rfl hc W.time hT
  have hZ := hbound ε ⟨hε.1, min_le_left _ _⟩ Z hnewstart hNZ hsplitZ hstaticZ hssZ
  rw [(W.parabolicAtPoleComparison c hc hT hab hg).radius] at hZ
  change ENNReal.ofReal ε ≤ ENNReal.ofReal (Real.sqrt c) * W.radius at hZ
  rw [hsqrt] at hZ
  have hW : ENNReal.ofReal ρ * ENNReal.ofReal ε ≤ W.radius := by
    calc
      ENNReal.ofReal ρ * ENNReal.ofReal ε ≤
          ENNReal.ofReal ρ * (ENNReal.ofReal ρ⁻¹ * W.radius) :=
        mul_le_mul_right hZ (ENNReal.ofReal ρ)
      _ = W.radius := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hρ0.le, mul_inv_cancel₀ hρ0.ne',
          ENNReal.ofReal_one, one_mul]
  calc
    ENNReal.ofReal (ε * θ) ≤ ENNReal.ofReal (ρ * ε) :=
      ENNReal.ofReal_le_ofReal (by nlinarith only [hρ.1, hε.1])
    _ = ENNReal.ofReal ρ * ENNReal.ofReal ε := ENNReal.ofReal_mul hρ0.le
    _ ≤ W.radius := hW

/-- **Endpoint reduction.** Unit Proposition 17.3 at budget `A + 1` gives the
selfsimilarity-free bound at budget `A`. The pole may be terminal, so it is moved
to earlier regular poles `τ` with the same reference time `T - 1`; the tests
transfer with tolerance `2δ`, the regular-slab step bounds the radius at `τ`, and
continuity of the curvature radius from the left returns the bound at `T`. -/
theorem unitTwoSplitStaticRadiusBound_of_selfsimilar [NeZero (Module.finrank ℝ E)] {A : ℝ}
    (h : UnitTwoSplitStaticSelfsimilarRadiusBound.{u} E (A + 1)) :
    UnitTwoSplitStaticRadiusBound.{u} E A := by
  obtain ⟨κ, δ₁, hκ, hδ₁, hδκ, hreg⟩ := regular_two_split_static_radius_lower h
  refine ⟨min (1 / 8) (δ₁ / 2), lt_min (by norm_num) (by positivity), ?_⟩
  intro δ hδI C hstart0 hN hsplit hstatic
  have hδ : 0 < δ := hδI.1
  have hsmallδ : δ < 1 / 4 := (hδI.2.trans (min_le_left _ _)).trans_lt (by norm_num)
  have hδhalf : δ ≤ δ₁ / 2 := hδI.2.trans (min_le_right _ _)
  have h2δ : 2 * δ ≤ δ₁ := by linarith only [hδhalf]
  have hε : 2 * δ ∈ Ioo (0 : ℝ) 1 :=
    ⟨mul_pos (by norm_num) hδ, by linarith only [hsmallδ]⟩
  have hδ1 : δ < 1 := by linarith only [hsmallδ]
  have hunit : C.kernelStart ≤ C.time - 1 := by
    refine hstart0.trans ?_
    have hi : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).mpr hδ1.le
    simp only [splittingStart, one_pow, mul_one]
    linarith only [hi]
  obtain ⟨u, v, hu, hv, hvT, hgeom⟩ :=
    exists_fixed_interior_band_for_shifted_poles' (T := C.time) hδ hsmallδ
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
  have hOldOrder := splitting_time_order (T := C.time) hδ hδ1 (by norm_num : (0 : ℝ) < 1)
  have hOldStart : splittingStart C.time δ 1 < C.time := hOldOrder.1.trans hOldOrder.2
  have hTC : C.time ∈ C.domain.carrier := hstatic.time_domain ⟨hOldStart.le, le_rfl⟩
  have hopen : Ioo (splittingStart C.time δ 1) C.time ⊆ interior C.domain.carrier :=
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
  let cN := C.time - 1 / 2
  have hcN : cN < C.time := by dsimp only [cN]; linarith
  have hscN : C.time - 1 < cN := by dsimp only [cN]; linarith
  have hNlim : Tendsto (fun τ => pointedNashEntropy C.data.S.base.metric C.kernel
      (C.time - 1) τ C.data.basepoint) (𝓝[<] C.time) (𝓝 C.entropy) := by
    have hh := pointedNashEntropy_continuousOn_fixed_earlier_time C.isKernel
      hunit hscN C.data.basepoint C.time ⟨hcN.le, le_rfl⟩
    change Tendsto _ (𝓝[Icc cN C.time] C.time) (𝓝 C.entropy) at hh
    rw [nhdsWithin_Icc_eq_nhdsLE hcN] at hh
    exact hh.mono_left (nhdsWithin_mono C.time Iio_subset_Iic_self)
  have hNpoint : -(A + 1) < C.entropy := by linarith only [hN]
  have hNnear := hNlim.eventually (eventually_gt_nhds hNpoint)
  have hlower : ∀ᶠ τ in 𝓝[<] C.time,
      ENNReal.ofReal δ ≤ curvatureRadius C.data.S C.data.basepoint τ := by
    filter_upwards [hgeom, hdomPast, hNnear, self_mem_nhdsWithin]
      with τ hgeo hdomτ hNτ hτT
    rcases hgeo with ⟨hr, hrsq, hbandB, hstartref, hreference⟩
    let r := shiftedUnitRadius C.time τ
    let a := splittingStart τ (2 * δ) r
    have horder := splitting_time_order (T := τ) hε.1 hε.2 hr.1
    have hab : a < τ := horder.1.trans horder.2
    have haOld : splittingStart C.time δ 1 < a :=
      hu.trans_le ((hbandB ⟨le_rfl, horder.1.le⟩).1)
    have ha : C.kernelStart ≤ a := hstart0.trans haOld.le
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
    have hbudget : (3 / 2 : ℝ) * δ ≤ (2 * δ) * r ^ 2 := by
      have hh := mul_le_mul_of_nonneg_left hrsq hε.1.le
      nlinarith only [hh]
    have hsplitZ : IsStronglySplit Z.data.S.base.metric Z.kernel Z.time (2 * δ) r
        Z.data.basepoint 2 :=
      IsStronglySplit.transfer_pole_of_measure_domination (k := 2) hsplit Z.isKernel
        le_rfl le_rfl hε hr.1 (by norm_num) hband hdomZ hbudget
    have hstaticZ : IsAlmostStatic Z.data.S Z.kernel Z.time (2 * δ) r Z.data.basepoint :=
      IsAlmostStatic.transfer_pole_two_mul_of_measure_domination hstatic C.isKernel
        Z.isKernel hstart0 le_rfl le_rfl le_rfl (by linarith only [hsmallδ]) hr hτT.le
        hband hdomZ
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
    have hsplitW : W.twoSplit (2 * δ) := by
      change IsStronglySplit (rescaledMetricFamily Z.data.S.base.metric c hc Z.time)
        (rescaledKernel (Module.finrank ℝ E) Z.kernel c Z.time) 0 (2 * δ) 1
        Z.data.basepoint 2
      simpa only [sub_self, mul_zero, hscale] using hsplitZ.rescaled hc Z.time hε hr.1
    have hstaticW : W.almostStatic (2 * δ) :=
      Z.parabolicAtPole_almostStatic c hc hτC hab hg hr.2 rfl hstaticZ
    have hW := hreg (2 * δ) ⟨hε.1, h2δ⟩ W hstartW.le
      (Z.parabolicAtPole_regular_slab c hc hτC hab hg hJ) hNunit hsplitW hstaticW
    rw [(Z.parabolicAtPoleComparison c hc hτC hab hg).radius] at hW
    change ENNReal.ofReal κ ≤ ENNReal.ofReal (Real.sqrt c) * Z.radius at hW
    rw [hsqrt] at hW
    have hr34 : (3 / 4 : ℝ) ≤ r := by nlinarith only [hrsq, hr.1, hr.2]
    have hZ : ENNReal.ofReal r * ENNReal.ofReal κ ≤ Z.radius := by
      calc
        ENNReal.ofReal r * ENNReal.ofReal κ ≤
            ENNReal.ofReal r * (ENNReal.ofReal r⁻¹ * Z.radius) :=
          mul_le_mul_right hW (ENNReal.ofReal r)
        _ = Z.radius := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hr.1.le, mul_inv_cancel₀ hr.1.ne',
            ENNReal.ofReal_one, one_mul]
    calc
      ENNReal.ofReal δ ≤ ENNReal.ofReal (r * κ) :=
        ENNReal.ofReal_le_ofReal (by nlinarith only [hr34, hκ, hδhalf, hδκ])
      _ = ENNReal.ofReal r * ENNReal.ofReal κ := ENNReal.ofReal_mul hr.1.le
      _ ≤ Z.radius := hZ
  exact ge_of_tendsto hRlim hlower

/-- **Proposition 17.3 implies the selfsimilarity-free unit bound** (Bamler III,
proof of `Prop_reg_codim_4`, line ~6040), in dimension four, every entropy
budget. -/
theorem unitTwoSplitStaticRadiusBound_of_prop173 (h : Prop173Statement.{u} E)
    (hdim : Module.finrank ℝ E = 4) (A : ℝ) : UnitTwoSplitStaticRadiusBound.{u} E A := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  exact unitTwoSplitStaticRadiusBound_of_selfsimilar (h hdim (A + 1))

end RicciFlow.Bamler.Structure
