/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173Skeleton
import RicciFlow.Bamler.Structure.Prop173Corollaries

/-! # Normalization of two-split counterexample rows for Proposition 17.3

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Prop_eps_reg_codim_4_weaker` ("without loss of generality `r = 1` and `t_0 = 0`").

The child `TwoSplitInteriorPoleNormalizationStatement` of `Prop173Skeleton` is proved
here without any new analytic input.

1. A possibly terminal bad pole is moved to nearby earlier regular poles with the same
   entropy reference time, exactly as in `exists_interior_pole_counterexample`; the two
   strong coordinates and staticity transfer with tolerance `2δ`, the entropy budget
   becomes `A + 1`, and the radius stays below `2δ`.
2. Selfsimilarity is NOT transported to the shifted pole. Instead, on the regular slab of
   the shifted pole the uniform selfsimilar-scale count
   (`exists_selfsimilar_scale_in_uniform_interval`, the radius adjustment of Bamler III
   via `Prop_NN_almost_constant_selfsimilar`) gives a selfsimilar scale `ρ ∈ [θ(ε), 1]`
   at a prescribed tolerance `ε`; both other tests restrict to `ρ` once
   `2δ ≤ ε θ(ε)²`, and rescaling `ρ` to one keeps the radius below `ε`.
3. Choosing `ε_m = 1 / (m + 4)` and, for each `m`, a row with `δ` small enough gives
   normalized rows with tolerances tending to zero.

Dimension zero is excluded by the Gram error of the two strong coordinates.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- Bands for shifted earlier poles keeping the original reference time `T - 1`
(a copy of the private band lemma of `InteriorSplitStaticCounterexamples`). -/
private theorem exists_fixed_interior_band_for_shifted_poles''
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

/-- **Dimension zero is impossible.** In dimension zero every gradient vanishes, so the
diagonal Gram error of a strong splitting map at unit scale is the full band length
`ε⁻¹ - ε`, which exceeds `ε` once `ε < 1/2`. -/
private theorem false_of_finrank_eq_zero {A : ℝ}
    (Z : UnitTwoSplitStaticSelfsimilarCounterexample.{u} E A)
    (hdim : Module.finrank ℝ E = 0) (hsmall : Z.tolerance < 1 / 2) : False := by
  have : Subsingleton E := Module.finrank_zero_iff.mp hdim
  let C := Z.source
  let ε := Z.tolerance
  have hε : 0 < ε := Z.positive
  obtain ⟨y, hy⟩ := Z.split
  let i₀ : Fin (2 : ℤ).toNat := ⟨0, by decide⟩
  have hgram := hy.gram i₀ i₀
  have horder := splitting_time_order (T := C.time) hε Z.small (by norm_num : (0 : ℝ) < 1)
  have hinner : ∀ t ∈ Icc (splittingStart C.time ε 1) (splittingEnd C.time ε 1),
      (∫⁻ x, ENNReal.ofReal |(C.data.S.base.metric t).inner x
        (gradientFun (C.data.S.base.metric t) (y i₀ t) x)
        (gradientFun (C.data.S.base.metric t) (y i₀ t) x) - (if i₀ = i₀ then 1 else 0)|
        ∂conjugateKernelMeasure C.data.S.base.metric C.kernel C.time C.data.basepoint t) =
        1 := by
    intro t ht
    have := C.isKernel.isProbabilityMeasure_conjugate (Z.kernel_start_before.trans ht.1)
      (ht.2.trans horder.2.le) le_rfl C.data.basepoint
    have hz : ∀ x : C.data.M, gradientFun (C.data.S.base.metric t) (y i₀ t) x = 0 :=
      fun x => Subsingleton.elim (α := E) _ _
    simp only [hz, map_zero, ite_true, zero_sub, abs_neg, abs_one, ENNReal.ofReal_one,
      lintegral_const, measure_univ, one_mul]
  have hval : splittingGramError C.data.S.base.metric C.kernel C.time ε 1 C.data.basepoint
      y i₀ i₀ = ENNReal.ofReal (ε⁻¹ - ε) := by
    unfold splittingGramError
    rw [setLIntegral_congr_fun measurableSet_Icc hinner]
    simp only [inv_one, one_pow, ENNReal.ofReal_one, one_mul, lintegral_const,
      Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc]
    congr 1
    simp only [splittingStart, splittingEnd, one_pow, mul_one]
    ring
  change splittingGramError C.data.S.base.metric C.kernel C.time ε 1 C.data.basepoint
      y i₀ i₀ ≤ ENNReal.ofReal ε at hgram
  rw [hval, ENNReal.ofReal_le_ofReal_iff hε.le] at hgram
  have hinv : 2 < ε⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) hε]
    linarith only [hsmall]
  linarith only [hgram, hinv, hsmall]

variable [NeZero (Module.finrank ℝ E)]

/-- **Shift step.** A bad row with tolerance `δ < 1/4` gives an actual source on the
same original solution, with a regular kernel slab, budget `A + 1`, two strong
coordinates and staticity at tolerance `2δ`, and radius below `2δ`. The pole is moved
to an earlier regular pole keeping the entropy reference time `T - 1`, as in
`exists_interior_pole_counterexample`. -/
private theorem exists_regular_pole_two_split_row {A : ℝ}
    (X : UnitTwoSplitStaticSelfsimilarCounterexample.{u} E A)
    (hsmall : X.tolerance < 1 / 4) :
    ∃ W : ClosedUnitRicciSource.{u} E,
      W.kernelStart ≤ splittingStart W.time (2 * X.tolerance) 1 ∧
      Icc W.kernelStart W.time ⊆ W.domain.regular ∧
      -(A + 1) ≤ W.entropy ∧ W.twoSplit (2 * X.tolerance) ∧
      W.almostStatic (2 * X.tolerance) ∧
      W.radius < ENNReal.ofReal (2 * X.tolerance) := by
  let C := X.source
  let δ := X.tolerance
  have hδ : 0 < δ := X.positive
  have hsmallδ : δ < 1 / 4 := hsmall
  have hstart0 : C.kernelStart ≤ splittingStart C.time δ 1 := X.kernel_start_before
  have hsplit : C.twoSplit δ := X.split
  have hstatic : C.almostStatic δ := X.static
  have hε : 2 * δ ∈ Ioo (0 : ℝ) 1 :=
    ⟨mul_pos (by norm_num) hδ, by linarith only [hsmallδ]⟩
  have hδ1 : δ < 1 := by linarith only [hsmallδ]
  have hunit : C.kernelStart ≤ C.time - 1 := by
    refine hstart0.trans ?_
    have hi : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).mpr hδ1.le
    simp only [splittingStart, one_pow, mul_one]
    linarith only [hi]
  obtain ⟨u, v, hu, hv, hvT, hgeom⟩ :=
    exists_fixed_interior_band_for_shifted_poles'' (T := C.time) hδ hsmallδ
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
  have hRpoint : C.radius < ENNReal.ofReal ((3 / 2 : ℝ) * δ) :=
    X.bad_radius.trans
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [hδ]))
  have hRnear := hRlim.eventually (eventually_lt_nhds hRpoint)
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
  have hNpoint : -(A + 1) < C.entropy := by linarith only [X.entropy_lower]
  have hNnear := hNlim.eventually (eventually_gt_nhds hNpoint)
  have hproduce : ∀ᶠ τ in 𝓝[<] C.time, ∃ W : ClosedUnitRicciSource.{u} E,
      W.kernelStart ≤ splittingStart W.time (2 * δ) 1 ∧
      Icc W.kernelStart W.time ⊆ W.domain.regular ∧
      -(A + 1) ≤ W.entropy ∧ W.twoSplit (2 * δ) ∧ W.almostStatic (2 * δ) ∧
      W.radius < ENNReal.ofReal (2 * δ) := by
    filter_upwards [hgeom, hdomPast, hRnear, hNnear, self_mem_nhdsWithin]
      with τ hgeo hdomτ hRτ hNτ hτT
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
    have hr34 : (3 / 4 : ℝ) < r := by nlinarith only [hrsq, hr.1]
    have hRphysical : Z.radius < ENNReal.ofReal ((2 * δ) * r) := by
      apply hRτ.trans
      apply (ENNReal.ofReal_lt_ofReal_iff (mul_pos hε.1 hr.1)).mpr
      nlinarith only [mul_pos hε.1 (sub_pos.mpr hr34)]
    have hbadW : W.radius < ENNReal.ofReal (2 * δ) := by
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
    exact ⟨W, hstartW.le, Z.parabolicAtPole_regular_slab c hc hτC hab hg hJ, hNunit,
      hsplitW, hstaticW, hbadW⟩
  obtain ⟨τ, hτ⟩ := hproduce.exists
  exact hτ

/-- The uniform selfsimilar-scale fraction at entropy budget `B` and tolerance `ε`. -/
private def normalizationScaleFraction (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (B ε : ℝ) : ℝ :=
  (1 / 2 : ℝ) ^ selfsimilarBadScaleBound (Module.finrank ℝ E) B ε (1 / 2)

/-- **Selfsimilar-scale step.** On a source with regular kernel slab, budget `B`, two
strong coordinates and staticity at tolerance `η`, and radius below `η`, every
tolerance `ε ∈ (0,1)` with `η ≤ ε θ²` (`θ` the uniform selfsimilar-scale fraction)
yields a normalized source at pole time `0` with all three tests at tolerance `ε` and
radius below `ε`: a selfsimilar scale `ρ ∈ [θ, 1]` is rescaled to one. -/
private theorem exists_normalized_row_of_regular {B η ε : ℝ}
    (W : ClosedUnitRicciSource.{u} E) (hη : 0 < η) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hbudget₀ : η ≤ ε * normalizationScaleFraction E B ε ^ 2)
    (ha : W.kernelStart ≤ splittingStart W.time η 1)
    (hJ : Icc W.kernelStart W.time ⊆ W.domain.regular)
    (hN : -B ≤ W.entropy) (hsplit : W.twoSplit η) (hstatic : W.almostStatic η)
    (hR : W.radius < ENNReal.ofReal η) :
    ∃ (X : ClosedUnitRicciSource.{u} E) (y : Fin 2 → ℝ → X.data.M → ℝ),
      X.time = 0 ∧ X.kernelStart ≤ splittingStart 0 ε 1 ∧
      Icc X.kernelStart 0 ⊆ X.domain.regular ∧ -B ≤ X.entropy ∧
      IsStrongSplittingMap X.data.S.base.metric X.kernel 0 ε 1 X.data.basepoint y ∧
      IsAlmostSelfsimilar X.data.S X.kernel 0 ε 1 X.data.basepoint ∧
      X.almostStatic ε ∧ X.radius < ENNReal.ofReal ε := by
  let θ := normalizationScaleFraction E B ε
  have hθ : 0 < θ := pow_pos (by norm_num) _
  have hθ1 : θ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hη1 : η < 1 := hstatic.epsilon_lt_one
  have hunit : W.kernelStart ≤ W.time - 1 := by
    refine ha.trans ?_
    have hi : 1 ≤ η⁻¹ := (one_le_inv₀ hη).mpr hη1.le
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
  change θ ≤ ρ ∧ ρ ≤ 1 at hρ
  have hρ0 : 0 < ρ := hθ.trans_le hρ.1
  have hρI : ρ ∈ Ioc (0 : ℝ) 1 := ⟨hρ0, hρ.2⟩
  have hbudget : η ≤ ε * ρ ^ 2 := hbudget₀.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hθ.le hρ.1 2) hε.1.le)
  have hband := splitting_band_subset_of_unit_radius_budget (T := W.time) hη hε.1 hρI hbudget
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
    IsStronglySplit.restrict_unit_radius hsplit hη hρI hbudget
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
  have hηρ : η ≤ ε * ρ := by
    have hh := mul_le_mul_of_nonneg_left hρ.2 (mul_pos hε.1 hρ0).le
    nlinarith only [hh, hbudget]
  have hbadZ : Z.radius < ENNReal.ofReal ε := by
    rw [(W.parabolicAtPoleComparison c hc hT hab hg).radius]
    change ENNReal.ofReal (Real.sqrt c) * W.radius < ENNReal.ofReal ε
    rw [hsqrt]
    have hh : ENNReal.ofReal ρ⁻¹ * W.radius < ENNReal.ofReal ρ⁻¹ * ENNReal.ofReal η := by
      simpa only [mul_comm] using ENNReal.mul_lt_mul_left
        (ENNReal.ofReal_pos.mpr (inv_pos.mpr hρ0)).ne' ENNReal.ofReal_ne_top hR
    apply hh.trans_le
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hρ0.le)]
    apply ENNReal.ofReal_le_ofReal
    rw [inv_mul_le_iff₀ hρ0]
    linarith only [hηρ]
  obtain ⟨y, hy⟩ := hsplitZ
  exact ⟨Z, y, rfl, hnewstart, W.parabolicAtPole_regular_slab c hc hT hab hg hJ, hNZ, hy,
    hssZ, hstaticZ, hbadZ⟩

omit [NeZero (Module.finrank ℝ E)] in
/-- **Normalization of two-split counterexample rows** (child
`TwoSplitInteriorPoleNormalizationStatement` of `Prop173Skeleton`). Bamler III, proof of
`Prop_eps_reg_codim_4_weaker`, "without loss of generality `r = 1` and `t_0 = 0`".
Proved without any further input: rows are moved to earlier regular poles, and
selfsimilarity is regained at the new pole by the uniform selfsimilar-scale count
instead of being transported. -/
theorem twoSplitInteriorPoleNormalization :
    TwoSplitInteriorPoleNormalizationStatement.{u} E := by
  intro A Z hZ
  by_cases hdim : Module.finrank ℝ E = 0
  · obtain ⟨i, hi⟩ := (hZ.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
    exact (false_of_finrank_eq_zero (Z i) hdim hi).elim
  have : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
  let ε : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 4)
  have hεpos (m : ℕ) : 0 < ε m := by positivity
  have hε14 (m : ℕ) : ε m ≤ 1 / 4 := by
    dsimp only [ε]
    gcongr
    linarith only [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hεI (m : ℕ) : ε m ∈ Ioo (0 : ℝ) 1 := ⟨hεpos m, (hε14 m).trans_lt (by norm_num)⟩
  have hrow (m : ℕ) : ∃ (X : ClosedUnitRicciSource.{u} E) (y : Fin 2 → ℝ → X.data.M → ℝ),
      X.time = 0 ∧ X.kernelStart ≤ splittingStart 0 (ε m) 1 ∧
      Icc X.kernelStart 0 ⊆ X.domain.regular ∧ -(A + 1) ≤ X.entropy ∧
      IsStrongSplittingMap X.data.S.base.metric X.kernel 0 (ε m) 1 X.data.basepoint y ∧
      IsAlmostSelfsimilar X.data.S X.kernel 0 (ε m) 1 X.data.basepoint ∧
      X.almostStatic (ε m) ∧ X.radius < ENNReal.ofReal (ε m) := by
    let b := min (1 / 4) (ε m * normalizationScaleFraction E (A + 1) (ε m) ^ 2 / 2)
    have hb : 0 < b := lt_min (by norm_num)
      (by have := pow_pos (pow_pos (by norm_num : (0 : ℝ) < 1 / 2)
        (selfsimilarBadScaleBound (Module.finrank ℝ E) (A + 1) (ε m) (1 / 2))) 2
          unfold normalizationScaleFraction; positivity)
    obtain ⟨i, hi⟩ := (hZ.eventually (eventually_lt_nhds hb)).exists
    have hi14 : (Z i).tolerance < 1 / 4 := hi.trans_le (min_le_left _ _)
    have hi2 : 2 * (Z i).tolerance ≤ ε m * normalizationScaleFraction E (A + 1) (ε m) ^ 2 := by
      have := hi.le.trans (min_le_right _ _)
      linarith only [this]
    obtain ⟨W, ha, hJ, hN, hsplit, hstatic, hR⟩ := exists_regular_pole_two_split_row (Z i) hi14
    exact exists_normalized_row_of_regular W (mul_pos two_pos (Z i).positive) (hεI m) hi2
      ha hJ hN hsplit hstatic hR
  choose X y htime hstart hreg hN hsplit hss hstatic hR using hrow
  have hlim : Tendsto ε atTop (𝓝 0) := by
    have hh : Tendsto (fun m : ℕ => (m : ℝ) + 4) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa only [ε] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hh
  refine ⟨X, ε, y, ⟨htime, hεpos, hlim, hε14, hstart, hreg, hN, hsplit, hss, hstatic⟩, hR⟩

end RicciFlow.Bamler.Structure
