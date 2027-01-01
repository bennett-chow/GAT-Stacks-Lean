/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop171StepThreeShiftedRowChildren
import RicciFlow.Bamler.Structure.Prop173NormalizationGen
import RicciFlow.Bamler.Structure.ClosedUnitSourceCovering
import DifferentialGeometry.Topology.Manifold.OrientationCoverOriented

/-! # Proof of `OrientedRegularShiftedRowThreeStatement`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 6016–6024 ("passing to the
orientation double cover") and line 7302 ("without loss of generality `r = 1`, `t₀ = 0`").

`orientedRegularShiftedRowThree` proves the frozen child (a) of
`Prop171StepThreeOrientedRowsChildren.lean` through `orientedRegularShiftedRowThree_of_children`
(`Prop171StepThreeShiftedRowChildren.lean`), proving both of its children:

* (a1) `shiftedRegularRowThree`: the shift to an earlier regular pole. The public generic
  `exists_regular_pole_split_row_kSplit` is a copy of the private
  `exists_regular_pole_split_rowGen` of `Prop173NormalizationGen.lean` (with its band lemma),
  used at `E = ℝⁿ`, `k = n - 3`.
* (a2) `orientedRegularCoverRowThree`: an orientable row is kept; otherwise the row is pulled
  back to the connected orientation double cover by `coverOnRegularSlab`, as in
  `exists_oriented_regular_covered_counterexample` (`RegularOrientedCoverRows.lean`), with the
  tests transferred by `IsStronglySplit.localPullback` and `IsAlmostStatic.localPullback`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
attribute [local instance] DifferentialGeometry.VectorBundle.orientationTopology

section Shift
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- Bands for shifted earlier poles keeping the original reference time `T - 1`
(a copy of the private band lemma of `InteriorSplitStaticCounterexamples`). -/
private theorem exists_fixed_interior_band_for_shifted_polesSR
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

variable [NeZero (Module.finrank ℝ E)]

/-- **Shift step** (public copy of the private `exists_regular_pole_split_rowGen` of
`Prop173NormalizationGen.lean`). A bad row with `k` coordinates and tolerance `δ < 1/4`
gives an actual source on the same original solution, with a regular kernel slab, budget
`A + 1`, `k` strong coordinates and staticity at tolerance `2δ`, and radius below `2δ`. -/
theorem exists_regular_pole_split_row_kSplit {k : ℕ} {A : ℝ}
    (X : UnitSplitStaticSelfsimilarCounterexampleGen.{u} E k A)
    (hsmall : X.tolerance < 1 / 4) :
    ∃ W : ClosedUnitRicciSource.{u} E,
      W.kernelStart ≤ splittingStart W.time (2 * X.tolerance) 1 ∧
      Icc W.kernelStart W.time ⊆ W.domain.regular ∧
      -(A + 1) ≤ W.entropy ∧ W.kSplit k (2 * X.tolerance) ∧
      W.almostStatic (2 * X.tolerance) ∧
      W.radius < ENNReal.ofReal (2 * X.tolerance) := by
  let C := X.source
  let δ := X.tolerance
  have hδ : 0 < δ := X.positive
  have hsmallδ : δ < 1 / 4 := hsmall
  have hstart0 : C.kernelStart ≤ splittingStart C.time δ 1 := X.kernel_start_before
  have hsplit : C.kSplit k δ := X.split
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
    exists_fixed_interior_band_for_shifted_polesSR (T := C.time) hδ hsmallδ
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
      -(A + 1) ≤ W.entropy ∧ W.kSplit k (2 * δ) ∧ W.almostStatic (2 * δ) ∧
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
        Z.data.basepoint (k : ℤ) :=
      IsStronglySplit.transfer_pole_of_measure_domination (k := (k : ℤ)) hsplit Z.isKernel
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
    have hsplitW : W.kSplit k (2 * δ) := by
      change IsStronglySplit (rescaledMetricFamily Z.data.S.base.metric c hc Z.time)
        (rescaledKernel (Module.finrank ℝ E) Z.kernel c Z.time) 0 (2 * δ) 1
        Z.data.basepoint (k : ℤ)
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

end Shift

/-- **Child (a1) proved**: `ShiftedRegularRowThreeStatement` is the shift step at
`E = ℝⁿ`, `k = n - 3`. -/
theorem shiftedRegularRowThree : ShiftedRegularRowThreeStatement.{u} := by
  intro n hn A Z hZ
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  exact exists_regular_pole_split_row_kSplit Z hZ

/-- **Child (a2) proved**: the orientation cover of a regular-slab row (lines 6016–6024).
An orientable row is kept; otherwise the row is pulled back to the connected orientation
double cover with pole `⟨basepoint, standard orientation⟩`. -/
theorem orientedRegularCoverRowThree : OrientedRegularCoverRowThreeStatement.{u} := by
  classical
  intro n hn B η hη W ha hJ hN hs hst hR
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  by_cases ho : Nonempty (ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) W.data.M n)
  · exact ⟨W, ha, hJ, hN, hs, hst, hR, ho⟩
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨by omega⟩
  have hunit : W.kernelStart ≤ W.time - 1 := by
    refine ha.trans ?_
    have hi : 1 ≤ η⁻¹ := (one_le_inv₀ hη.1).mpr hη.2.le
    simp only [splittingStart, one_pow, mul_one]
    linarith only [hi]
  have hab : W.kernelStart < W.time := hunit.trans_lt (sub_lt_self _ one_pos)
  let N := tangentOrientationCover (M := W.data.M) hdim
  let : ChartedSpace (EuclideanSpace ℝ (Fin n)) N := tangentOrientationChartedSpace hdim
  let : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ N := tangentOrientation_isManifold hdim
  let : T2Space N := tangentOrientationCover_t2Space hdim
  let : CompactSpace N := tangentOrientationCover_compactSpace hdim
  let : ConnectedSpace N := tangentOrientationCover_connected_of_nonorientable hdim
    (fun h => ho ((nonempty_manifoldOrientation_iff_exists_compatibleOrientation hdim).mpr h))
  let π := tangentOrientationProjection (M := W.data.M) hdim
  let hp := tangentOrientationProjection_isLocalDiffeomorph (M := W.data.M) hdim
  have hcover : IsCoveringMap π := tangentOrientationProjection_isCoveringMap hdim
  let q : N := ⟨W.data.basepoint,
    ((Module.finBasis ℝ (EuclideanSpace ℝ (Fin n))).reindex (finCongr hdim)).orientation⟩
  let Y := W.coverOnRegularSlab π hp q hab hJ
  have hLift : IsEvolvingHeatKernel (W.data.S.localPullback π hp).base.metric
      W.kernelStart W.time Y.kernel := by
    simpa only [Y, ClosedUnitRicciSource.coverOnRegularSlab] using Y.isKernel
  refine ⟨Y, ha, hJ, hN.trans (W.entropy_le_coverOnRegularSlab π hp q rfl hab hJ hunit),
    ?_, ?_, ?_, ?_⟩
  · change IsStronglySplit (fun t => localPullMetric (W.data.S.base.metric t) π hp)
      Y.kernel W.time η 1 q ((n - 3 : ℕ) : ℤ)
    exact IsStronglySplit.localPullback π hp W.isKernel hLift ha le_rfl hη one_pos hs
  · have hstB : IsAlmostStatic W.data.S W.kernel W.time η 1 (π q) := hst
    simpa only [Y, ClosedUnitRicciSource.almostStatic, ClosedUnitRicciSource.coverOnRegularSlab]
      using IsAlmostStatic.localPullback π hp hstB W.isKernel hLift ha le_rfl
  · rw [W.coverOnRegularSlab_radius π hp hcover q rfl hab hJ]
    exact hR
  · exact exists_manifoldOrientation_of_compatibleOrientation hdim
      (tangentOrientationCanonical hdim) (tangentOrientationCanonical_compatible hdim)

/-- **`OrientedRegularShiftedRowThreeStatement`** (child (a) of
`OrientedNormalizedRowsThreeStatement`, lines 6016–6024 and 7302): shift, then cover. -/
theorem orientedRegularShiftedRowThree : OrientedRegularShiftedRowThreeStatement.{u} :=
  orientedRegularShiftedRowThree_of_children shiftedRegularRowThree orientedRegularCoverRowThree

end RicciFlow.Bamler.Structure
