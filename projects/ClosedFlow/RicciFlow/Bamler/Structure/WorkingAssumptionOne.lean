/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WorkingAssumption
import RicciFlow.Bamler.Structure.Prop171OtherDimensionsProof
import RicciFlow.Bamler.Structure.CanonicalSplittingRegularityGeneric
import RicciFlow.Bamler.Structure.ClosedPastThreeSplitRegularityNoExtension
import RicciFlow.Bamler.Structure.StrongSplittingGoodEntropyScale
import RicciFlow.Bamler.Structure.WeakSplittingDimensionBound
import RicciFlow.Bamler.Structure.ClosedUnitSourceRegularPole

/-! # The working assumption at `Δ = 1`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Assumption `Aspt_working_ass` at
`Δ = 1` (the base case stated after line 4595), on closed unit sources in the model `E`.

The argument is that of `canonicalSplittingRegularity_one`, carried out in the model `E`
directly (no model transport) and on the closed unit sources, whose pole time may be a
final, non-regular time of the domain:

* alternative (i) asks for `n + 2` strong coordinates; at a nearby earlier regular pole the
  splitting transfers (`IsStronglySplit.transfer_pole_radius_of_measure_domination`) and the
  weak-splitting dimension bound excludes it;
* alternative (ii) asks for scale-normalized staticity and `n` strong coordinates. At unit
  scale on a regular kernel slab, the good entropy scale of
  `exists_pos_strongSplitting_good_entropy_scale` and Bamler I, Theorem 10.2
  (`exists_entropy_regularity_scale_model`) on the cut domain of regular times give the
  radius bound; every scale follows by the earlier-regular-pole and rescaling argument of
  `splitStaticRadiusBoundAllScales_of_unit`, copied here because its unit hypothesis is
  only ever applied to sources with regular kernel slabs.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Bamler.Entropy RicciFlow.Bamler.Regularity
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The unit-scale static alternative with `k` split coordinates, on sources whose
supplied kernel slab consists of regular times. -/
def RegularSlabUnitSplitStaticRadiusBound (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℤ) (A : ℝ) : Prop :=
  ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, ∀ X : ClosedUnitRicciSource.{u} E,
    Icc X.kernelStart X.time ⊆ X.domain.regular →
    X.kernelStart ≤ splittingStart X.time η 1 →
    -A ≤ X.entropy →
    IsStronglySplit X.data.S.base.metric X.kernel X.time η 1 X.data.basepoint k →
    X.almostStatic η →
      ENNReal.ofReal η ≤ X.radius

/-! ## The unit static bound on regular slabs -/

/-- **Unit static bound with `n` strong coordinates on a regular kernel slab.** -/
theorem regularSlabUnitSplitStaticRadiusBound_finrank [NeZero (Module.finrank ℝ E)]
    (B : ℝ) :
    RegularSlabUnitSplitStaticRadiusBound.{u} E (Module.finrank ℝ E : ℤ) B := by
  have hn : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  obtain ⟨e, he, he1, hreg⟩ := exists_entropy_regularity_scale_model.{u} (E := E)
  obtain ⟨σ, θ, hσ, hθ, _, hgood⟩ :=
    exists_pos_strongSplitting_good_entropy_scale.{uE, uE, u} (Module.finrank ℝ E) hn B he
  refine ⟨min σ (e * θ), lt_min hσ (mul_pos he hθ), ?_⟩
  intro η hη X hJ ha hN hsplit hstatic
  have hηpos : 0 < η := hη.1
  have hη1 : η < 1 := hstatic.epsilon_lt_one
  have hstartT : splittingStart X.time η 1 < X.time - 1 := by
    have hi : 1 < η⁻¹ := (one_lt_inv₀ hηpos).mpr hη1
    simp only [splittingStart, one_pow, mul_one]
    linarith only [hi]
  have hcT1 : X.kernelStart < X.time - 1 := ha.trans_lt hstartT
  have hcT : X.kernelStart < X.time := by linarith only [hcT1]
  have hg : MetricFamilyLocallySmoothOn X.data.S.base.metric X.kernelStart X.time :=
    X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hcoords : ∃ y : Fin (Module.finrank ℝ E) → ℝ → X.data.M → ℝ,
      IsStrongSplittingMap X.data.S.base.metric X.kernel X.time η 1 X.data.basepoint y := by
    simpa only [IsStronglySplit, Int.toNat_natCast] using hsplit
  obtain ⟨y, hy⟩ := hcoords
  have hN1 : -B ≤ pointedNashEntropy X.data.S.base.metric X.kernel (X.time - 1 ^ 2) X.time
      X.data.basepoint := by
    rw [one_pow]
    exact hN
  obtain ⟨ρ, hρ, hNρ⟩ := hgood E E X.data.M 𝓘(ℝ, E) rfl X.domain X.data.S X.kernel
    X.kernelStart X.time X.time η 1 X.data.basepoint y hy hstatic X.data.isSolution
    X.isKernel hg ha le_rfl (Ioo_subset_Icc_self.trans hJ)
    (hη.2.trans (min_le_left _ _)) hN1
  have hρpos : 0 < ρ := (mul_pos hθ one_pos).trans_le hρ.1
  have hρ1 : ρ ≤ 1 := hρ.2
  have hρsq : ρ ^ 2 ≤ 1 := pow_le_one₀ hρpos.le hρ1
  -- the cut domain of regular times after the kernel start
  have hτJ : X.time ∈ X.domain.regular ∩ Ioi X.kernelStart :=
    ⟨hJ ⟨hcT.le, le_rfl⟩, hcT⟩
  let D' := codimTwoRegularCutDomain X.domain X.kernelStart X.time hτJ
  let S' : SolutionOn (I := 𝓘(ℝ, E)) (M := X.data.M) D' := ⟨X.data.S.base⟩
  have hJo : IsOpen (X.domain.regular ∩ Ioi X.kernelStart) :=
    X.domain.regular_isOpen.inter isOpen_Ioi
  have hD' : OrdConnected (X.domain.regular ∩ Ioi X.kernelStart) := by
    refine ⟨fun x hx y hy z hz => ⟨?_, hx.2.trans_le hz.1⟩⟩
    rcases eq_or_lt_of_le hz.1 with rfl | hxz
    · exact hx.1
    rcases eq_or_lt_of_le hz.2 with rfl | hzy
    · exact hy.1
    have hxyD : Icc x y ⊆ X.domain.carrier :=
      X.interval.out (X.domain.regular_subset hx.1) (X.domain.regular_subset hy.1)
    exact X.regular ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hxyD)
      ⟨hxz, hzy⟩)
  have hreg' : interior (X.domain.regular ∩ Ioi X.kernelStart) ⊆
      X.domain.regular ∩ Ioi X.kernelStart := interior_subset
  have hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn X.data.S.base.metric
      (X.domain.regular ∩ Ioi X.kernelStart) :=
    isRicciFlowOn_of_isOpen_subset_regular X.data.isSolution hJo inter_subset_left
  let K' : KernelFunction X.data.M :=
    intervalHeatKernel X.data.S.base.metric hD' hflow.metric_local_extension
  have hK' : IsEvolvingHeatKernelOn X.data.S.base.metric
      (X.domain.regular ∩ Ioi X.kernelStart) K' :=
    isEvolvingHeatKernelOn_intervalHeatKernel X.data.S.base.metric hD'
      hflow.metric_local_extension
  have hρref : X.kernelStart < X.time - ρ ^ 2 := by linarith only [hcT1, hρsq]
  have hwin : Icc (X.time - ρ ^ 2) X.time ⊆ X.domain.regular ∩ Ioi X.kernelStart :=
    fun s hs => ⟨hJ ⟨hρref.le.trans hs.1, hs.2⟩, hρref.trans_le hs.1⟩
  have hρlt : X.time - ρ ^ 2 < X.time := sub_lt_self _ (pow_pos hρpos 2)
  have hK'slab := hK' _ _ hρlt hwin
  have heq (z : X.data.M) : X.kernel X.data.basepoint X.time z (X.time - ρ ^ 2) =
      K' X.data.basepoint X.time z (X.time - ρ ^ 2) :=
    X.isKernel.eqOn_overlap hK'slab
      (x := ((X.time, X.data.basepoint), (X.time - ρ ^ 2, z)))
      ⟨max_le hρref.le le_rfl, hρlt, le_min le_rfl le_rfl⟩
  have hN' : -e ≤ pointedNashEntropy X.data.S.base.metric K'
      (X.time - ρ ^ 2) X.time X.data.basepoint := by
    rw [← pointedNashEntropy_eq_of_kernel_row_eq X.data.S.base.metric heq]
    exact hNρ
  have hb : ENNReal.ofReal (e * ρ) ≤ curvatureRadius S' X.data.basepoint X.time :=
    hreg X.data.M D' S' hD' hreg' hflow K' hK' X.data.basepoint X.time ρ hρpos hwin hN'
  have hb' : ENNReal.ofReal (e * ρ) ≤
      curvatureRadius X.data.S X.data.basepoint X.time := by
    unfold curvatureRadius at hb ⊢
    refine parabolicBoundRadius_le_of_left_closure
      (J := X.domain.regular ∩ Ioi X.kernelStart)
      (inter_subset_left.trans X.domain.regular_subset)
      (fun y => X.data.isSolution.continuousOn_riemannNorm_time y) ?_ hb
    intro s hs hst
    have heρ : (e * ρ) ^ 2 ≤ 1 :=
      pow_le_one₀ (mul_nonneg he.le hρpos.le) (by nlinarith only [he, he1, hρpos, hρ1])
    have hlow : X.kernelStart < s := by
      have h1 := (abs_le.mp hst).1
      linarith only [h1, heρ, hcT1]
    rcases le_or_gt s X.time with hsτ | hτs
    · exact Or.inl ⟨hJ ⟨hlow.le, hsτ⟩, hlow⟩
    · refine Or.inr ⟨hτs, fun z hz => ⟨?_, hcT.trans hz.1⟩⟩
      have hτsD : Icc X.time s ⊆ X.domain.carrier :=
        X.interval.out (X.domain.regular_subset hτJ.1) hs
      exact X.regular ((isOpen_Ioo.subset_interior_iff).mpr
        (Ioo_subset_Icc_self.trans hτsD) hz)
  have hηe : η ≤ e * ρ := by
    have h1 : η ≤ e * θ := hη.2.trans (min_le_right _ _)
    have h2 : e * θ ≤ e * ρ :=
      mul_le_mul_of_nonneg_left (by simpa only [mul_one] using hρ.1) he.le
    exact h1.trans h2
  exact (ENNReal.ofReal_le_ofReal hηe).trans hb'

/-! ## Earlier shifted poles -/

/-- The radius of an earlier pole keeping the reference time `T - r²`. -/
private def waOneShiftedRadius (T r τ : ℝ) : ℝ := Real.sqrt (τ - (T - r ^ 2))

/-- Bands for shifted earlier poles keeping the reference time `T - r²` (a copy of the
private band lemma of `Prop171OtherDimensionsProof`). -/
private theorem waOne_exists_band
    {T δ r : ℝ} (hδ : 0 < δ) (hsmall : δ < 1 / 4) (hr : 0 < r) :
    ∃ u v : ℝ, splittingStart T δ r < u ∧ v < splittingEnd T δ r ∧ v < T ∧
      ∀ᶠ τ in 𝓝[<] T,
        waOneShiftedRadius T r τ ∈ Ioc (0 : ℝ) r ∧
        (3 / 4 : ℝ) * r ^ 2 ≤ waOneShiftedRadius T r τ ^ 2 ∧
        Icc (splittingStart τ (2 * δ) (waOneShiftedRadius T r τ))
            (splittingEnd τ (2 * δ) (waOneShiftedRadius T r τ)) ⊆ Icc u v ∧
        splittingStart τ (2 * δ) (waOneShiftedRadius T r τ) < T - r ^ 2 ∧
        τ - waOneShiftedRadius T r τ ^ 2 = T - r ^ 2 := by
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
  have hrT : waOneShiftedRadius T r T = r := by
    simp only [waOneShiftedRadius, sub_sub_cancel, Real.sqrt_sq hr.le]
  have hstartref : splittingStart T (2 * δ) r < T - r ^ 2 := by
    have hh := (one_lt_inv₀ hε.1).mpr hε.2
    simp only [splittingStart]
    nlinarith only [hh, hr2]
  have hscont : Continuous (fun τ => splittingStart τ (2 * δ) (waOneShiftedRadius T r τ)) := by
    unfold splittingStart waOneShiftedRadius
    fun_prop
  have hecont : Continuous (fun τ => splittingEnd τ (2 * δ) (waOneShiftedRadius T r τ)) := by
    unfold splittingEnd waOneShiftedRadius
    fun_prop
  have hsnear : ∀ᶠ τ in 𝓝 T, u < splittingStart τ (2 * δ) (waOneShiftedRadius T r τ) :=
    hscont.continuousAt.eventually (eventually_gt_nhds (by simpa only [hrT] using hu.2))
  have henear : ∀ᶠ τ in 𝓝 T, splittingEnd τ (2 * δ) (waOneShiftedRadius T r τ) < v :=
    hecont.continuousAt.eventually (eventually_lt_nhds (by simpa only [hrT] using hv.1))
  have hrefnear :
      ∀ᶠ τ in 𝓝 T, splittingStart τ (2 * δ) (waOneShiftedRadius T r τ) < T - r ^ 2 :=
    hscont.continuousAt.eventually (eventually_lt_nhds (by simpa only [hrT] using hstartref))
  refine ⟨u, v, hu.1, hv.2, hvT, ?_⟩
  filter_upwards [nhdsWithin_le_nhds hsnear, nhdsWithin_le_nhds henear,
    nhdsWithin_le_nhds hrefnear,
    nhdsWithin_le_nhds (eventually_gt_nhds
      (sub_lt_self T (by positivity : (0 : ℝ) < r ^ 2 / 4))), self_mem_nhdsWithin]
    with τ hsτ heτ hrefτ hnearτ hτT
  change τ < T at hτT
  have harg : 0 < τ - (T - r ^ 2) := by linarith only [hnearτ, hr2]
  have hrpos : 0 < waOneShiftedRadius T r τ := Real.sqrt_pos.mpr harg
  have hrsq : waOneShiftedRadius T r τ ^ 2 = τ - (T - r ^ 2) := Real.sq_sqrt harg.le
  have hrle : waOneShiftedRadius T r τ ≤ r := by
    calc
      waOneShiftedRadius T r τ ≤ Real.sqrt (r ^ 2) :=
        Real.sqrt_le_sqrt (by linarith only [hτT])
      _ = r := Real.sqrt_sq hr.le
  refine ⟨⟨hrpos, hrle⟩, ?_, Icc_subset_Icc hsτ.le heτ.le, hrefτ, ?_⟩
  · linarith only [hrsq, hnearτ]
  · linarith only [hrsq]

/-- **Smooth regular-slab rescaling step** (a copy of the private step of
`Prop171OtherDimensionsProof`, for a unit bound on regular slabs only). -/
private theorem waOne_radius_lower_of_unit_at_scale [NeZero (Module.finrank ℝ E)]
    {k : ℤ} {B η₀ : ℝ}
    (hbound : ∀ η ∈ Ioc 0 η₀, ∀ X : ClosedUnitRicciSource.{u} E,
      Icc X.kernelStart X.time ⊆ X.domain.regular →
      X.kernelStart ≤ splittingStart X.time η 1 →
      -B ≤ X.entropy →
      IsStronglySplit X.data.S.base.metric X.kernel X.time η 1 X.data.basepoint k →
      X.almostStatic η → ENNReal.ofReal η ≤ X.radius)
    {η r : ℝ} (hη : η ∈ Ioc 0 η₀) (hr : 0 < r) (X : ClosedUnitRicciSource.{u} E)
    (hT : X.time ∈ X.domain.carrier) (hab : X.kernelStart < X.time)
    (hg : MetricFamilyLocallySmoothOn X.data.S.base.metric X.kernelStart X.time)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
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
  have hZreg : Icc Z.kernelStart Z.time ⊆ Z.domain.regular :=
    X.parabolicAtPole_regular_slab c hc hT hab hg hJ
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
  have hsplitZ : IsStronglySplit Z.data.S.base.metric Z.kernel Z.time η 1
      Z.data.basepoint k := by
    change IsStronglySplit (rescaledMetricFamily X.data.S.base.metric c hc X.time)
      (rescaledKernel (Module.finrank ℝ E) X.kernel c X.time) 0 η 1 X.data.basepoint k
    simpa only [sub_self, mul_zero, hscale] using hsplit.rescaled hc X.time hη1 hr
  have hstaticZ : Z.almostStatic η := by
    change IsAlmostStatic (parabolicSolution X.data.S X.time c hc hT)
      (rescaledKernel (Module.finrank ℝ E) X.kernel c X.time) 0 η 1 X.data.basepoint
    apply (isScaleNormalizedAlmostStatic_one_iff _ _ _ _ _).mp
    simpa only [sub_self, mul_zero, hscale] using hst.rescaled hc X.time hT
  have hZ := hbound η hη Z hZreg hnewstart hNZ hsplitZ hstaticZ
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

/-- **The regular-slab unit bound implies the every-scale bound** (the argument of
`splitStaticRadiusBoundAllScales_of_unit`, whose unit bound is applied only at earlier
regular poles). -/
theorem splitStaticRadiusBoundAllScales_of_regularSlabUnit [NeZero (Module.finrank ℝ E)]
    {k : ℤ} (h : ∀ A : ℝ, RegularSlabUnitSplitStaticRadiusBound.{u} E k A) (A : ℝ) :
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
  obtain ⟨u, v, hu, hv, hvT, hgeom⟩ := waOne_exists_band (T := C.time) hδ hsmallδ hr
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
    let ρ := waOneShiftedRadius C.time r τ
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
            conjugateKernelMeasure C.data.S.base.metric C.kernel C.time
              C.data.basepoint t := by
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
    have hW := waOne_radius_lower_of_unit_at_scale hbound ⟨hε.1, h2δ⟩ hρ.1 Z hτC hab hg hJ
      le_rfl hNZ hsplitZ hstaticZ
    have hρr : r ≤ 2 * ρ := by nlinarith only [hρsq, hρ.1, hr]
    calc
      ENNReal.ofReal (δ * r) ≤ ENNReal.ofReal (2 * δ * ρ) :=
        ENNReal.ofReal_le_ofReal (by nlinarith only [mul_le_mul_of_nonneg_left hρr hδ.le])
      _ ≤ Z.radius := hW
  exact ge_of_tendsto hRlim hlower

/-! ## Alternative (i): no more strong coordinates than the dimension -/

/-- **No excess strong splitting.** Below a dimensional tolerance, a closed unit source
whose splitting window lies in its domain is not strongly `(k, ε, r)`-split for any
`k > n`. The splitting is moved to a nearby earlier regular pole, where the weak-splitting
dimension bound applies. -/
theorem not_isStronglySplit_of_finrank_lt [NeZero (Module.finrank ℝ E)] :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε ∈ Ioc 0 ε₁, ∀ X : ClosedUnitRicciSource.{u} E, ∀ r : ℝ, 0 < r →
      X.kernelStart ≤ splittingStart X.time ε r →
      Icc (splittingStart X.time ε r) X.time ⊆ X.domain.carrier → ∀ k : ℤ,
      (Module.finrank ℝ E : ℤ) < k →
      ¬ IsStronglySplit X.data.S.base.metric X.kernel X.time ε r X.data.basepoint k := by
  have hthr := weakSplittingDimensionThreshold_spec (Module.finrank ℝ E)
  refine ⟨min (1 / 8) (weakSplittingDimensionThreshold (Module.finrank ℝ E) / 2),
    lt_min (by norm_num) (by linarith only [hthr.1]), ?_⟩
  intro δ hδI C r hr hstart0 hwin k hk hsplit
  have hδ : 0 < δ := hδI.1
  have hsmallδ : δ < 1 / 4 := (hδI.2.trans (min_le_left _ _)).trans_lt (by norm_num)
  have h2δ : 2 * δ ≤ weakSplittingDimensionThreshold (Module.finrank ℝ E) := by
    linarith only [hδI.2.trans (min_le_right _ _)]
  have hε : 2 * δ ∈ Ioo (0 : ℝ) 1 :=
    ⟨mul_pos (by norm_num) hδ, by linarith only [hsmallδ]⟩
  obtain ⟨u, v, hu, hv, hvT, hgeom⟩ := waOne_exists_band (T := C.time) hδ hsmallδ hr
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
  have hopen : Ioo (splittingStart C.time δ r) C.time ⊆ interior C.domain.carrier :=
    (isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hwin)
  have hfalse : ∀ᶠ τ in 𝓝[<] C.time, False := by
    filter_upwards [hgeom, hdomPast, self_mem_nhdsWithin] with τ hgeo hdomτ hτT
    rcases hgeo with ⟨hρ, hρsq, hbandB, _, _⟩
    let ρ := waOneShiftedRadius C.time r τ
    let a := splittingStart τ (2 * δ) ρ
    have horder := splitting_time_order (T := τ) hε.1 hε.2 hρ.1
    have hab : a < τ := horder.1.trans horder.2
    have haOld : splittingStart C.time δ r < a :=
      hu.trans_le ((hbandB ⟨le_rfl, horder.1.le⟩).1)
    have ha : C.kernelStart ≤ a := hstart0.trans haOld.le
    have hJ : Icc a τ ⊆ C.domain.regular := by
      intro t ht
      exact C.regular (hopen ⟨haOld.trans_le ht.1, ht.2.trans_lt hτT⟩)
    let Z := C.atRegularPole a τ hab hJ
    have hband : Icc (splittingStart τ (2 * δ) ρ) (splittingEnd τ (2 * δ) ρ) ⊆
        Icc (splittingStart C.time δ r) (splittingEnd C.time δ r) :=
      hbandB.trans (Icc_subset_Icc hu.le hv.le)
    have hdomZ : ∀ t ∈ Icc (splittingStart τ (2 * δ) ρ) (splittingEnd τ (2 * δ) ρ),
        conjugateKernelMeasure C.data.S.base.metric Z.kernel τ C.data.basepoint t ≤
          ENNReal.ofReal (3 / 2 : ℝ) •
            conjugateKernelMeasure C.data.S.base.metric C.kernel C.time
              C.data.basepoint t := by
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
    have hg : MetricFamilyLocallySmoothOn Z.data.S.base.metric Z.kernelStart Z.time :=
      C.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
    have hdim := (hsplitZ.isWeaklySplit hε.1 hε.2 hρ.1).dimension_le_of_small_epsilon
      Z.isKernel hg le_rfl le_rfl hε.1 hρ.1 h2δ
    omega
  obtain ⟨_, hF⟩ := hfalse.exists
  exact hF

/-! ## The working assumption at `Δ = 1` -/

/-- **Bamler III, `Aspt_working_ass` at `Δ = 1`**, on closed unit sources in every model
dimension. In dimensions `≤ 1` the curvature radius is infinite. -/
theorem workingAssumptionOne : WorkingAssumptionStatement.{u} E 1 := by
  intro Y
  by_cases hlow : Module.finrank ℝ E ≤ 1
  · refine ⟨1 / 2, by norm_num, fun ε _ X r _ _ _ _ _ => ?_⟩
    change _ ≤ curvatureRadius X.data.S X.data.basepoint X.time
    rw [curvatureRadius_eq_top_of_finrank_le_one X.data.S hlow]
    exact le_top
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨η₀, hη₀, hstat⟩ := splitStaticRadiusBoundAllScales_of_regularSlabUnit.{u}
    (k := (Module.finrank ℝ E : ℤ)) (regularSlabUnitSplitStaticRadiusBound_finrank (E := E)) Y
  obtain ⟨ε₁, hε₁, hexcl⟩ := not_isStronglySplit_of_finrank_lt.{u} (E := E)
  refine ⟨min η₀ ε₁, lt_min hη₀ hε₁, fun ε hε X r hr hstart hdom hN halt => ?_⟩
  have hεη : ε ∈ Ioc 0 η₀ := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  have hεε : ε ∈ Ioc 0 ε₁ := ⟨hε.1, hε.2.trans (min_le_right _ _)⟩
  rcases halt with h | ⟨hst, h⟩
  · exact absurd h (hexcl ε hεε X r hr hstart hdom _ (by push_cast; omega))
  · have hk : (Module.finrank ℝ E : ℤ) + 1 - ((1 : ℕ) : ℤ) = Module.finrank ℝ E := by
      push_cast; ring
    exact hstat ε hεη X r hr hstart hN (by rwa [hk] at h) hst

end RicciFlow.Bamler.Structure
