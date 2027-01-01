/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ModelChangeTransport
import RicciFlow.Bamler.MetricFlow.ConjugateSupportFlowIsometry
import RicciFlow.Bamler.MetricFlow.FlowIsometryRegularChart
import RicciFlow.Bamler.MetricFlow.FutureCompletionOldContinuity
import RicciFlow.Bamler.Structure.BadRowOriginalTransport

/-! # Bad rows as original `ℝⁿ` sources

Bamler III, arXiv:2009.03243v2, `Prop_cover_sublevel_tdrrm` (TeX line 4931) at `Δ = 1`
(line 5893), read on bad-row slab limits. The selected radius cover atlas
`CanonicalOriginalRadiusSourceCoverAtlas n 1` concerns original sequences of `𝓡 n` Ricci
flows with a common terminal pole time. A bad row `Z : CodimTwoBadRowGen E n Y` is such an
original flow after

1. **the model change** `E → ℝ^{dim E}` (`RicciFlow.Geometry.ModelChange`): same points,
   same metrics, same kernel (`sourceMetric`, `source_isRicciFlowOn`,
   `source_isEvolvingHeatKernelOn`, `source_entropy`), and
2. **the time shift** `T ↦ 0` already built into `shiftMetric`, `shiftKernel`;

on the left-open slab `(shiftStart, 0]` (`sourceInterval`; left accumulation is required by
the atlas). Its metric flow `sourceFlow` is almost-everywhere flow isometric to the row's slab
pair `slabPair` (`sourceAEFlowIsometry`, common times `(shiftStart, 0)`, proved), and the
limit pair `R` is flow isometric to its own support pair (`limitSupportFlowIsometry`).

3. **The correspondence** of the bad-row limit is carried to the atlas family by the open
   generic child `CorrespondenceAEIsometryTransportStatement` (the `𝔽`-distance within a
   correspondence is unchanged by almost-everywhere flow isometries of its flows).
4. **The singular part.** The atlas function `R` vanishes exactly off `smoothSet C1` below
   the top, and the atlas itself gives `smoothSet C1 ⊆ regularPart` below the top. Hence it
   vanishes on the singular part. Only this inclusion is needed; `R ⊆ R*`
   (`BadRowRegularStarStatement`) is not used.

`originalToBadRowTransport_of_correspondence` proves `OriginalToBadRowTransportStatement E n`
over the single child of item 3.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.ModelChange
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## Item 3: the generic correspondence child -/

/-- **Child (item 3).** Almost-everywhere flow isometries `G o ≃ F o` of the flows of a
correspondence `C` carry it to a correspondence of the flows `G o` over the same ambient
time set, in which compatible conjugate heat flows have the same `𝔽`-distances on compact
windows (the case `J = ∅`). True: the new correspondence keeps the ambient slices and
composes the embeddings with the slice isometries at the common times; the remaining times
are a null set, added to the exceptional set of each admissible comparison (Bamler II,
Definition 6.1). The flow-isometry case is `fDistanceWithin_restrictTime_transportFlowIsometry`
of the main checkout (`CorrespondenceFlowIsometryRestriction.lean`), not in this tree. -/
def CorrespondenceAEIsometryTransportStatement : Prop :=
  ∀ {I S : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)} {G : ∀ o, MetricFlow.{u} (S o)}
    {A : Set ℝ} (C : MetricFlow.Correspondence.{u, u} F A) (A' : Set ℝ), A' = A →
    ∀ (e : ∀ o, MetricFlow.AEFlowIsometry (G o) (F o))
      (μ : ∀ o, (F o).ConjugateHeatFlow) (ν : ∀ o, (G o).ConjugateHeatFlow),
      (∀ o, (e o).iso.mapConjugateHeatFlow ((ν o).restrict _ (e o).subset_left) =
        (μ o).restrict _ (e o).subset_right) →
      ∃ C' : MetricFlow.Correspondence.{u, u} G A', ∀ a b : ℝ, Icc a b ⊆ A →
        Tendsto (fun k => (C.restrictTime (inter_subset_left : A ∩ Icc a b ⊆ A)).fDistanceWithin
          (some k) none (μ (some k)) (μ none) ∅) atTop (𝓝 0) →
        Tendsto (fun k =>
          (C'.restrictTime (inter_subset_left : A' ∩ Icc a b ⊆ A')).fDistanceWithin
            (some k) none (ν (some k)) (ν none) ∅) atTop (𝓝 0)

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Items 1 and 2: a bad row as an original source -/

namespace CodimTwoBadRowGen

variable {n : ℕ} {Y : ℝ} (Z : CodimTwoBadRowGen.{u} E n Y)

private local instance : MeasurableSpace Z.M := borel _
private local instance : BorelSpace Z.M := ⟨rfl⟩

/-- The left-open translated slab `(shiftStart, 0]` of a row. -/
def sourceInterval : RealTimeInterval :=
  RealTimeInterval.openClosed Z.shiftStart 0 0 ⟨Z.shiftStart_lt, le_rfl⟩

theorem sourceInterval_carrier : Z.sourceInterval.carrier = Ioc Z.shiftStart 0 :=
  rfl

/-- The translated row metric read in the model `ℝ^{dim E}`. -/
def sourceMetric : ℝ → SmoothRiemannianMetric (𝓡 (Module.finrank ℝ E)) (ModelChanged E Z.M) :=
  fun t => modelChangedMetric (Z.shiftMetric t)

/-- The translated row read in the model `ℝ^{dim E}`, as a solution on its source slab. -/
def sourceSolution :
    SolutionOn (I := 𝓡 (Module.finrank ℝ E)) (M := ModelChanged E Z.M) Z.sourceInterval where
  base := { metric := Z.sourceMetric }

theorem source_isRicciFlowOn :
    RicciFlow.Geometry.Flow.IsRicciFlowOn Z.sourceSolution.base.metric
      Z.sourceInterval.carrier :=
  (isRicciFlowOn_modelChanged Z.shiftStart_lt Z.shift_isRicciFlowOn).mono Ioc_subset_Icc_self

theorem source_isEvolvingHeatKernelOn :
    IsEvolvingHeatKernelOn Z.sourceSolution.base.metric Z.sourceInterval.carrier
      (Z.shiftKernel : KernelFunction (ModelChanged E Z.M)) :=
  (isEvolvingHeatKernelOn_modelChanged Z.shift_isEvolvingHeatKernelOn
    Z.shift_isRicciFlowOn.metric_local_extension).mono Ioc_subset_Icc_self

theorem source_regular : interior Z.sourceInterval.carrier ⊆ Z.sourceInterval.regular := by
  rw [sourceInterval_carrier, interior_Ioc]
  exact Subset.rfl

theorem source_left : ∀ t ∈ Z.sourceInterval.carrier, ∃ s ∈ Z.sourceInterval.carrier, s < t := by
  intro t ht
  refine ⟨(Z.shiftStart + t) / 2, ⟨by linarith [ht.1], by linarith [ht.1, ht.2]⟩,
    by linarith [ht.1]⟩

theorem isGreatest_source : IsGreatest Z.sourceInterval.carrier 0 :=
  isGreatest_Ioc Z.shiftStart_lt

/-- The unit entropy bound of the row at the translated pole, read in `ℝ^{dim E}`. -/
theorem source_entropy :
    -Y ≤ RicciFlow.Bamler.Entropy.pointedNashEntropy Z.sourceSolution.base.metric
      (Z.shiftKernel : KernelFunction (ModelChanged E Z.M)) (0 - 1) 0
      (Z.p : ModelChanged E Z.M) := by
  have h := pointedNashEntropy_modelChanged Z.shiftMetric Z.shiftKernel (0 - 1) 0 Z.p
  exact h ▸ Z.shift_entropy_ge

theorem shiftStart_lt_neg_one : Z.shiftStart < 0 - 1 := by
  have h1 := Z.tolerance_mem.1
  have h2 := Z.tolerance_mem.2
  have h : 1 < Z.tolerance⁻¹ := one_lt_inv₀ h1 |>.mpr h2
  simp only [shiftStart, splittingStart, one_pow, mul_one, zero_sub]
  linarith

variable [NeZero (Module.finrank ℝ E)]

/-- The metric flow of the row as an original `ℝ^{dim E}` source. -/
def sourceFlow : MetricFlow.{u} Z.sourceInterval.carrier :=
  metricFlowOfRicciFlowOn ordConnected_Ioc Z.source_isRicciFlowOn Z.source_isEvolvingHeatKernelOn

/-- The conjugate heat kernel of the source based at the pole. -/
def sourceConjugate : Z.sourceFlow.ConjugateHeatFlow :=
  Z.sourceFlow.conjugateHeatKernelOfGreatest Z.isGreatest_source
    (show ModelChanged E Z.M from Z.p)

/-- Past the pole, the row's conjugate heat kernel has full support. -/
theorem slabConjugate_support_eq_univ (t : Ioo Z.shiftStart 0) :
    (Z.slabConjugate.probability ⟨t, Ioo_subset_Icc_self t.2⟩ :
      Measure (Z.slabFlow.Slice ⟨t, Ioo_subset_Icc_self t.2⟩)).support = univ := by
  rw [MetricFlow.ConjugateHeatFlow.support_eq_sliceSupport _ _
    ⟨t, Ioo_subset_Icc_self t.2⟩ ⟨0, Z.isGreatest_slab.1⟩ t.2.2]
  unfold slabFlow metricFlowOfRicciFlowOn
  exact sliceSupport_evolvingMetricFlowOfSuperRicciFlowOn_eq_univ ordConnected_Icc _ _ _
    (t := ⟨0, Z.isGreatest_slab.1⟩) t.2.2

/-- **The row source is the row's slab pair, almost everywhere.** On the common times
`(shiftStart, 0)` the identity of points is a flow isometry from the `ℝ^{dim E}` source to the
support flow of the slab pair; the missing times `0` and `shiftStart` are null. -/
def sourceAEFlowIsometry : MetricFlow.AEFlowIsometry Z.sourceFlow Z.slabPair.flow where
  times := Ioo Z.shiftStart 0
  subset_left := Ioo_subset_Ioc_self
  subset_right := Ioo_subset_Icc_self
  null_left := by
    apply measure_mono_null (t := {0})
    · intro t ht
      exact eq_of_le_of_not_lt ht.1.2 fun h => ht.2 ⟨ht.1.1, h⟩
    · exact measure_singleton 0
  null_right := by
    apply measure_mono_null (t := {Z.shiftStart, 0})
    · intro t ht
      rcases eq_or_lt_of_le ht.1.1 with h | h
      · exact Or.inl h.symm
      · exact Or.inr (eq_of_le_of_not_lt ht.1.2 fun h' => ht.2 ⟨h, h'⟩)
    · exact (Set.toFinite _).measure_zero _
  iso :=
    (modelChangeFlowIsometry ordConnected_Ioo
      (Z.shift_isRicciFlowOn.mono Ioo_subset_Icc_self)
      (Z.shift_isEvolvingHeatKernelOn.mono Ioo_subset_Icc_self)
      (Z.source_isRicciFlowOn.mono Ioo_subset_Ioc_self)
      (Z.source_isEvolvingHeatKernelOn.mono Ioo_subset_Ioc_self)).trans
    (ofConjugateHeatFlowSupportFlowIsometry Z.slabConjugate Ioo_subset_Icc_self
      Z.slabConjugate_support_eq_univ).symm

attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf in
/-- The source kernel from the pole is carried to the slab pair's distinguished flow. -/
theorem sourceAEFlowIsometry_map :
    Z.sourceAEFlowIsometry.iso.mapConjugateHeatFlow
        (Z.sourceConjugate.restrict _ Z.sourceAEFlowIsometry.subset_left) =
      Z.slabPair.conjugate.restrict _ Z.sourceAEFlowIsometry.subset_right := by
  apply MetricFlow.ConjugateHeatFlow.ext
  intro t
  apply Subtype.ext
  refine (MetricFlow.FlowIsometry.mapConjugateHeatFlow_probability _ _ t).trans ?_
  have ht : (t : ℝ) ∈ Icc Z.shiftStart 0 := Ioo_subset_Icc_self t.2
  apply (Z.slabConjugate.restrictSupport_measurableEmbedding ⟨t, ht⟩).map_injective
  refine (Measure.map_map
    (Z.slabConjugate.restrictSupport_measurableEmbedding ⟨t, ht⟩).measurable
    (Z.sourceAEFlowIsometry.iso.slice t).continuous.measurable).trans ?_
  refine Measure.map_id'.trans ?_
  refine Eq.trans ?_ (Z.slabConjugate.map_onSupport_probability ⟨t, ht⟩).symm
  have hsrc := (MetricFlow.conjugateHeatKernelOfGreatest_probability _ Z.isGreatest_source
    (show ModelChanged E Z.M from Z.p) ⟨t, Ioo_subset_Ioc_self t.2⟩).trans
      (metricFlowOfRicciFlowOn_kernel ordConnected_Ioc Z.source_isRicciFlowOn
        Z.source_isEvolvingHeatKernelOn _ _)
  have hslab := (MetricFlow.conjugateHeatKernelOfGreatest_probability _ Z.isGreatest_slab
    (show Z.M from Z.p) ⟨t, ht⟩).trans (metricFlowOfRicciFlowOn_kernel ordConnected_Icc
      Z.shift_isRicciFlowOn Z.shift_isEvolvingHeatKernelOn _ _)
  refine (hsrc.trans ?_).trans hslab.symm
  have hv : sliceVolume Z.sourceSolution.base.metric = sliceVolume Z.shiftMetric :=
    funext (sliceVolume_modelChanged Z.shiftMetric)
  unfold conjugateKernelMeasure
  rw [hv]
  rfl

end CodimTwoBadRowGen

/-- A limit pair is flow isometric to its own support pair. -/
def limitSupportFlowIsometry {I : Set ℝ} (R : MetricFlowPair.{u} I) :
    MetricFlow.FlowIsometry (ofConjugateHeatFlowSupport R.conjugate).flow R.flow :=
  ofConjugateHeatFlowSupportFlowIsometry R.conjugate subset_rfl fun _ => R.fullSupport _

/-- `limitSupportFlowIsometry` as an almost-everywhere flow isometry. -/
def limitAEFlowIsometry {I : Set ℝ} (R : MetricFlowPair.{u} I) :
    MetricFlow.AEFlowIsometry (ofConjugateHeatFlowSupport R.conjugate).flow R.flow where
  times := R.times
  subset_left := subset_rfl
  subset_right := subset_rfl
  null_left := by simp
  null_right := by simp
  iso := ofConjugateHeatFlowSupportFlowIsometry R.conjugate subset_rfl fun _ => R.fullSupport _

/-- The support probabilities of a limit pair are carried to its own. -/
theorem limitAEFlowIsometry_map {I : Set ℝ} (R : MetricFlowPair.{u} I) :
    (limitAEFlowIsometry R).iso.mapConjugateHeatFlow
        ((ofConjugateHeatFlowSupport R.conjugate).conjugate.restrict _
          (limitAEFlowIsometry R).subset_left) =
      R.conjugate.restrict _ (limitAEFlowIsometry R).subset_right := by
  apply MetricFlow.ConjugateHeatFlow.ext
  intro t
  apply Subtype.ext
  refine (MetricFlow.FlowIsometry.mapConjugateHeatFlow_probability _ _ t).trans ?_
  exact R.conjugate.map_onSupport_probability _

/-! ## The reduction -/

/-- **Reduction of the transport step.** Over the generic correspondence child, the
proved atlas gives the sublevel-radius cover on every bad-row slab limit. -/
theorem originalToBadRowTransport_of_correspondence {n : ℕ} [NeZero n]
    (h3 : CorrespondenceAEIsometryTransportStatement.{u}) :
    OriginalToBadRowTransportStatement.{u} E n := by
  intro hatlas _ hdim Y X hlim φ R C hL
  subst hdim
  obtain ⟨r₀, C₀, hpos, hcover⟩ := hatlas
  obtain ⟨hφ, hRt, hfc, hRb, hsing, -, -, hconv⟩ := hL
  have h0 : (0 : ℝ) ∈ R.times := by rw [hRt]; exact Set.mem_Iic.mpr le_rfl
  have hle0 : ∀ t ∈ R.times, t ≤ 0 := fun t ht => by rw [hRt] at ht; exact ht
  have hTInf : IsGreatest (ofConjugateHeatFlowSupport R.conjugate).times 0 := ⟨h0, hle0⟩
  obtain ⟨pInf⟩ := (ofConjugateHeatFlowSupport R.conjugate).nonempty_slice ⟨0, h0⟩
  have hfuture : (ofConjugateHeatFlowSupport R.conjugate).flow.IsFutureContinuous :=
    fun t => ((limitSupportFlowIsometry R).isFutureContinuousAt_iff t).mpr (hfc t)
  have hiInf : (ofConjugateHeatFlowSupport R.conjugate).times.OrdConnected := by
    change R.times.OrdConnected
    rw [hRt]
    exact ordConnected_Iic
  have hleftInf : ∀ t ∈ (ofConjugateHeatFlowSupport R.conjugate).times,
      ∃ s ∈ (ofConjugateHeatFlowSupport R.conjugate).times, s < t := by
    intro t ht
    refine ⟨t - 1, ?_, by linarith⟩
    change t - 1 ∈ R.times
    rw [hRt]
    exact (show t - 1 ≤ 0 by linarith [hle0 t ht])
  have hHInf : (ofConjugateHeatFlowSupport R.conjugate).flow.IsHConcentrated
      (bamlerHn (Module.finrank ℝ E)) :=
    (hRb (Iic 0) subset_rfl).concentrated.restrictSupport R.conjugate
  have hpoint : (ofConjugateHeatFlowSupport R.conjugate).HasSingletonSlice 0 := by
    obtain ⟨h0', hsub⟩ := hsing
    exact ⟨h0', ⟨fun a b => Subtype.ext (@Subsingleton.elim _ hsub a.val b.val)⟩⟩
  have hstart := (CodimTwoBadRowGen.shiftStart_tendsto_atBot X hlim).comp hφ.tendsto_atTop
  have hincl : ∀ a b, Icc a b ⊆ (ofConjugateHeatFlowSupport R.conjugate).times →
      ∀ᶠ k in atTop, Icc a b ⊆ (X (φ k)).sourceInterval.carrier := by
    intro a b hab
    filter_upwards [hstart.eventually_lt_atBot a] with k hk
    intro t ht
    exact ⟨hk.trans_le ht.1, hle0 t (hab ht)⟩
  have hanchor : ∀ᶠ k in atTop, (0 : ℝ) - 1 ∈ (X (φ k)).sourceInterval.carrier :=
    Eventually.of_forall fun k => ⟨(X (φ k)).shiftStart_lt_neg_one, by norm_num⟩
  have hN : ∀ᶠ k in atTop, -Y ≤ RicciFlow.Bamler.Entropy.pointedNashEntropy
      (X (φ k)).sourceSolution.base.metric
      ((X (φ k)).shiftKernel : KernelFunction (ModelChanged E (X (φ k)).M)) (0 - 1) 0
      ((X (φ k)).p : ModelChanged E (X (φ k)).M) :=
    Eventually.of_forall fun k => (X (φ k)).source_entropy
  have hA := @hcover (fun k => ModelChanged E (X (φ k)).M) _ _ _ _ _ _ R.times R.flow
    R.conjugate hfuture hiInf hleftInf hHInf (fun k => (X (φ k)).sourceInterval)
    (fun k => (X (φ k)).sourceSolution) (fun _ => ordConnected_Ioc)
    (fun k => (X (φ k)).source_regular) (fun k => (X (φ k)).source_left)
    (fun k => (X (φ k)).source_isRicciFlowOn) (fun k => (X (φ k)).shiftKernel)
    (fun k => (X (φ k)).source_isEvolvingHeatKernelOn) 0 1 Y hTInf
    (fun k => (X (φ k)).isGreatest_source) one_pos hpoint hanchor hincl pInf
    (fun k => (X (φ k)).p) hN
  let domains : Option ℕ → Set ℝ := fun o => o.elim R.times
    (fun k => (X (φ k)).sourceInterval.carrier)
  let P : ∀ o, MetricFlowPair.{u} (domains o) := fun o => match o with
    | none => ofConjugateHeatFlowSupport R.conjugate
    | some k => ofConjugateHeatFlowSupport (X (φ k)).sourceConjugate
  let G : ∀ o, MetricFlow.{u} (P o).times := fun o => match o with
    | none => (ofConjugateHeatFlowSupport R.conjugate).flow
    | some k => (X (φ k)).sourceFlow
  let e : ∀ o, MetricFlow.AEFlowIsometry (G o)
      (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
        (fun k => (X (φ k)).slabPair) R o).flow := fun o => match o with
    | none => limitAEFlowIsometry R
    | some k => (X (φ k)).sourceAEFlowIsometry
  let ν : ∀ o, (G o).ConjugateHeatFlow := fun o => match o with
    | none => (ofConjugateHeatFlowSupport R.conjugate).conjugate
    | some k => (X (φ k)).sourceConjugate
  have hcompat : ∀ o, (e o).iso.mapConjugateHeatFlow ((ν o).restrict _ (e o).subset_left) =
      ((varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
        (fun k => (X (φ k)).slabPair) R o).conjugate).restrict _ (e o).subset_right := by
    intro o
    cases o with
    | none => exact limitAEFlowIsometry_map R
    | some k => exact (X (φ k)).sourceAEFlowIsometry_map
  obtain ⟨C', hC'⟩ := h3 C R.times hRt e _ ν hcompat
  have hdist : ∀ a b : ℝ, Icc a b ⊆ R.times →
      Tendsto (fun k => (C'.restrictTime (inter_subset_left : R.times ∩ Icc a b ⊆ R.times)
        ).fDistanceWithin (some k) none (ν (some k)) (ν none) ∅) atTop (𝓝 0) := by
    intro a b hab
    have hab' : Icc a b ⊆ Iic (0 : ℝ) := hRt ▸ hab
    apply hC' a b hab'
    have h := (hconv a b hab').2.2
    simpa only [empty_inter] using h
  have hB := hA C' hdist
  dsimp only at hB
  obtain ⟨ρs, -, C1, -, -, -, hI, hIn, hc, Rf, -, hzero, -, -, -, -, -, hgeom, -, hcov, -⟩ := hB
  let e0 := limitSupportFlowIsometry R
  refine ⟨fun z => Rf (e0.spaceTimeEquiv.symm z), ?_, ?_⟩
  · intro z hz hzt
    have hw : e0.spaceTimeEquiv.symm z ∉
        (ofConjugateHeatFlowSupport R.conjugate).flow.regularPart := by
      intro hw
      apply hz
      have h := (e0.isRegularPoint_iff (e0.spaceTimeEquiv.symm z)).mpr hw
      rwa [Equiv.apply_symm_apply] at h
    have hns : e0.spaceTimeEquiv.symm z ∉
        MetricFlow.SmoothConvergence.smoothSet C1 ∅ hI hIn hc := by
      intro hs
      obtain ⟨hreg, -⟩ := hgeom _ hs hzt
      exact hw hreg
    exact (hzero _ hzt).mpr hns
  · intro h0' pinf A Tm η hη
    let q : (ℝ × Ioi (0 : ℝ)) × (ℝ≥0 × ℝ≥0) × Ioi (0 : ℝ) :=
      ((Y, ⟨1, mem_Ioi.mpr one_pos⟩), (A, Tm), ⟨η, hη⟩)
    refine ⟨r₀ q, C₀ q, (hpos q).1.1, (zero_lt_one.trans (hpos q).2).le, ?_⟩
    intro r hr hbase
    have hpast : (0 : ℝ) - (Tm : ℝ) - ((⟨η, hη⟩ : Ioi (0 : ℝ)) : ℝ) ^ 2 ∈
        (ofConjugateHeatFlowSupport R.conjugate).times := by
      change _ ∈ R.times
      rw [hRt, mem_Iic]
      have := Tm.coe_nonneg
      nlinarith
    obtain ⟨c, hcV, hcard, hcovc⟩ := hcov A Tm ⟨η, hη⟩ hpast r hr hbase
    obtain ⟨h0s, hsub⟩ := hsing
    have hp : pinf = e0.slice ⟨0, h0'⟩ pInf := @Subsingleton.elim _ hsub _ _
    subst hp
    refine ⟨c.map e0.spaceTimeEquiv.toEmbedding, ?_, ?_, ?_⟩
    · intro z hzc
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hzc
      obtain ⟨⟨hwt, hwr⟩, hwP⟩ := hcV hw
      refine ⟨⟨hwt, ?_⟩, ?_⟩
      · change Rf (e0.spaceTimeEquiv.symm (e0.spaceTimeEquiv w)) ≤ _
        rw [Equiv.symm_apply_apply]
        exact hwr
      · exact (e0.mem_parabolicNeighborhood_iff ⟨⟨0, hTInf.1⟩, pInf⟩ w A Tm 0 hbase).mpr hwP
    · rw [Finset.card_map]
      exact hcard
    · rintro z ⟨⟨hzt, hzr⟩, hzP⟩
      have hzw : z = e0.spaceTimeEquiv (e0.spaceTimeEquiv.symm z) :=
        (Equiv.apply_symm_apply _ _).symm
      have hwP : e0.spaceTimeEquiv.symm z ∈
          (ofConjugateHeatFlowSupport R.conjugate).flow.parabolicNeighborhood
            ⟨⟨0, hTInf.1⟩, pInf⟩ A Tm 0 hbase := by
        apply (e0.mem_parabolicNeighborhood_iff ⟨⟨0, hTInf.1⟩, pInf⟩ _ A Tm 0 hbase).mp
        rw [← hzw]
        exact hzP
      obtain ⟨q', hq', hqb, hqP⟩ := hcovc _ ⟨⟨hzt, hzr⟩, hwP⟩
      refine ⟨e0.spaceTimeEquiv q', Finset.mem_map_of_mem _ hq', hqb, ?_⟩
      rw [hzw]
      exact (e0.mem_parabolicNeighborhood_iff q' _ r (r ^ 2) (r ^ 2) hqb).mpr hqP

end RicciFlow.Bamler.Structure
