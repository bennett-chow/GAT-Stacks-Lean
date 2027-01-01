/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastBaseChangeTransportGenProof
import RicciFlow.Bamler.Structure.CentredLimitPastRicciFlatGenProof
import RicciFlow.Bamler.Structure.BasePastRepointedIsoProof

/-! # Child 2 of (a′) and (a′-Gen): the base slab pair is the shifted re-pointed forward pair

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, line 7123 (`SYNChangeBaseConv`): the base
rows are the forward rows pointed at `(pᵢ, sᵢ)`.

`RowSlabShift.isAEIsometricOn_repointed_shift` identifies the re-pointed forward slab pair with
the base slab pair on `[a₂, 0)` shifted by `t₀ = -1/2`. Child 2 needs the converse direction,
with the whole base slab pair as domain and the re-pointed forward pair shifted by `-t₀` as
target, and the slice maps keeping the points of `M`. `RowSlabUnshift.exists_aeIsometry_unshift`
builds it directly, with the same ingredients:

* the slice maps are the identity of `M` re-wrapped in the two support subtypes and in
  `ScaledMetric 1` (`uSliceIso`, from `RowSlabShift.midIso` with the roles of the flows swapped);
  both pole kernels have full support before their poles (`RowSlabShift.slabSP_support_eq_univ`);
* kernels and distinguished probabilities are compared after reading the points in `M`
  (`RowSlabShift.supVal`, and `rVal` for the shifted re-pointed pair), where they are the
  conjugate kernel measures, equal by the hypothesis `hk` (the shifted rows agree on the slab);
* the common times are `[a₂, 0)`; the base top time `0` is the only missing time.

`centredBaseRowValIsoGen` proves `CentredBaseRowValIsoStatementGen E n` for every `n`, and
`centredBaseRowValIso` the `n = 4` child 2 `CentredBaseRowValIsoStatement E`, from the inputs of
`CentredSplitRowsGen.slabIdentification` and `centredBaseRowSlabIdentification`. With J309's
`basePastRepointedIso`, (a′-Gen) rests on children 4 and 6 only
(`centredPastBaseChangeTransportGen'_of_regularIff_shiftPoint`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace RowSlabUnshift
open RowSlabShift

variable [NeZero (Module.finrank ℝ E)]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M]
  {g₁ g₂ : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {K₁ K₂ : KernelFunction M} {a₁ a₂ : ℝ}

section Pairs

variable (hflow₁ : RicciFlow.Geometry.Flow.IsRicciFlowOn g₁ (Icc a₁ 0))
  (hK₁ : IsEvolvingHeatKernelOn g₁ (Icc a₁ 0) K₁)
  (hflow₂ : RicciFlow.Geometry.Flow.IsRicciFlowOn g₂ (Icc a₂ 0))
  (hK₂ : IsEvolvingHeatKernelOn g₂ (Icc a₂ 0) K₂)
  (ha₁ : IsGreatest (Icc a₁ 0) 0) (ha₂ : IsGreatest (Icc a₂ 0) 0) (p₁ p₂ : M)
  (T : (slabSP hflow₁ hK₁ ha₁ p₁).times) (x : (slabSP hflow₁ hK₁ ha₁ p₁).flow.Slice T)

/-- The first pair re-pointed at `x`, shifted by `t₁`. -/
abbrev pairR (t₁ : ℝ) :
    MetricFlowPair.{u} (MetricFlow.parabolicTimes (Icc a₁ 0 ∩ Iio (T : ℝ)) 1 t₁) :=
  (pairP hflow₁ hK₁ ha₁ p₁ T x).parabolicRescale 1 t₁

/-- A point of the shifted re-pointed pair, read in `M`. -/
def rVal {t₁ : ℝ} (u : (pairR hflow₁ hK₁ ha₁ p₁ T x t₁).times)
    (y : (pairR hflow₁ hK₁ ha₁ p₁ T x t₁).flow.Slice u) : M :=
  pVal hflow₁ hK₁ ha₁ p₁ T x (MetricFlow.parabolicPreTime u) y.val

theorem rVal_measurableEmbedding {t₁ : ℝ} (u : (pairR hflow₁ hK₁ ha₁ p₁ T x t₁).times) :
    MeasurableEmbedding (rVal hflow₁ hK₁ ha₁ p₁ T x u) :=
  (pVal_measurableEmbedding hflow₁ hK₁ ha₁ p₁ T x (MetricFlow.parabolicPreTime u)).comp
    (ScaledMetric.measurableEquiv 1 ((pairP hflow₁ hK₁ ha₁ p₁ T x).flow.Slice
      (MetricFlow.parabolicPreTime u))).symm.measurableEmbedding

theorem rVal_map_kernel {t₁ : ℝ} (s t : (pairR hflow₁ hK₁ ha₁ p₁ T x t₁).times) (hst : s ≤ t)
    (y : (pairR hflow₁ hK₁ ha₁ p₁ T x t₁).flow.Slice t) :
    ((pairR hflow₁ hK₁ ha₁ p₁ T x t₁).flow.kernel s t hst y).map
        (rVal hflow₁ hK₁ ha₁ p₁ T x s) =
      conjugateKernelMeasure g₁ K₁ (MetricFlow.parabolicPreTime t)
        (rVal hflow₁ hK₁ ha₁ p₁ T x t y) (MetricFlow.parabolicPreTime s) := by
  have h1 := (pairP hflow₁ hK₁ ha₁ p₁ T x).flow.parabolicRescale_kernel_apply 1 t₁ hst y.val
  refine (congrArg (Measure.map (rVal hflow₁ hK₁ ha₁ p₁ T x s)) h1).trans ?_
  refine (Measure.map_map (rVal_measurableEmbedding hflow₁ hK₁ ha₁ p₁ T x s).measurable
    (MeasurableEquiv.measurable _)).trans ?_
  exact pVal_map_kernel hflow₁ hK₁ ha₁ p₁ T x _ _
    (MetricFlow.parabolicPreTime_le_iff.mpr hst) y.val

theorem rVal_map_probability {t₁ : ℝ} (s : (pairR hflow₁ hK₁ ha₁ p₁ T x t₁).times) :
    ((pairR hflow₁ hK₁ ha₁ p₁ T x t₁).conjugate.probability s :
        Measure ((pairR hflow₁ hK₁ ha₁ p₁ T x t₁).flow.Slice s)).map
        (rVal hflow₁ hK₁ ha₁ p₁ T x s) =
      conjugateKernelMeasure g₁ K₁ T (supVal hflow₁ hK₁ ha₁ p₁ T x)
        (MetricFlow.parabolicPreTime s) := by
  refine (Measure.map_map (rVal_measurableEmbedding hflow₁ hK₁ ha₁ p₁ T x s).measurable
    (MeasurableEquiv.measurable _)).trans ?_
  exact pVal_map_probability hflow₁ hK₁ ha₁ p₁ T x (MetricFlow.parabolicPreTime s)

variable {hflow₁ hK₁ ha₁ p₁ T x hflow₂ hK₂ ha₂ p₂}

/-- **The unshift slice identification**: the identity of `M`, from the second support slice at
`r` to the shifted re-pointed first slice at `r`; both supports are everything. -/
def uSliceIso {t₁ : ℝ} (hg : ∀ t : ℝ, g₂ t = g₁ ((t - t₁) / ((1 : ℝ≥0) : ℝ) ^ 2)) (r : ℝ)
    (hr₂ : r ∈ Icc a₂ 0) (hrR : (r - t₁) / ((1 : ℝ≥0) : ℝ) ^ 2 ∈ Icc a₁ 0 ∩ Iio (T : ℝ))
    (hlt₂ : r < 0) (hlt₁ : (r - t₁) / ((1 : ℝ≥0) : ℝ) ^ 2 < 0) :
    (slabSP hflow₂ hK₂ ha₂ p₂).flow.Slice ⟨r, hr₂⟩ ≃ᵢ
      (pairR hflow₁ hK₁ ha₁ p₁ T x t₁).flow.Slice ⟨r, hrR⟩ :=
  (ofConjugateHeatFlowSupportSliceIsometry _ ⟨r, hr₂⟩
    (slabSP_support_eq_univ hflow₂ hK₂ ha₂ p₂ ⟨r, hr₂⟩ hlt₂)).trans
    ((midIso hflow₂ hK₂ hflow₁ hK₁ hg r hr₂ hrR.1).trans (ScaledMetric.congr 1
      (ofConjugateHeatFlowSupportSliceIsometry _ ⟨_, hrR.1⟩
        (slabSP_support_eq_univ hflow₁ hK₁ ha₁ p₁ ⟨_, hrR.1⟩ hlt₁)).symm))

theorem uSliceIso_apply {t₁ : ℝ} (hg : ∀ t : ℝ, g₂ t = g₁ ((t - t₁) / ((1 : ℝ≥0) : ℝ) ^ 2))
    (r : ℝ) (hr₂ : r ∈ Icc a₂ 0)
    (hrR : (r - t₁) / ((1 : ℝ≥0) : ℝ) ^ 2 ∈ Icc a₁ 0 ∩ Iio (T : ℝ))
    (hlt₂ : r < 0) (hlt₁ : (r - t₁) / ((1 : ℝ≥0) : ℝ) ^ 2 < 0)
    (v : (slabSP hflow₂ hK₂ ha₂ p₂).flow.Slice ⟨r, hr₂⟩) :
    uSliceIso (x := x) hg r hr₂ hrR hlt₂ hlt₁ v =
      ScaledMetric.mk ((ofConjugateHeatFlowSupportSliceIsometry _ ⟨_, hrR.1⟩
        (slabSP_support_eq_univ hflow₁ hK₁ ha₁ p₁ ⟨_, hrR.1⟩ hlt₁)).symm
          (midIso hflow₂ hK₂ hflow₁ hK₁ hg r hr₂ hrR.1
            (ofConjugateHeatFlowSupportSliceIsometry _ ⟨r, hr₂⟩
              (slabSP_support_eq_univ hflow₂ hK₂ ha₂ p₂ ⟨r, hr₂⟩ hlt₂) v)).val) :=
  rfl

theorem rVal_mk {t₁ : ℝ} (r : ℝ)
    (hrR : (r - t₁) / ((1 : ℝ≥0) : ℝ) ^ 2 ∈ Icc a₁ 0 ∩ Iio (T : ℝ))
    (w : (slabSP hflow₁ hK₁ ha₁ p₁).flow.Slice ⟨(r - t₁) / ((1 : ℝ≥0) : ℝ) ^ 2, hrR.1⟩) :
    rVal hflow₁ hK₁ ha₁ p₁ T x (t₁ := t₁) ⟨r, hrR⟩ (ScaledMetric.mk w) =
      supVal hflow₁ hK₁ ha₁ p₁ ⟨(r - t₁) / ((1 : ℝ≥0) : ℝ) ^ 2, hrR.1⟩ w :=
  rfl

/-- The unshift slice identification keeps the points of `M`. -/
theorem rVal_uSliceIso {t₁ : ℝ} (hg : ∀ t : ℝ, g₂ t = g₁ ((t - t₁) / ((1 : ℝ≥0) : ℝ) ^ 2))
    (r : ℝ) (hr₂ : r ∈ Icc a₂ 0)
    (hrR : (r - t₁) / ((1 : ℝ≥0) : ℝ) ^ 2 ∈ Icc a₁ 0 ∩ Iio (T : ℝ))
    (hlt₂ : r < 0) (hlt₁ : (r - t₁) / ((1 : ℝ≥0) : ℝ) ^ 2 < 0)
    (v : (slabSP hflow₂ hK₂ ha₂ p₂).flow.Slice ⟨r, hr₂⟩) :
    rVal hflow₁ hK₁ ha₁ p₁ T x (t₁ := t₁) ⟨r, hrR⟩
        (uSliceIso (x := x) hg r hr₂ hrR hlt₂ hlt₁ v) =
      supVal hflow₂ hK₂ ha₂ p₂ ⟨r, hr₂⟩ v :=
  (congrArg (rVal hflow₁ hK₁ ha₁ p₁ T x (t₁ := t₁) ⟨r, hrR⟩)
    (uSliceIso_apply (x := x) hg r hr₂ hrR hlt₂ hlt₁ v)).trans <|
    (rVal_mk r hrR _).trans <|
    (supVal_symm hflow₁ hK₁ ha₁ p₁ ⟨_, hrR.1⟩ hlt₁ _).trans <|
    (toM_midIso hflow₂ hK₂ hflow₁ hK₁ hg r hr₂ hrR.1 _).trans
    (toM_inclusion hflow₂ hK₂ ha₂ p₂ ⟨r, hr₂⟩ hlt₂ v)

end Pairs

/-- **Generic unshift identification** (converse direction of
`RowSlabShift.isAEIsometricOn_repointed_shift`, same hypotheses). Two Ricci flows on `[a₁, 0]`
and `[a₂, 0]` over the same closed manifold whose metrics agree under `t ↦ t - t₀` and whose
conjugate kernel measures agree on `[a₁, t₀]` (`a₁ = a₂ + t₀`, `t₀ < 0`). Then the support pair
of the second, pointed at `(p₂, 0)`, is almost always isometric to the support pair of the
first re-pointed at a point `x` of time `t₀` with value `p₂`, shifted by `t₁ = -t₀`. The
isometry is defined at every time `r < 0` of the second pair and is the identity of `M`. -/
theorem exists_aeIsometry_unshift
    (hflow₁ : RicciFlow.Geometry.Flow.IsRicciFlowOn g₁ (Icc a₁ 0))
    (hK₁ : IsEvolvingHeatKernelOn g₁ (Icc a₁ 0) K₁)
    (hflow₂ : RicciFlow.Geometry.Flow.IsRicciFlowOn g₂ (Icc a₂ 0))
    (hK₂ : IsEvolvingHeatKernelOn g₂ (Icc a₂ 0) K₂)
    (ha₁ : IsGreatest (Icc a₁ 0) 0) (ha₂ : IsGreatest (Icc a₂ 0) 0) (p₁ p₂ : M) {t₀ : ℝ}
    (ht₀ : t₀ < 0) (ha : a₁ = a₂ + t₀)
    (hg : ∀ t : ℝ, g₁ t = g₂ ((t - t₀) / ((1 : ℝ≥0) : ℝ) ^ 2))
    (hk : ∀ s t : ℝ, a₁ ≤ s → s ≤ t → t ≤ t₀ → ∀ q : M,
      conjugateKernelMeasure g₁ K₁ t q s = conjugateKernelMeasure g₂ K₂
        ((t - t₀) / ((1 : ℝ≥0) : ℝ) ^ 2) q ((s - t₀) / ((1 : ℝ≥0) : ℝ) ^ 2))
    (T : (slabSP hflow₁ hK₁ ha₁ p₁).times) (x : (slabSP hflow₁ hK₁ ha₁ p₁).flow.Slice T)
    (hT : (T : ℝ) = t₀) (hx : supVal hflow₁ hK₁ ha₁ p₁ T x = p₂) (t₁ : ℝ) (ht₁ : t₁ = -t₀) :
    ∃ ε : AEIsometry (slabSP hflow₂ hK₂ ha₂ p₂) (pairR hflow₁ hK₁ ha₁ p₁ T x t₁),
      (∀ r ∈ Icc a₂ 0, r < 0 → r ∈ ε.times) ∧
      ∀ (r : ℝ) (hr : r ∈ ε.times)
        (v : (slabSP hflow₂ hK₂ ha₂ p₂).flow.Slice ⟨r, ε.subset_left hr⟩),
        rVal hflow₁ hK₁ ha₁ p₁ T x ⟨r, ε.subset_right hr⟩ (ε.iso.slice ⟨r, hr⟩ v) =
          supVal hflow₂ hK₂ ha₂ p₂ ⟨r, ε.subset_left hr⟩ v := by
  subst ht₁
  have hone : ∀ r : ℝ, (r - -t₀) / ((1 : ℝ≥0) : ℝ) ^ 2 = r + t₀ := fun r => by
    rw [NNReal.coe_one, one_pow, div_one]
    ring
  have hone' : ∀ r : ℝ, (r + t₀ - t₀) / ((1 : ℝ≥0) : ℝ) ^ 2 = r := fun r => by
    rw [NNReal.coe_one, one_pow, div_one]
    ring
  have hg' : ∀ t : ℝ, g₂ t = g₁ ((t - -t₀) / ((1 : ℝ≥0) : ℝ) ^ 2) := fun t => by
    rw [hone, hg, hone']
  have hR : ∀ r ∈ Ico a₂ 0,
      (r - -t₀) / ((1 : ℝ≥0) : ℝ) ^ 2 ∈ Icc a₁ 0 ∩ Iio (T : ℝ) := by
    intro r hr
    have h1 : a₂ ≤ r := hr.1
    have h2 : r < 0 := hr.2
    rw [hone, hT]
    exact ⟨⟨by linarith, by linarith⟩, show r + t₀ < t₀ by linarith⟩
  have hback : ∀ r ∈ (pairR hflow₁ hK₁ ha₁ p₁ T x (-t₀)).times, r ∈ Ico a₂ 0 := by
    intro r hr
    have hr' : (r - -t₀) / ((1 : ℝ≥0) : ℝ) ^ 2 ∈ Icc a₁ 0 ∩ Iio (T : ℝ) := hr
    rw [hone, hT] at hr'
    have h1 : a₁ ≤ r + t₀ := hr'.1.1
    have h2 : r + t₀ < t₀ := hr'.2
    exact ⟨by linarith, by linarith⟩
  have hlt₁ : ∀ r ∈ Ico a₂ 0, (r - -t₀) / ((1 : ℝ≥0) : ℝ) ^ 2 < 0 := fun r hr => by
    have h2 : r < 0 := hr.2
    rw [hone]
    linarith
  refine ⟨{ times := Ico a₂ 0
            subset_left := Ico_subset_Icc_self
            subset_right := fun r hr => hR r hr
            null_left := by
              change volume (Icc a₂ 0 \ Ico a₂ 0) = 0
              rw [Icc_sdiff_Ico_same ha₂.1.1]
              exact measure_singleton 0
            null_right := measure_mono_null (t := ∅)
              (fun r (hr : r ∈ (pairR hflow₁ hK₁ ha₁ p₁ T x (-t₀)).times \ Ico a₂ 0) =>
                (hr.2 (hback r hr.1)).elim) measure_empty
            iso := { slice := fun r => uSliceIso (x := x) hg' r (Ico_subset_Icc_self r.2) (hR r r.2)
                       r.2.2 (hlt₁ r r.2)
                     map_kernel := ?_ }
            map_probability := ?_ }, fun r hr hlt => ⟨hr.1, hlt⟩,
    fun r hr v => rVal_uSliceIso (x := x) hg' r (Ico_subset_Icc_self hr) (hR r hr) hr.2
      (hlt₁ r hr) v⟩
  · intro s t hst y
    have hsR := hR s s.2
    have htR := hR t t.2
    have hst' : (s : ℝ) ≤ t := hst
    have hs1 : a₂ ≤ (s : ℝ) := s.2.1
    have ht2 : (t : ℝ) < 0 := t.2.2
    apply (rVal_measurableEmbedding hflow₁ hK₁ ha₁ p₁ T x ⟨s, hsR⟩).map_injective
    refine (Measure.map_map (rVal_measurableEmbedding hflow₁ hK₁ ha₁ p₁ T x ⟨s, hsR⟩).measurable
      (uSliceIso (x := x) hg' s (Ico_subset_Icc_self s.2) hsR s.2.2
        (hlt₁ s s.2)).continuous.measurable).trans ?_
    refine (congrArg (fun f => Measure.map f _)
      (funext (rVal_uSliceIso (x := x) hg' s (Ico_subset_Icc_self s.2) hsR s.2.2
        (hlt₁ s s.2)))).trans ?_
    refine (supVal_map_kernel hflow₂ hK₂ ha₂ p₂ ⟨s, Ico_subset_Icc_self s.2⟩
      ⟨t, Ico_subset_Icc_self t.2⟩ hst y).trans ?_
    refine Eq.trans ?_ (rVal_map_kernel hflow₁ hK₁ ha₁ p₁ T x ⟨s, hsR⟩ ⟨t, htR⟩ hst _).symm
    refine Eq.trans ?_ (congrArg (fun q => conjugateKernelMeasure g₁ K₁
      (MetricFlow.parabolicPreTime (⟨t, htR⟩ : (pairR hflow₁ hK₁ ha₁ p₁ T x (-t₀)).times))
      q (MetricFlow.parabolicPreTime (⟨s, hsR⟩ : (pairR hflow₁ hK₁ ha₁ p₁ T x (-t₀)).times)))
      (rVal_uSliceIso (x := x) hg' t (Ico_subset_Icc_self t.2) htR t.2.2 (hlt₁ t t.2) y)).symm
    have key : ∀ q : M, conjugateKernelMeasure g₂ K₂ (t : ℝ) q (s : ℝ) =
        conjugateKernelMeasure g₁ K₁ (((t : ℝ) - -t₀) / ((1 : ℝ≥0) : ℝ) ^ 2) q
          (((s : ℝ) - -t₀) / ((1 : ℝ≥0) : ℝ) ^ 2) := fun q => by
      rw [hone, hone]
      have hk' := hk ((s : ℝ) + t₀) ((t : ℝ) + t₀) (by linarith) (by linarith) (by linarith) q
      rw [hone', hone'] at hk'
      exact hk'.symm
    exact key _
  · intro r
    have hrR := hR r r.2
    have hr1 : a₂ ≤ (r : ℝ) := r.2.1
    have hr2 : (r : ℝ) < 0 := r.2.2
    apply (rVal_measurableEmbedding hflow₁ hK₁ ha₁ p₁ T x ⟨r, hrR⟩).map_injective
    refine (Measure.map_map (rVal_measurableEmbedding hflow₁ hK₁ ha₁ p₁ T x ⟨r, hrR⟩).measurable
      (uSliceIso (x := x) hg' r (Ico_subset_Icc_self r.2) hrR r.2.2
        (hlt₁ r r.2)).continuous.measurable).trans ?_
    refine (congrArg (fun f => Measure.map f _)
      (funext (rVal_uSliceIso (x := x) hg' r (Ico_subset_Icc_self r.2) hrR r.2.2
        (hlt₁ r r.2)))).trans ?_
    refine (supVal_map_probability hflow₂ hK₂ ha₂ p₂ ⟨r, Ico_subset_Icc_self r.2⟩).trans ?_
    refine Eq.trans ?_ (rVal_map_probability hflow₁ hK₁ ha₁ p₁ T x ⟨r, hrR⟩).symm
    have key : conjugateKernelMeasure g₂ K₂ 0 p₂ (r : ℝ) =
        conjugateKernelMeasure g₁ K₁ (T : ℝ) (supVal hflow₁ hK₁ ha₁ p₁ T x)
          (((r : ℝ) - -t₀) / ((1 : ℝ≥0) : ℝ) ^ 2) := by
      rw [hx, hone]
      have hk' := hk ((r : ℝ) + t₀) T (by linarith) (by linarith) hT.le p₂
      have h0 : ((T : ℝ) - t₀) / ((1 : ℝ≥0) : ℝ) ^ 2 = 0 := by
        rw [hT, sub_self, zero_div]
      rw [h0, hone'] at hk'
      exact hk'.symm
    exact key

end RowSlabUnshift

/-! ## Child 2-Gen and the `n = 4` child 2 -/

/-- **Child 2-Gen of (a′-Gen), proved**: the base slab pair is almost always isometric to the
re-pointed forward slab pair shifted by `+1/2`, at every base time `u < 0`, keeping the points
of `M`. The inputs are those of `CentredSplitRowsGen.slabIdentification`. -/
theorem centredBaseRowValIsoGen {n : ℕ} : CentredBaseRowValIsoStatementGen.{u} E n := by
  intro _ Φ A X y s p B δ D h Y hent Y' hent' i xp hxt hxp
  have ha : (h.pastLimitRow Y hent i).shiftStart =
      (h.baseRow Y' hent' i).shiftStart + -1 / 2 := by
    rw [h.pastLimitRow_shiftStart, h.baseRow_shiftStart_eq]
    ring
  obtain ⟨ε, htimes, hval⟩ := RowSlabUnshift.exists_aeIsometry_unshift (M := (X i).data.M)
    (h.pastLimitRow Y hent i).shift_isRicciFlowOn
    (h.pastLimitRow Y hent i).shift_isEvolvingHeatKernelOn
    (h.baseRow Y' hent' i).shift_isRicciFlowOn (h.baseRow Y' hent' i).shift_isEvolvingHeatKernelOn
    (h.pastLimitRow Y hent i).isGreatest_slab (h.baseRow Y' hent' i).isGreatest_slab _ (p i)
    (t₀ := -1 / 2) (by norm_num) ha (h.shiftMetric_eq Y hent Y' hent' i)
    (fun v w hv hvw hw q => h.shift_conjugateKernelMeasure_eq Y hent Y' hent' i hv hvw hw
      (preTime_one_half w) (preTime_one_half v) q)
    xp.time xp.point hxt hxp (1 / 2) (by norm_num)
  exact ⟨ε, htimes, hval⟩

/-- **Child 2 of (a′) at `n = 4`, proved** (`CentredBaseRowValIsoStatement`); the inputs are
those of `centredBaseRowSlabIdentification`. -/
theorem centredBaseRowValIso : CentredBaseRowValIsoStatement.{u} E := by
  intro _ _ A X e y w T₀ L z p B δ D h Y hent Y' hent' i xp hxt hxp
  have ha : (h.limitRow Y hent i).shiftStart = (h.baseRow Y' hent' i).shiftStart + -1 / 2 := by
    rw [h.limitRow_shiftStart_eq, h.baseRow_shiftStart_eq]
    ring
  obtain ⟨ε, htimes, hval⟩ := RowSlabUnshift.exists_aeIsometry_unshift (M := (X i).data.M)
    (h.limitRow Y hent i).shift_isRicciFlowOn (h.limitRow Y hent i).shift_isEvolvingHeatKernelOn
    (h.baseRow Y' hent' i).shift_isRicciFlowOn (h.baseRow Y' hent' i).shift_isEvolvingHeatKernelOn
    (h.limitRow Y hent i).isGreatest_slab (h.baseRow Y' hent' i).isGreatest_slab _ (p i)
    (t₀ := -1 / 2) (by norm_num) ha (h.shiftMetric_eq Y hent Y' hent' i)
    (fun s t hs hst ht q => h.shift_conjugateKernelMeasure_eq Y hent Y' hent' i hs hst ht
      (preTime_one_half t) (preTime_one_half s) q)
    xp.time xp.point hxt hxp (1 / 2) (by norm_num)
  exact ⟨ε, htimes, hval⟩

/-- **(a′-Gen) over children 4 and 6 only**: child 2-Gen is `centredBaseRowValIsoGen` and
child 5 is J309's `basePastRepointedIso`. -/
theorem centredPastBaseChangeTransportGen'_of_regularIff_shiftPoint {n : ℕ}
    (h4 : BasePastRegularIffStatement.{u}) (h6 : ShiftTransportPointStatement.{u}) :
    CentredPastBaseChangeTransportStatementGen'.{u} E n :=
  centredPastBaseChangeTransportGen'_of_children centredBaseRowValIsoGen h4
    basePastRepointedIso h6

end RicciFlow.Bamler.Structure
