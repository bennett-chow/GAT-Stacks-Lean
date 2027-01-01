/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredBaseChangeFlowIsometryChildren
import RicciFlow.Bamler.Structure.LimitRowWholePrimeDenseWindow
import RicciFlow.Bamler.Structure.ClosedUnitSourceRegularPole
import RicciFlow.Analysis.Heat.Evolving.KernelMeasureScaling

/-! # Row identification of the base slab (`CentredBaseRowSlabIdentificationStatement`)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7123–7125: the base rows are the forward rows pointed at `(pᵢ, zᵢ)`.

Write `a = zᵢ - δᵢ⁻¹`. The forward row is pointed at `(pᵢ, zᵢ + 1/2)` with the regular-slab
kernel on `[a, zᵢ + 1/2]`; the base row at `(pᵢ, zᵢ)` with the regular-slab kernel on `[a, zᵢ]`.
Forward shifted time `t` is real time `zᵢ + 1/2 + t`, base shifted time `t + 1/2`.

* Both regular-slab kernels agree with the supplied kernel at positive gap on `[a, zᵢ]`
  (`ClosedUnitRicciSource.atRegularPole_kernel_eq`), so the conjugate kernel measures agree
  (`pole_base_conjugateKernelMeasure_eq`), and after the time translations
  (`conjugateKernelMeasure_rescaled` at scale `1`) the shifted rows have the same conjugate
  kernel measures at corresponding times (`shift_conjugateKernelMeasure_eq`).
* The shifted metrics agree at corresponding times (`shiftMetric_eq`).
* Both pole kernels have full support before their poles
  (`LimitRow.slabConjugate_support_eq_univ_of_lt`), so the slice maps are the identity of `M`
  re-wrapped in the two support subtypes and in `ScaledMetric 1` (`rowSliceIso`).
* The re-pointed distinguished flow is the forward kernel from `(pᵢ, zᵢ)`, which is the base
  pole kernel.

The common time set is the whole re-pointed time set `[a - zᵢ - 1/2, -1/2)`, equal to the
shifted base time set `[a - zᵢ, 0) - 1/2`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair Bamler.SmoothFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every point of a limit-row slab slice before the pole lies in the support of the pole
kernel. -/
theorem LimitRow.mem_slabConjugate_support [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : LimitRow.{u} E Y) (t : Icc Z.shiftStart 0) (ht : (t : ℝ) < 0) (q : Z.slabFlow.Slice t) :
    q ∈ (Z.slabConjugate.probability t : Measure (Z.slabFlow.Slice t)).support := by
  rw [Z.slabConjugate_support_eq_univ_of_lt t ht]
  exact mem_univ q

/-- The shifted preimage time at scale `1` and shift `-1/2` is `t + 1/2`. -/
theorem preTime_one_half (t : ℝ) : (t - -1 / 2) / ((1 : ℝ≥0) : ℝ) ^ 2 = t + 1 / 2 := by
  rw [NNReal.coe_one, one_pow, div_one]
  ring

/-! ## A generic shift identification of two slab support pairs -/

namespace RowSlabShift

variable [NeZero (Module.finrank ℝ E)]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M]

/-- The original metric flow of a Ricci flow with a heat kernel on the slab `[a, 0]`. -/
abbrev slabMF {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {K : KernelFunction M} {a : ℝ}
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g (Icc a 0))
    (hK : IsEvolvingHeatKernelOn g (Icc a 0) K) : MetricFlow.{u} (Icc a 0) :=
  metricFlowOfRicciFlowOn ordConnected_Icc hflow hK

/-- The support pair of the conjugate heat kernel based at `(p, 0)`. -/
abbrev slabSP {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {K : KernelFunction M} {a : ℝ}
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g (Icc a 0))
    (hK : IsEvolvingHeatKernelOn g (Icc a 0) K) (ha : IsGreatest (Icc a 0) 0) (p : M) :
    MetricFlowPair.{u} (Icc a 0) :=
  ofConjugateHeatFlowSupport ((slabMF hflow hK).conjugateHeatKernelOfGreatest ha p)

/-- Before the pole, the pole kernel has full support (`Prop_supp_XX`). -/
theorem slabSP_support_eq_univ {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {K : KernelFunction M} {a : ℝ} (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g (Icc a 0))
    (hK : IsEvolvingHeatKernelOn g (Icc a 0) K) (ha : IsGreatest (Icc a 0) 0) (p : M)
    (t : Icc a 0) (ht : (t : ℝ) < 0) :
    (((slabMF hflow hK).conjugateHeatKernelOfGreatest ha p).probability t :
      Measure ((slabMF hflow hK).Slice t)).support = univ := by
  rw [MetricFlow.ConjugateHeatFlow.support_eq_sliceSupport _ _ t ⟨0, ha.1⟩ ht]
  unfold slabMF metricFlowOfRicciFlowOn
  exact sliceSupport_evolvingMetricFlowOfSuperRicciFlowOn_eq_univ ordConnected_Icc _ _ _
    (t := ⟨0, ha.1⟩) ht

/-- A type-changing identity: slice points read in `M`. -/
abbrev toM (q : M) : M := q

section Single

variable {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {K : KernelFunction M} {a : ℝ}
  (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g (Icc a 0))
  (hK : IsEvolvingHeatKernelOn g (Icc a 0) K) (ha : IsGreatest (Icc a 0) 0) (p : M)

/-- A point of the support pair, read in `M`. -/
def supVal (u : Icc a 0) (y : (slabSP hflow hK ha p).flow.Slice u) : M := toM y.val

theorem supVal_measurableEmbedding (u : Icc a 0) :
    MeasurableEmbedding (supVal hflow hK ha p u) :=
  (MeasurableEmbedding.id (α := M)).comp
    (((slabMF hflow hK).conjugateHeatKernelOfGreatest ha p).restrictSupport_measurableEmbedding u)

/-- The kernels of the support pair, read in `M`, are the conjugate kernel measures. -/
theorem supVal_map_kernel (s t : Icc a 0) (hst : s ≤ t)
    (z : (slabSP hflow hK ha p).flow.Slice t) :
    ((slabSP hflow hK ha p).flow.kernel s t hst z).map (supVal hflow hK ha p s) =
      conjugateKernelMeasure g K t (supVal hflow hK ha p t z) s := by
  refine (Measure.map_map measurable_id
    (((slabMF hflow hK).conjugateHeatKernelOfGreatest ha p).restrictSupport_measurableEmbedding
      s).measurable).symm.trans ?_
  refine (congrArg (Measure.map id)
    (((slabMF hflow hK).conjugateHeatKernelOfGreatest ha p).restrictSupport_map_kernel s t hst
      z)).trans ?_
  refine (congrArg (Measure.map id)
    (metricFlowOfRicciFlowOn_kernel ordConnected_Icc hflow hK hst z.val)).trans ?_
  exact Measure.map_id

/-- The distinguished measures of the support pair, read in `M`, are the pole kernel. -/
theorem supVal_map_probability (u : Icc a 0) :
    ((slabSP hflow hK ha p).conjugate.probability u :
        Measure ((slabSP hflow hK ha p).flow.Slice u)).map (supVal hflow hK ha p u) =
      conjugateKernelMeasure g K 0 p u := by
  refine (Measure.map_map measurable_id
    (((slabMF hflow hK).conjugateHeatKernelOfGreatest ha p).restrictSupport_measurableEmbedding
      u).measurable).symm.trans ?_
  refine (congrArg (Measure.map id)
    (((slabMF hflow hK).conjugateHeatKernelOfGreatest ha p).map_onSupport_probability
      u)).trans ?_
  refine (congrArg (Measure.map id)
    ((slabMF hflow hK).conjugateHeatKernelOfGreatest_probability ha p u)).trans ?_
  refine (congrArg (Measure.map id) (metricFlowOfRicciFlowOn_kernel ordConnected_Icc hflow hK
    (s := u) (t := ⟨0, ha.1⟩) (ha.2 u.2) p)).trans ?_
  exact Measure.map_id

/-- Reading back a point of `M` placed in a support slice. -/
theorem supVal_symm (u : Icc a 0) (hu : (u : ℝ) < 0) (z : (slabMF hflow hK).Slice u) :
    supVal hflow hK ha p u ((ofConjugateHeatFlowSupportSliceIsometry _ u
      (slabSP_support_eq_univ hflow hK ha p u hu)).symm z) = toM z :=
  rfl

/-- The inclusion of a support slice, read in `M`. -/
theorem toM_inclusion (u : Icc a 0) (hu : (u : ℝ) < 0)
    (y : (slabSP hflow hK ha p).flow.Slice u) :
    toM (ofConjugateHeatFlowSupportSliceIsometry _ u
      (slabSP_support_eq_univ hflow hK ha p u hu) y) = supVal hflow hK ha p u y :=
  rfl

end Single

variable {g₁ g₂ : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {K₁ K₂ : KernelFunction M}
  {a₁ a₂ t₀ : ℝ}

/-- The identity of `M`, from the flow slice of the first flow at `t` to the flow slice of the
second at `t - t₀`, rescaled by `1`. -/
def midIso (hflow₁ : RicciFlow.Geometry.Flow.IsRicciFlowOn g₁ (Icc a₁ 0))
    (hK₁ : IsEvolvingHeatKernelOn g₁ (Icc a₁ 0) K₁)
    (hflow₂ : RicciFlow.Geometry.Flow.IsRicciFlowOn g₂ (Icc a₂ 0))
    (hK₂ : IsEvolvingHeatKernelOn g₂ (Icc a₂ 0) K₂)
    (hg : ∀ t : ℝ, g₁ t = g₂ ((t - t₀) / ((1 : ℝ≥0) : ℝ) ^ 2))
    (t : ℝ) (ht₁ : t ∈ Icc a₁ 0) (ht₂ : (t - t₀) / ((1 : ℝ≥0) : ℝ) ^ 2 ∈ Icc a₂ 0) :
    (slabMF hflow₁ hK₁).Slice ⟨t, ht₁⟩ ≃ᵢ ScaledMetric 1 ((slabMF hflow₂ hK₂).Slice ⟨_, ht₂⟩) where
  toEquiv := (Equiv.refl M).trans (ScaledMetric.equiv 1 _)
  isometry_toFun a b := by
    change ((1 : ℝ≥0) : ℝ≥0∞) * riemannianEDistOf (g₂ ((t - t₀) / ((1 : ℝ≥0) : ℝ) ^ 2))
        (a : M) (b : M) = riemannianEDistOf (g₁ t) (a : M) (b : M)
    rw [ENNReal.coe_one, one_mul, hg t]

theorem toM_midIso (hflow₁ : RicciFlow.Geometry.Flow.IsRicciFlowOn g₁ (Icc a₁ 0))
    (hK₁ : IsEvolvingHeatKernelOn g₁ (Icc a₁ 0) K₁)
    (hflow₂ : RicciFlow.Geometry.Flow.IsRicciFlowOn g₂ (Icc a₂ 0))
    (hK₂ : IsEvolvingHeatKernelOn g₂ (Icc a₂ 0) K₂)
    (hg : ∀ t : ℝ, g₁ t = g₂ ((t - t₀) / ((1 : ℝ≥0) : ℝ) ^ 2))
    (t : ℝ) (ht₁ : t ∈ Icc a₁ 0) (ht₂ : (t - t₀) / ((1 : ℝ≥0) : ℝ) ^ 2 ∈ Icc a₂ 0)
    (z : (slabMF hflow₁ hK₁).Slice ⟨t, ht₁⟩) :
    toM (midIso hflow₁ hK₁ hflow₂ hK₂ hg t ht₁ ht₂ z).val = toM z :=
  rfl

section Pairs

variable (hflow₁ : RicciFlow.Geometry.Flow.IsRicciFlowOn g₁ (Icc a₁ 0))
  (hK₁ : IsEvolvingHeatKernelOn g₁ (Icc a₁ 0) K₁)
  (hflow₂ : RicciFlow.Geometry.Flow.IsRicciFlowOn g₂ (Icc a₂ 0))
  (hK₂ : IsEvolvingHeatKernelOn g₂ (Icc a₂ 0) K₂)
  (ha₁ : IsGreatest (Icc a₁ 0) 0) (ha₂ : IsGreatest (Icc a₂ 0) 0) (p₁ p₂ : M)
  (T : (slabSP hflow₁ hK₁ ha₁ p₁).times) (x : (slabSP hflow₁ hK₁ ha₁ p₁).flow.Slice T)

/-- The first pair re-pointed at `x`. -/
abbrev pairP : MetricFlowPair.{u} (Icc a₁ 0 ∩ Iio (T : ℝ)) :=
  (slabSP hflow₁ hK₁ ha₁ p₁).repointed T x

/-- The second pair on `[a₂, 0)`, shifted by `t₀`. -/
abbrev pairQ (t₀ : ℝ) : MetricFlowPair.{u} (MetricFlow.parabolicTimes (Ico a₂ 0) 1 t₀) :=
  ((slabSP hflow₂ hK₂ ha₂ p₂).restrict (Ico_subset_Icc_self : Ico a₂ 0 ⊆ Icc a₂ 0)).parabolicRescale
    1 t₀

/-- A point of the re-pointed pair, read in `M`. -/
def pVal (u : (pairP hflow₁ hK₁ ha₁ p₁ T x).times)
    (y : (pairP hflow₁ hK₁ ha₁ p₁ T x).flow.Slice u) : M :=
  supVal hflow₁ hK₁ ha₁ p₁ ⟨u, u.2.1⟩ y

theorem pVal_measurableEmbedding (u : (pairP hflow₁ hK₁ ha₁ p₁ T x).times) :
    MeasurableEmbedding (pVal hflow₁ hK₁ ha₁ p₁ T x u) :=
  supVal_measurableEmbedding hflow₁ hK₁ ha₁ p₁ ⟨u, u.2.1⟩

theorem pVal_map_kernel (s t : (pairP hflow₁ hK₁ ha₁ p₁ T x).times) (hst : s ≤ t)
    (y : (pairP hflow₁ hK₁ ha₁ p₁ T x).flow.Slice t) :
    ((pairP hflow₁ hK₁ ha₁ p₁ T x).flow.kernel s t hst y).map (pVal hflow₁ hK₁ ha₁ p₁ T x s) =
      conjugateKernelMeasure g₁ K₁ t (pVal hflow₁ hK₁ ha₁ p₁ T x t y) s :=
  supVal_map_kernel hflow₁ hK₁ ha₁ p₁ ⟨s, s.2.1⟩ ⟨t, t.2.1⟩ hst y

theorem pVal_map_probability (s : (pairP hflow₁ hK₁ ha₁ p₁ T x).times) :
    ((pairP hflow₁ hK₁ ha₁ p₁ T x).conjugate.probability s :
        Measure ((pairP hflow₁ hK₁ ha₁ p₁ T x).flow.Slice s)).map
        (pVal hflow₁ hK₁ ha₁ p₁ T x s) =
      conjugateKernelMeasure g₁ K₁ T (supVal hflow₁ hK₁ ha₁ p₁ T x) s :=
  supVal_map_kernel hflow₁ hK₁ ha₁ p₁ ⟨s, s.2.1⟩ T (le_of_lt (show (s : ℝ) < T from s.2.2)) x

/-- A point of the shifted pair, read in `M`. -/
def qVal (u : (pairQ hflow₂ hK₂ ha₂ p₂ t₀).times)
    (y : (pairQ hflow₂ hK₂ ha₂ p₂ t₀).flow.Slice u) : M :=
  supVal hflow₂ hK₂ ha₂ p₂ ⟨((u : ℝ) - t₀) / ((1 : ℝ≥0) : ℝ) ^ 2,
    (MetricFlow.parabolicPreTime u).2.2⟩ y.val

theorem qVal_measurableEmbedding (u : (pairQ hflow₂ hK₂ ha₂ p₂ t₀).times) :
    MeasurableEmbedding (qVal hflow₂ hK₂ ha₂ p₂ u) :=
  (supVal_measurableEmbedding hflow₂ hK₂ ha₂ p₂ ⟨_, (MetricFlow.parabolicPreTime u).2.2⟩).comp
    (ScaledMetric.measurableEquiv 1 (((slabSP hflow₂ hK₂ ha₂ p₂).restrict
      (Ico_subset_Icc_self : Ico a₂ 0 ⊆ Icc a₂ 0)).flow.Slice
        (MetricFlow.parabolicPreTime u))).symm.measurableEmbedding

theorem qVal_mk (u : (pairQ hflow₂ hK₂ ha₂ p₂ t₀).times)
    (w : (slabSP hflow₂ hK₂ ha₂ p₂).flow.Slice
      ⟨((u : ℝ) - t₀) / ((1 : ℝ≥0) : ℝ) ^ 2, (MetricFlow.parabolicPreTime u).2.2⟩) :
    qVal hflow₂ hK₂ ha₂ p₂ u (ScaledMetric.mk w) = supVal hflow₂ hK₂ ha₂ p₂
      ⟨((u : ℝ) - t₀) / ((1 : ℝ≥0) : ℝ) ^ 2, (MetricFlow.parabolicPreTime u).2.2⟩ w :=
  rfl

theorem qVal_map_kernel (s t : (pairQ hflow₂ hK₂ ha₂ p₂ t₀).times) (hst : s ≤ t)
    (y : (pairQ hflow₂ hK₂ ha₂ p₂ t₀).flow.Slice t) :
    ((pairQ hflow₂ hK₂ ha₂ p₂ t₀).flow.kernel s t hst y).map (qVal hflow₂ hK₂ ha₂ p₂ s) =
      conjugateKernelMeasure g₂ K₂ (MetricFlow.parabolicPreTime t) (qVal hflow₂ hK₂ ha₂ p₂ t y)
        (MetricFlow.parabolicPreTime s) := by
  have h1 := ((slabSP hflow₂ hK₂ ha₂ p₂).restrict
    (Ico_subset_Icc_self : Ico a₂ 0 ⊆ Icc a₂ 0)).flow.parabolicRescale_kernel_apply 1 t₀ hst y.val
  refine (congrArg (Measure.map (qVal hflow₂ hK₂ ha₂ p₂ s)) h1).trans ?_
  refine (Measure.map_map (qVal_measurableEmbedding hflow₂ hK₂ ha₂ p₂ s).measurable
    (MeasurableEquiv.measurable _)).trans ?_
  exact supVal_map_kernel hflow₂ hK₂ ha₂ p₂ ⟨_, (MetricFlow.parabolicPreTime s).2.2⟩
    ⟨_, (MetricFlow.parabolicPreTime t).2.2⟩ (MetricFlow.parabolicPreTime_le_iff.mpr hst) y.val

theorem qVal_map_probability (s : (pairQ hflow₂ hK₂ ha₂ p₂ t₀).times) :
    ((pairQ hflow₂ hK₂ ha₂ p₂ t₀).conjugate.probability s :
        Measure ((pairQ hflow₂ hK₂ ha₂ p₂ t₀).flow.Slice s)).map (qVal hflow₂ hK₂ ha₂ p₂ s) =
      conjugateKernelMeasure g₂ K₂ 0 p₂ (MetricFlow.parabolicPreTime s) := by
  refine (Measure.map_map (qVal_measurableEmbedding hflow₂ hK₂ ha₂ p₂ s).measurable
    (MeasurableEquiv.measurable _)).trans ?_
  exact supVal_map_probability hflow₂ hK₂ ha₂ p₂ ⟨_, (MetricFlow.parabolicPreTime s).2.2⟩

variable {hflow₁ hK₁ ha₁ p₁ T x hflow₂ hK₂ ha₂ p₂}

/-- **The slice identification**: the identity of `M`, from the re-pointed pair at `r` to the
shifted pair at `r`; both supports are everything. -/
def sliceIso (hg : ∀ t : ℝ, g₁ t = g₂ ((t - t₀) / ((1 : ℝ≥0) : ℝ) ^ 2)) (r : ℝ)
    (hrP : r ∈ (pairP hflow₁ hK₁ ha₁ p₁ T x).times)
    (hrQ : (r - t₀) / ((1 : ℝ≥0) : ℝ) ^ 2 ∈ Ico a₂ 0 ∩ Icc a₂ 0) (hlt₁ : r < 0) :
    (pairP hflow₁ hK₁ ha₁ p₁ T x).flow.Slice ⟨r, hrP⟩ ≃ᵢ
      (pairQ hflow₂ hK₂ ha₂ p₂ t₀).flow.Slice ⟨r, hrQ⟩ :=
  (ofConjugateHeatFlowSupportSliceIsometry _ ⟨r, hrP.1⟩
    (slabSP_support_eq_univ hflow₁ hK₁ ha₁ p₁ ⟨r, hrP.1⟩ hlt₁)).trans
    ((midIso hflow₁ hK₁ hflow₂ hK₂ hg r hrP.1 hrQ.2).trans (ScaledMetric.congr 1
      (ofConjugateHeatFlowSupportSliceIsometry _ ⟨_, hrQ.2⟩
        (slabSP_support_eq_univ hflow₂ hK₂ ha₂ p₂ ⟨_, hrQ.2⟩ hrQ.1.2)).symm))

theorem sliceIso_apply (hg : ∀ t : ℝ, g₁ t = g₂ ((t - t₀) / ((1 : ℝ≥0) : ℝ) ^ 2)) (r : ℝ)
    (hrP : r ∈ (pairP hflow₁ hK₁ ha₁ p₁ T x).times)
    (hrQ : (r - t₀) / ((1 : ℝ≥0) : ℝ) ^ 2 ∈ Ico a₂ 0 ∩ Icc a₂ 0) (hlt₁ : r < 0)
    (y : (pairP hflow₁ hK₁ ha₁ p₁ T x).flow.Slice ⟨r, hrP⟩) :
    sliceIso hg r hrP hrQ hlt₁ y = ScaledMetric.mk ((ofConjugateHeatFlowSupportSliceIsometry _
      ⟨_, hrQ.2⟩ (slabSP_support_eq_univ hflow₂ hK₂ ha₂ p₂ ⟨_, hrQ.2⟩ hrQ.1.2)).symm
        (midIso hflow₁ hK₁ hflow₂ hK₂ hg r hrP.1 hrQ.2
          (ofConjugateHeatFlowSupportSliceIsometry _ ⟨r, hrP.1⟩
            (slabSP_support_eq_univ hflow₁ hK₁ ha₁ p₁ ⟨r, hrP.1⟩ hlt₁) y)).val) :=
  rfl

/-- The slice identification keeps the points of `M`. -/
theorem qVal_sliceIso (hg : ∀ t : ℝ, g₁ t = g₂ ((t - t₀) / ((1 : ℝ≥0) : ℝ) ^ 2)) (r : ℝ)
    (hrP : r ∈ (pairP hflow₁ hK₁ ha₁ p₁ T x).times)
    (hrQ : (r - t₀) / ((1 : ℝ≥0) : ℝ) ^ 2 ∈ Ico a₂ 0 ∩ Icc a₂ 0) (hlt₁ : r < 0)
    (y : (pairP hflow₁ hK₁ ha₁ p₁ T x).flow.Slice ⟨r, hrP⟩) :
    qVal hflow₂ hK₂ ha₂ p₂ ⟨r, hrQ⟩ (sliceIso hg r hrP hrQ hlt₁ y) =
      pVal hflow₁ hK₁ ha₁ p₁ T x ⟨r, hrP⟩ y :=
  (congrArg (qVal hflow₂ hK₂ ha₂ p₂ ⟨r, hrQ⟩) (sliceIso_apply hg r hrP hrQ hlt₁ y)).trans <|
    (qVal_mk hflow₂ hK₂ ha₂ p₂ ⟨r, hrQ⟩ _).trans <|
    (supVal_symm hflow₂ hK₂ ha₂ p₂ ⟨_, hrQ.2⟩ hrQ.1.2 _).trans <|
    (toM_midIso hflow₁ hK₁ hflow₂ hK₂ hg r hrP.1 hrQ.2 _).trans
    (toM_inclusion hflow₁ hK₁ ha₁ p₁ ⟨r, hrP.1⟩ hlt₁ y)

end Pairs

/-- **Generic shift identification.** Two Ricci flows on `[a₁, 0]` and `[a₂, 0]` over the same
closed manifold whose metrics agree under `t ↦ t - t₀` and whose conjugate kernel measures agree
on `[a₁, t₀]` (with `a₁ = a₂ + t₀`, `t₀ < 0`): the support pair of the first, re-pointed at a
point `x` of time `t₀` with value `p₂`, is almost-always isometric, at every one of its times, to
the support pair of the second, pointed at `(p₂, 0)`, restricted to `[a₂, 0)` and shifted by
`t₀`. The isometry is the identity of `M` at every time. -/
theorem isAEIsometricOn_repointed_shift
    (hflow₁ : RicciFlow.Geometry.Flow.IsRicciFlowOn g₁ (Icc a₁ 0))
    (hK₁ : IsEvolvingHeatKernelOn g₁ (Icc a₁ 0) K₁)
    (hflow₂ : RicciFlow.Geometry.Flow.IsRicciFlowOn g₂ (Icc a₂ 0))
    (hK₂ : IsEvolvingHeatKernelOn g₂ (Icc a₂ 0) K₂)
    (ha₁ : IsGreatest (Icc a₁ 0) 0) (ha₂ : IsGreatest (Icc a₂ 0) 0) (p₁ p₂ : M)
    (ht₀ : t₀ < 0) (ha : a₁ = a₂ + t₀)
    (hg : ∀ t : ℝ, g₁ t = g₂ ((t - t₀) / ((1 : ℝ≥0) : ℝ) ^ 2))
    (hk : ∀ s t : ℝ, a₁ ≤ s → s ≤ t → t ≤ t₀ → ∀ q : M,
      conjugateKernelMeasure g₁ K₁ t q s = conjugateKernelMeasure g₂ K₂
        ((t - t₀) / ((1 : ℝ≥0) : ℝ) ^ 2) q ((s - t₀) / ((1 : ℝ≥0) : ℝ) ^ 2))
    (T : (slabSP hflow₁ hK₁ ha₁ p₁).times) (x : (slabSP hflow₁ hK₁ ha₁ p₁).flow.Slice T)
    (hT : (T : ℝ) = t₀) (hx : supVal hflow₁ hK₁ ha₁ p₁ T x = p₂) :
    (pairP hflow₁ hK₁ ha₁ p₁ T x).IsAEIsometricOn (pairQ hflow₂ hK₂ ha₂ p₂ t₀)
      (pairP hflow₁ hK₁ ha₁ p₁ T x).times := by
  have hone : ∀ r : ℝ, (r - t₀) / ((1 : ℝ≥0) : ℝ) ^ 2 = r - t₀ := fun r => by
    rw [NNReal.coe_one, one_pow, div_one]
  have hτ' : ∀ r ∈ Icc a₁ 0 ∩ Iio (T : ℝ),
      (r - t₀) / ((1 : ℝ≥0) : ℝ) ^ 2 ∈ Ico a₂ 0 ∩ Icc a₂ 0 := by
    intro r hr
    have h1 : a₁ ≤ r := hr.1.1
    have h2 : r < (T : ℝ) := hr.2
    rw [hone]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hback : ∀ r ∈ MetricFlow.parabolicTimes (Ico a₂ 0 ∩ Icc a₂ 0) 1 t₀,
      r ∈ Icc a₁ 0 ∩ Iio (T : ℝ) := by
    intro r hr
    have hr' : (r - t₀) / ((1 : ℝ≥0) : ℝ) ^ 2 ∈ Ico a₂ 0 ∩ Icc a₂ 0 := hr
    rw [hone] at hr'
    have h1 := hr'.1.1
    have h2 := hr'.1.2
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    change r < (T : ℝ)
    linarith
  have hlt₁ : ∀ r ∈ Icc a₁ 0 ∩ Iio (T : ℝ), r < 0 := fun r hr => by
    have h2 : r < (T : ℝ) := hr.2
    linarith
  refine ⟨{ times := (pairP hflow₁ hK₁ ha₁ p₁ T x).times
            subset_left := subset_rfl
            subset_right := fun r hr => hτ' r hr
            null_left := measure_mono_null (fun r hr => (hr.2 hr.1).elim) measure_empty
            null_right := measure_mono_null (fun r hr => (hr.2 (hback r hr.1)).elim)
              measure_empty
            iso := { slice := fun r => sliceIso hg r r.2 (hτ' r r.2) (hlt₁ r r.2)
                     map_kernel := ?_ }
            map_probability := ?_ }, subset_rfl⟩
  · intro s t hst y
    have hsQ := hτ' s s.2
    have htQ := hτ' t t.2
    have hst' : (s : ℝ) ≤ t := hst
    have htT : (t : ℝ) ≤ t₀ := by
      have h2 : (t : ℝ) < (T : ℝ) := t.2.2
      linarith
    apply (qVal_measurableEmbedding hflow₂ hK₂ ha₂ p₂ (t₀ := t₀) ⟨s, hsQ⟩).map_injective
    refine (Measure.map_map (qVal_measurableEmbedding hflow₂ hK₂ ha₂ p₂ ⟨s, hsQ⟩).measurable
      (sliceIso hg s s.2 hsQ (hlt₁ s s.2)).continuous.measurable).trans ?_
    refine (congrArg (fun f => Measure.map f _)
      (funext (qVal_sliceIso hg s s.2 hsQ (hlt₁ s s.2)))).trans ?_
    refine (pVal_map_kernel hflow₁ hK₁ ha₁ p₁ T x ⟨s, s.2⟩ ⟨t, t.2⟩ hst y).trans ?_
    refine (hk s t s.2.1.1 hst' htT _).trans ?_
    refine (congrArg (fun q => conjugateKernelMeasure g₂ K₂
      (((t : ℝ) - t₀) / ((1 : ℝ≥0) : ℝ) ^ 2) q (((s : ℝ) - t₀) / ((1 : ℝ≥0) : ℝ) ^ 2))
      (qVal_sliceIso (hflow₂ := hflow₂) (hK₂ := hK₂) (ha₂ := ha₂) (p₂ := p₂) hg t t.2 htQ
        (hlt₁ t t.2) y).symm).trans ?_
    exact (qVal_map_kernel hflow₂ hK₂ ha₂ p₂ (t₀ := t₀) ⟨s, hsQ⟩ ⟨t, htQ⟩ hst _).symm
  · intro r
    have hrQ := hτ' r r.2
    have hrT : (r : ℝ) ≤ T := le_of_lt r.2.2
    apply (qVal_measurableEmbedding hflow₂ hK₂ ha₂ p₂ (t₀ := t₀) ⟨r, hrQ⟩).map_injective
    refine (Measure.map_map (qVal_measurableEmbedding hflow₂ hK₂ ha₂ p₂ ⟨r, hrQ⟩).measurable
      (sliceIso hg r r.2 hrQ (hlt₁ r r.2)).continuous.measurable).trans ?_
    refine (congrArg (fun f => Measure.map f _)
      (funext (qVal_sliceIso hg r r.2 hrQ (hlt₁ r r.2)))).trans ?_
    refine (pVal_map_probability hflow₁ hK₁ ha₁ p₁ T x ⟨r, r.2⟩).trans ?_
    refine (hk r T r.2.1.1 hrT hT.le _).trans ?_
    have h0 : ((T : ℝ) - t₀) / ((1 : ℝ≥0) : ℝ) ^ 2 = 0 := by rw [hone, hT, sub_self]
    rw [h0, hx]
    exact (qVal_map_probability hflow₂ hK₂ ha₂ p₂ (t₀ := t₀) ⟨r, hrQ⟩).symm

end RowSlabShift

namespace CentredPastRows

variable {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4)}
  {y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ} {w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞}
  {T₀ : ℕ → ℝ} {L : ℕ → ℝ≥0∞}
  {z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
    (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
    (y i 0) (y i 1) (w i) (T₀ i) (L i)}
  {p : ∀ i, (X i).data.M} {B : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {δ D : ℕ → ℝ}
  (h : CentredPastRows A X e y w T₀ L z p B δ D)

variable [NeZero (Module.finrank ℝ E)]

theorem limitRow_shiftStart_eq (Y : ℝ) (hent : h.PoleEntropy Y) (i : ℕ) :
    (h.limitRow Y hent i).shiftStart = -(1 / 2 + (δ i)⁻¹) := by
  change splittingStart 0 ((z i).time + 1 / 2 - splittingStart (z i).time (δ i) 1)⁻¹ 1 = _
  simp only [splittingStart, inv_inv, one_pow, mul_one]
  ring

theorem baseRow_shiftStart_eq (Y' : ℝ) (hent' : h.BaseEntropy Y') (i : ℕ) :
    (h.baseRow Y' hent' i).shiftStart = -(δ i)⁻¹ := by
  change splittingStart 0 (δ i) 1 = _
  simp only [splittingStart, one_pow, mul_one]
  ring

/-- On `[zᵢ - δᵢ⁻¹, zᵢ]` the two regular-slab kernels have the same conjugate kernel
measures: both agree with the supplied kernel at positive gap, and both are Dirac at equal
times. -/
theorem pole_base_conjugateKernelMeasure_eq (i : ℕ) {u v : ℝ}
    (hv : splittingStart (z i).time (δ i) 1 ≤ v) (hvu : v ≤ u) (hu : u ≤ (z i).time)
    (q : (X i).data.M) :
    conjugateKernelMeasure (X i).data.S.base.metric (h.poleSource i).kernel u q v =
      conjugateKernelMeasure (X i).data.S.base.metric (h.basePole i).kernel u q v := by
  rcases eq_or_lt_of_le hvu with rfl | hlt
  · exact (conjugateKernelMeasure_self _ _ _ _).trans (conjugateKernelMeasure_self _ _ _ _).symm
  · have hT₁ : (z i).time + 1 / 2 ≤ (X i).time := by linarith [h.time i]
    have hT₂ : (z i).time ≤ (X i).time := by linarith [h.time i]
    refine conjugateKernelMeasure_eq_of_kernel_row_eq _ fun y' => ?_
    exact ((X i).atRegularPole_kernel_eq _ _ (h.start_lt i) (h.slab i) (h.kernelStart i) hT₁ hv
      hlt (by linarith) q y').trans
      ((X i).atRegularPole_kernel_eq _ _ (h.base_lt i) (h.base_slab i) (h.kernelStart i) hT₂ hv
        hlt hu q y').symm

/-- The shifted forward and base rows have the same conjugate kernel measures at corresponding
times `t ↦ t + 1/2`, for forward times in `[shiftStart, -1/2]`. -/
theorem shift_conjugateKernelMeasure_eq (Y : ℝ) (hent : h.PoleEntropy Y) (Y' : ℝ)
    (hent' : h.BaseEntropy Y') (i : ℕ) {u v u' v' : ℝ}
    (hv : (h.limitRow Y hent i).shiftStart ≤ v) (hvu : v ≤ u) (hu : u ≤ -1 / 2)
    (hu' : u' = u + 1 / 2) (hv' : v' = v + 1 / 2) (q : (X i).data.M) :
    conjugateKernelMeasure (h.limitRow Y hent i).shiftMetric (h.limitRow Y hent i).shiftKernel
        u q v =
      conjugateKernelMeasure (h.baseRow Y' hent' i).shiftMetric
        (h.baseRow Y' hent' i).shiftKernel u' q v' := by
  subst hu' hv'
  have hc : ∀ a b : ℝ, (1 : ℝ) * (a + b - a) = b := fun a b => by ring
  have h1 := conjugateKernelMeasure_rescaled (X i).data.S.base.metric (h.poleSource i).kernel
    one_pos ((z i).time + 1 / 2) ((z i).time + 1 / 2 + u) ((z i).time + 1 / 2 + v) q
  have h2 := conjugateKernelMeasure_rescaled (X i).data.S.base.metric (h.basePole i).kernel
    one_pos (z i).time ((z i).time + (u + 1 / 2)) ((z i).time + (v + 1 / 2)) q
  simp only [hc] at h1 h2
  refine (h1.trans ?_).trans h2.symm
  have hs := h.limitRow_shiftStart_eq Y hent i
  rw [show (z i).time + (u + 1 / 2) = (z i).time + 1 / 2 + u by ring,
    show (z i).time + (v + 1 / 2) = (z i).time + 1 / 2 + v by ring]
  refine h.pole_base_conjugateKernelMeasure_eq i ?_ (by linarith) (by linarith) q
  simp only [splittingStart, one_pow, mul_one]
  linarith

/-- The shifted forward metric at `t` is the shifted base metric at `t + 1/2`. -/
theorem shiftMetric_eq (Y : ℝ) (hent : h.PoleEntropy Y) (Y' : ℝ) (hent' : h.BaseEntropy Y')
    (i : ℕ) (t : ℝ) :
    (h.limitRow Y hent i).shiftMetric t =
      (h.baseRow Y' hent' i).shiftMetric ((t - -1 / 2) / ((1 : ℝ≥0) : ℝ) ^ 2) := by
  change rescaledMetricFamily (X i).data.S.base.metric 1 one_pos ((z i).time + 1 / 2) t =
    rescaledMetricFamily (X i).data.S.base.metric 1 one_pos (z i).time _
  unfold rescaledMetricFamily
  rw [preTime_one_half, div_one, div_one, add_assoc, add_comm (1 / 2 : ℝ) t]

end CentredPastRows

/-- **`CentredBaseRowSlabIdentificationStatement`** (Bamler III lines 7123–7125): the forward
slab pair re-pointed at `(pᵢ, zᵢ)` is isometric, at every one of its times, to the base slab
pair on `[zᵢ - δᵢ⁻¹, zᵢ)` shifted by `-1/2`, preserving kernels and distinguished
probabilities. -/
theorem centredBaseRowSlabIdentification : CentredBaseRowSlabIdentificationStatement.{u} E := by
  intro _ _ A X e y w T₀ L z p B δ D h Y hent Y' hent' i x hxt hxp
  have ha : (h.limitRow Y hent i).shiftStart = (h.baseRow Y' hent' i).shiftStart + -1 / 2 := by
    rw [h.limitRow_shiftStart_eq, h.baseRow_shiftStart_eq]
    ring
  exact RowSlabShift.isAEIsometricOn_repointed_shift (M := (X i).data.M) (t₀ := -1 / 2)
    (h.limitRow Y hent i).shift_isRicciFlowOn (h.limitRow Y hent i).shift_isEvolvingHeatKernelOn
    (h.baseRow Y' hent' i).shift_isRicciFlowOn (h.baseRow Y' hent' i).shift_isEvolvingHeatKernelOn
    (h.limitRow Y hent i).isGreatest_slab (h.baseRow Y' hent' i).isGreatest_slab _ (p i)
    (by norm_num) ha (h.shiftMetric_eq Y hent Y' hent' i)
    (fun s t hs hst ht q => h.shift_conjugateKernelMeasure_eq Y hent Y' hent' i hs hst ht
      (preTime_one_half t) (preTime_one_half s) q)
    x.time x.point hxt hxp

end RicciFlow.Bamler.Structure
