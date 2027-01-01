/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitRowLimitRowAdapter
import RicciFlow.Bamler.Structure.ConeLimitEngineChildren
import RicciFlow.Bamler.Structure.ConeLimitRowSliceDiagonalCharts
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitSubseq

/-! # The `𝔽`-limit of split static rows as a limit-row slab limit

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Subsection `subsec_setup_limit`.
For split static rows with pole time `0`, the kernel-slab family `rowSlabFamily` and the
limit-row family `limitRowFamily` of `SplitStaticRows.limitRow` are heterogeneously equal,
so the `𝔽`-limit data transport:

* `SplitStaticRows.rowSlabCorrespondenceToLimitRow`: a correspondence of the kernel-slab
  family as a correspondence of the limit-row family, heterogeneously equal to it;
* `SplitStaticRows.limitRow_tolerance_tendsto`: the limit-row tolerances tend to `0`;
* `SplitStaticRows.isLimitRowSlabLimit`: an `𝔽`-limit of the kernel-slab pairs is a limit-row
  slab limit (`IsLimitRowSlabLimit`) along the transported correspondence, and
  `SplitStaticRows.exists_isLimitRowSlabLimit` from `KernelSlabPairLimit`;
* `SplitStaticRows.rowPointsConvergeWithin_iff_limitRow`: row points converge within the
  kernel-slab correspondence iff they converge within the transported one
  (`LimitRowPointsConvergeWithin`).

All comparisons are proved by congruences over free variables.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
universe u v uE

namespace Bamler.MetricFlow.Correspondence

variable {I₁ I₂ : Option ℕ → Set ℝ} {P₁ : ∀ o, MetricFlowPair.{u} (I₁ o)}
  {P₂ : ∀ o, MetricFlowPair.{u} (I₂ o)} {A : Set ℝ}

/-- A correspondence of a family of pairs, as a correspondence of a heterogeneously equal
family. -/
def transportPairs (hI : I₁ = I₂) (hP : HEq P₁ P₂)
    (C : Correspondence.{u, v} (fun o => (P₁ o).flow) A) :
    Correspondence.{u, v} (fun o => (P₂ o).flow) A :=
  cast (by subst hI; obtain rfl := eq_of_heq hP; rfl) C

theorem transportPairs_heq (hI : I₁ = I₂) (hP : HEq P₁ P₂)
    (C : Correspondence.{u, v} (fun o => (P₁ o).flow) A) : HEq (C.transportPairs hI hP) C :=
  cast_heq _ _

theorem completeSpace_iff_of_heq {C₁ : Correspondence.{u, v} (fun o => (P₁ o).flow) A}
    {C₂ : Correspondence.{u, v} (fun o => (P₂ o).flow) A} (hI : I₁ = I₂) (hP : HEq P₁ P₂)
    (hC : HEq C₁ C₂) :
    (∀ t, CompleteSpace (C₁.Space t)) ↔ ∀ t, CompleteSpace (C₂.Space t) := by
  subst hI
  obtain rfl := eq_of_heq hP
  obtain rfl := eq_of_heq hC
  rfl

theorem separableSpace_iff_of_heq {C₁ : Correspondence.{u, v} (fun o => (P₁ o).flow) A}
    {C₂ : Correspondence.{u, v} (fun o => (P₂ o).flow) A} (hI : I₁ = I₂) (hP : HEq P₁ P₂)
    (hC : HEq C₁ C₂) :
    (∀ t, TopologicalSpace.SeparableSpace (C₁.Space t)) ↔
      ∀ t, TopologicalSpace.SeparableSpace (C₂.Space t) := by
  subst hI
  obtain rfl := eq_of_heq hP
  obtain rfl := eq_of_heq hC
  rfl

end Bamler.MetricFlow.Correspondence

namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Congruences over free variables -/

/-- Varying families of heterogeneously equal pairs have equal time domains. -/
theorem varyingFamily_times_eq {I₁ I₂ : ℕ → Set ℝ} {L : Set ℝ} (hI : I₁ = I₂) :
    (fun o : Option ℕ => o.elim L I₁) = fun o => o.elim L I₂ := by
  subst hI
  rfl

/-- Varying families of heterogeneously equal pairs are heterogeneously equal. -/
theorem varyingFamily_heq {I₁ I₂ : ℕ → Set ℝ} {L : Set ℝ} {P₁ : ∀ n, MetricFlowPair.{u} (I₁ n)}
    {P₂ : ∀ n, MetricFlowPair.{u} (I₂ n)} (Q : MetricFlowPair.{u} L) (hI : I₁ = I₂)
    (hP : HEq P₁ P₂) : HEq (varyingFamily P₁ Q) (varyingFamily P₂ Q) := by
  subst hI
  obtain rfl := eq_of_heq hP
  rfl

/-- Point convergence of row points along `κ` within heterogeneously equal correspondences of
heterogeneously equal varying families, with heterogeneously equal point conditions. -/
theorem varyingFamily_points_iff_of_heq {I₁ I₂ : ℕ → Set ℝ}
    {P₁ : ∀ n, MetricFlowPair.{u} (I₁ n)} {P₂ : ∀ n, MetricFlowPair.{u} (I₂ n)}
    {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C₁ : MetricFlow.Correspondence.{u, v} (fun o => (varyingFamily P₁ R o).flow) (Iic 0)}
    {C₂ : MetricFlow.Correspondence.{u, v} (fun o => (varyingFamily P₂ R o).flow) (Iic 0)}
    (κ : ℕ → ℕ) (p : R.flow.SpaceTime) (Φ₁ : ∀ n, (P₁ (κ n)).flow.SpaceTime → Prop)
    (Φ₂ : ∀ n, (P₂ (κ n)).flow.SpaceTime → Prop) (hI : I₁ = I₂) (hP : HEq P₁ P₂)
    (hC : HEq C₁ C₂) (hΦ : HEq Φ₁ Φ₂) :
    (∃ xs : ∀ n, (P₁ (κ n)).flow.SpaceTime, (∀ n, Φ₁ n (xs n)) ∧
      (C₁.reindex (Option.map κ)).PointConvergesWithin
        (fun o => (MetricFlow.SmoothConvergence.extend
          (P := fun o => varyingFamily P₁ R (o.map κ)) p xs o).time)
        (fun o => (MetricFlow.SmoothConvergence.extend
          (P := fun o => varyingFamily P₁ R (o.map κ)) p xs o).point) ∅) ↔
    (∃ xs : ∀ n, (P₂ (κ n)).flow.SpaceTime, (∀ n, Φ₂ n (xs n)) ∧
      (C₂.reindex (Option.map κ)).PointConvergesWithin
        (fun o => (MetricFlow.SmoothConvergence.extend
          (P := fun o => varyingFamily P₂ R (o.map κ)) p xs o).time)
        (fun o => (MetricFlow.SmoothConvergence.extend
          (P := fun o => varyingFamily P₂ R (o.map κ)) p xs o).point) ∅) := by
  subst hI
  obtain rfl := eq_of_heq hP
  obtain rfl := eq_of_heq hC
  obtain rfl := eq_of_heq hΦ
  rfl

/-- The point condition of row points on slab pairs, over free variables. -/
theorem slabPoint_pred_heq_of_eq [NeZero (Module.finrank ℝ E)] {M : Type u}
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M]
    {a b a' b' : ℝ} {g g' : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {K K' : KernelFunction M}
    (hf : RicciFlow.Geometry.Flow.IsRicciFlowOn g (Icc a b))
    (hk : IsEvolvingHeatKernelOn g (Icc a b) K) (hT : IsGreatest (Icc a b) b)
    (hf' : RicciFlow.Geometry.Flow.IsRicciFlowOn g' (Icc a' b'))
    (hk' : IsEvolvingHeatKernelOn g' (Icc a' b') K') (hT' : IsGreatest (Icc a' b') b')
    (p : M) (ha : a = a') (hb : b = b') (hg : g = g') (hK : K = K') (s : ℝ) (x : M) :
    HEq (fun z : (MetricFlowPair.ofConjugateHeatFlowSupport
        ((metricFlowOfRicciFlowOn ordConnected_Icc hf hk).conjugateHeatKernelOfGreatest hT
          (show M from p))).flow.SpaceTime =>
          (z.time : ℝ) = s ∧ (Subtype.val z.point : M) = x)
      (fun z : (MetricFlowPair.ofConjugateHeatFlowSupport
        ((metricFlowOfRicciFlowOn ordConnected_Icc hf' hk').conjugateHeatKernelOfGreatest hT'
          (show M from p))).flow.SpaceTime =>
          (z.time : ℝ) = s ∧ (Subtype.val z.point : M) = x) := by
  subst ha hb hg hK
  rfl

/-! ## Row points within a limit-row correspondence -/

/-- **Row points converge within a limit-row correspondence**: the analogue of
`RowPointsConvergeWithin` for the family `limitRowFamily Z φ R`. The points `x n` of the rows
`φ (κ n)`, at the times `s n`, read as space-time points of the slab pairs, converge within
`C` (reindexed along `κ`) to the point `p` of the limit pair. -/
def LimitRowPointsConvergeWithin [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ)))
    (κ : ℕ → ℕ) (s : ℕ → ℝ) (x : ∀ n, (Z (φ (κ n))).M) (p : R.flow.SpaceTime) : Prop :=
  ∃ xs : ∀ n, (Z (φ (κ n))).slabPair.flow.SpaceTime,
    (∀ n, ((xs n).time : ℝ) = s n ∧ Subtype.val (xs n).point = x n) ∧
    (C.reindex (Option.map κ)).PointConvergesWithin
      (fun o => (MetricFlow.SmoothConvergence.extend
        (P := fun o => limitRowFamily Z φ R (o.map κ)) p xs o).time)
      (fun o => (MetricFlow.SmoothConvergence.extend
        (P := fun o => limitRowFamily Z φ R (o.map κ)) p xs o).point) ∅

namespace SplitStaticRows

variable {k : ℕ} {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ}

/-- The limit-row tolerances of split static rows with pole time `0` tend to `0`. -/
theorem limitRow_tolerance_tendsto (hrows : SplitStaticRows k A X δ y)
    (htime : ∀ i, (X i).time = 0) :
    Tendsto (fun i => (hrows.limitRow i).tolerance) atTop (𝓝 0) := by
  have h := tendsto_neg_atBot_atTop.comp (hrows.kernelStart_tendsto_atBot htime)
  refine (tendsto_inv_atTop_zero.comp h).congr fun i => ?_
  change (-(X i).kernelStart)⁻¹ = ((X i).time - (X i).kernelStart)⁻¹
  rw [htime i, zero_sub]

variable [NeZero (Module.finrank ℝ E)]

omit [NeZero (Module.finrank ℝ E)] in
/-- The time domains of the kernel-slab family and of the limit-row family agree. -/
theorem rowSlabFamily_times_eq (hrows : SplitStaticRows k A X δ y)
    (htime : ∀ i, (X i).time = 0) (φ : ℕ → ℕ) :
    (fun o : Option ℕ => o.elim (Iic (0 : ℝ))
      (fun n => Icc (X (φ n)).kernelStart (X (φ n)).time)) =
    fun o => o.elim (Iic (0 : ℝ)) (fun n => Icc (hrows.limitRow (φ n)).shiftStart 0) :=
  varyingFamily_times_eq (funext fun n => (hrows.limitRow_slab_eq (htime (φ n))).symm)

/-- The kernel-slab pairs and the limit-row slab pairs, along `φ`. -/
theorem kernelSlabPairs_heq (hrows : SplitStaticRows k A X δ y)
    (htime : ∀ i, (X i).time = 0) (φ : ℕ → ℕ) :
    HEq (fun n => (X (φ n)).kernelSlabPair (hrows.hasRegularKernelSlab (φ n)))
      (fun n => (hrows.limitRow (φ n)).slabPair) := by
  refine Function.hfunext rfl fun n n' h => ?_
  obtain rfl := eq_of_heq h
  exact (hrows.limitRow_slabPair_heq (htime (φ n))).symm

/-- The kernel-slab family and the limit-row family are heterogeneously equal. -/
theorem rowSlabFamily_heq (hrows : SplitStaticRows k A X δ y)
    (htime : ∀ i, (X i).time = 0) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ))) :
    HEq (rowSlabFamily X hrows.hasRegularKernelSlab φ R)
      (limitRowFamily hrows.limitRow φ R) :=
  varyingFamily_heq R (funext fun n => (hrows.limitRow_slab_eq (htime (φ n))).symm)
    (hrows.kernelSlabPairs_heq htime φ)

/-- **G3. The kernel-slab correspondence as a limit-row correspondence.** -/
def rowSlabCorrespondenceToLimitRow (hrows : SplitStaticRows k A X δ y)
    (htime : ∀ i, (X i).time = 0) {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (rowSlabFamily X hrows.hasRegularKernelSlab φ R o).flow) (Iic (0 : ℝ))) :
    MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily hrows.limitRow φ R o).flow)
      (Iic (0 : ℝ)) :=
  C.transportPairs (hrows.rowSlabFamily_times_eq htime φ) (hrows.rowSlabFamily_heq htime φ R)

theorem rowSlabCorrespondenceToLimitRow_heq (hrows : SplitStaticRows k A X δ y)
    (htime : ∀ i, (X i).time = 0) {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (rowSlabFamily X hrows.hasRegularKernelSlab φ R o).flow) (Iic (0 : ℝ))) :
    HEq (hrows.rowSlabCorrespondenceToLimitRow htime C) C :=
  MetricFlow.Correspondence.transportPairs_heq _ _ C

/-- **G4. An `𝔽`-limit of the kernel-slab pairs is a limit-row slab limit** of the limit rows,
along the transported correspondence. -/
theorem isLimitRowSlabLimit (hrows : SplitStaticRows k A X δ y)
    (htime : ∀ i, (X i).time = 0) {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u}
      (fun o => (rowSlabFamily X hrows.hasRegularKernelSlab φ R o).flow) (Iic (0 : ℝ))}
    (hφ : StrictMono φ) (hR : R.times = Iic 0) (hfut : R.flow.IsFutureContinuous)
    (hbounds : ∀ J ⊆ Iic (0 : ℝ),
      R.CompactnessBounds J (bamlerHn (Module.finrank ℝ E)) 0 (fun _ => 1) 1)
    (hsing : R.HasSingletonSlice 0) (hcomplete : ∀ t, CompleteSpace (C.Space t))
    (hsep : ∀ t, TopologicalSpace.SeparableSpace (C.Space t))
    (hconv : ConvergesWithinOnCompacts (rowSlabFamily X hrows.hasRegularKernelSlab φ R) C ∅) :
    IsLimitRowSlabLimit hrows.limitRow φ R (hrows.rowSlabCorrespondenceToLimitRow htime C) := by
  unfold IsLimitRowSlabLimit
  have hI := hrows.rowSlabFamily_times_eq htime φ
  have hP := hrows.rowSlabFamily_heq htime φ R
  have hC := hrows.rowSlabCorrespondenceToLimitRow_heq htime C
  refine ⟨hφ, hR, hfut, hbounds, hsing, ?_, ?_, ?_⟩
  · exact (MetricFlow.Correspondence.completeSpace_iff_of_heq hI hP hC.symm).1 hcomplete
  · exact (MetricFlow.Correspondence.separableSpace_iff_of_heq hI hP hC.symm).1 hsep
  · exact ConvergesWithinOnCompacts.of_heq hI.symm hP.symm hC hconv

/-- The `𝔽`-limit of the kernel-slab pairs gives a limit-row slab limit of the limit rows. -/
theorem exists_isLimitRowSlabLimit (hrows : SplitStaticRows k A X δ y)
    (htime : ∀ i, (X i).time = 0) (h : KernelSlabPairLimit X hrows.hasRegularKernelSlab) :
    ∃ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (rowSlabFamily X hrows.hasRegularKernelSlab φ R o).flow) (Iic (0 : ℝ))),
      IsLimitRowSlabLimit hrows.limitRow φ R (hrows.rowSlabCorrespondenceToLimitRow htime C) := by
  obtain ⟨φ, hφ, R, hR, hfut, hbounds, hsing, C, hcomplete, hsep, hconv⟩ := h
  exact ⟨φ, R, C, hrows.isLimitRowSlabLimit htime hφ hR hfut hbounds hsing hcomplete hsep
    hconv⟩

/-- **G5. Row points converge within the kernel-slab correspondence iff they converge within
the transported limit-row correspondence.** -/
theorem rowPointsConvergeWithin_iff_limitRow (hrows : SplitStaticRows k A X δ y)
    (htime : ∀ i, (X i).time = 0) {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (rowSlabFamily X hrows.hasRegularKernelSlab φ R o).flow) (Iic (0 : ℝ)))
    (κ : ℕ → ℕ) (s : ℕ → ℝ) (x : ∀ n, (X (φ (κ n))).data.M) (p : R.flow.SpaceTime) :
    RowPointsConvergeWithin C κ s x p ↔
      LimitRowPointsConvergeWithin (hrows.rowSlabCorrespondenceToLimitRow htime C) κ s x p := by
  refine varyingFamily_points_iff_of_heq
    (P₁ := fun n => (X (φ n)).kernelSlabPair (hrows.hasRegularKernelSlab (φ n)))
    (P₂ := fun n => (hrows.limitRow (φ n)).slabPair) κ p
    (fun n z => (z.time : ℝ) = s n ∧ Subtype.val z.point = x n)
    (fun n z => (z.time : ℝ) = s n ∧ Subtype.val z.point = x n)
    (funext fun n => (hrows.limitRow_slab_eq (htime (φ n))).symm)
    (hrows.kernelSlabPairs_heq htime φ) (hrows.rowSlabCorrespondenceToLimitRow_heq htime C).symm
    ?_
  refine Function.hfunext rfl fun n n' h => ?_
  obtain rfl := eq_of_heq h
  have ht := htime (φ (κ n))
  have hreg := hrows.hasRegularKernelSlab (φ (κ n))
  exact (slabPoint_pred_heq_of_eq (M := (X (φ (κ n))).data.M)
    (hrows.limitRow (φ (κ n))).shift_isRicciFlowOn
    (hrows.limitRow (φ (κ n))).shift_isEvolvingHeatKernelOn
    (hrows.limitRow (φ (κ n))).isGreatest_slab
    ((X (φ (κ n))).isRicciFlowOn_kernelSlab hreg)
    ((X (φ (κ n))).isEvolvingHeatKernelOn_kernelSlab hreg)
    ((X (φ (κ n))).isGreatest_kernelSlab hreg) (X (φ (κ n))).data.basepoint
    (hrows.limitRow_shiftStart ht) ht.symm (hrows.limitRow_shiftMetric ht)
    (hrows.limitRow_shiftKernel ht) (s n) (x n)).symm

end SplitStaticRows

end RicciFlow.Bamler.Structure
