/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowRegularScaleStatements
import RicciFlow.Bamler.Structure.LimitRowRegularScaleSliceVarying
import RicciFlow.Bamler.Structure.ConeLimitRowLimitRowAdapter
import RicciFlow.Bamler.Structure.ConeLimitEngineChildren
import RicciFlow.Bamler.Structure.RowSlicePointKernelConvergenceProof

/-! # Child (a) of `RowSlicePointKernelLimitStatementGen'` from Lane C's regular-scale statements

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_limit_from_almost_cone`
(l.5742–5856); Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, Theorem 6.20, Definition 9.30,
`Thm_smooth_convergence` (Theorem 9.31) and `Thm_conv_parab_nbhd`.

`limitPointRegularGen'_of_subconverge_slice` proves the frozen child `LimitPointRegularGen'`
(`RowSlicePointKernelChildren.lean`) from Lane C's frozen
`LimitRowRegularScaleSubconvergeStatement'` and `LimitRowRegularScaleLimitSliceStatement'`
(`LimitRowRegularScaleStatements.lean`). The latter is proved
(`limitRowRegularScaleLimitSlice'`); it also follows from
`LimitRowRegularScaleLimitCompactStatement'` (`pkb_limitSlice_of_limitCompact`). The bridges:

* the rows: `SplitStaticRows.limitRow` (`ConeLimitRowLimitRowAdapter.lean`), whose slab pairs
  are heterogeneously equal to the kernel-slab pairs for pole time `0`; the correspondence is
  transported by a cast (`SplitStaticRows.pkbCorrespondence`), and the `𝔽`-limit data and row
  point convergence transport with it. These are import-clean copies of the transport lemmas of
  `ConeLimitRowLimitRowAdapterLimit.lean`, retargeted to `LimitRowAlongPointsConverge`;
* the floors: `limitPointRegularFloor_of_le`, with the curvature radius on the kernel slab at
  least the radius on the full source domain (`pkb_curvatureRadius_le`);
* the times: the ages `s m = time - t (φ (σ m)) → a`, with relative times `-s m = t (φ (σ m))`.

`rowSlicePointKernelLimitGen'_of_subconverge` then closes `RowSlicePointKernelLimitStatementGen'`
over the single open statement `LimitRowRegularScaleSubconvergeStatement'`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Bamler.Entropy DifferentialGeometry.Analysis.Parabolic
open scoped Manifold ContDiff Topology ENNReal
universe u v uE

namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Transport along heterogeneously equal families -/

section Transport

variable {I₁ I₂ : Option ℕ → Set ℝ} {P₁ : ∀ o, MetricFlowPair.{u} (I₁ o)}
  {P₂ : ∀ o, MetricFlowPair.{u} (I₂ o)} {A : Set ℝ}

/-- A correspondence of a family of pairs, as a correspondence of a heterogeneously equal
family (a copy of `Correspondence.transportPairs`). -/
def pkbTransportPairs (hI : I₁ = I₂) (hP : HEq P₁ P₂)
    (C : MetricFlow.Correspondence.{u, v} (fun o => (P₁ o).flow) A) :
    MetricFlow.Correspondence.{u, v} (fun o => (P₂ o).flow) A :=
  cast (by subst hI; obtain rfl := eq_of_heq hP; rfl) C

theorem pkbTransportPairs_heq (hI : I₁ = I₂) (hP : HEq P₁ P₂)
    (C : MetricFlow.Correspondence.{u, v} (fun o => (P₁ o).flow) A) :
    HEq (pkbTransportPairs hI hP C) C :=
  cast_heq _ _

theorem pkb_completeSpace_iff_of_heq
    {C₁ : MetricFlow.Correspondence.{u, v} (fun o => (P₁ o).flow) A}
    {C₂ : MetricFlow.Correspondence.{u, v} (fun o => (P₂ o).flow) A} (hI : I₁ = I₂)
    (hP : HEq P₁ P₂) (hC : HEq C₁ C₂) :
    (∀ t, CompleteSpace (C₁.Space t)) ↔ ∀ t, CompleteSpace (C₂.Space t) := by
  subst hI
  obtain rfl := eq_of_heq hP
  obtain rfl := eq_of_heq hC
  rfl

theorem pkb_separableSpace_iff_of_heq
    {C₁ : MetricFlow.Correspondence.{u, v} (fun o => (P₁ o).flow) A}
    {C₂ : MetricFlow.Correspondence.{u, v} (fun o => (P₂ o).flow) A} (hI : I₁ = I₂)
    (hP : HEq P₁ P₂) (hC : HEq C₁ C₂) :
    (∀ t, TopologicalSpace.SeparableSpace (C₁.Space t)) ↔
      ∀ t, TopologicalSpace.SeparableSpace (C₂.Space t) := by
  subst hI
  obtain rfl := eq_of_heq hP
  obtain rfl := eq_of_heq hC
  rfl

theorem pkb_convergesWithinOnCompacts_of_heq
    {C₁ : MetricFlow.Correspondence.{u, v} (fun o => (P₁ o).flow) A}
    {C₂ : MetricFlow.Correspondence.{u, v} (fun o => (P₂ o).flow) A} (hI : I₁ = I₂)
    (hP : HEq P₁ P₂) (hC : HEq C₁ C₂) {J : Set ℝ} (h : ConvergesWithinOnCompacts P₂ C₂ J) :
    ConvergesWithinOnCompacts P₁ C₁ J := by
  subst hI
  obtain rfl := eq_of_heq hP
  obtain rfl := eq_of_heq hC
  exact h

end Transport

/-- Varying families with equal time domains of the rows have equal time domains. -/
theorem pkb_varyingFamily_times_eq {I₁ I₂ : ℕ → Set ℝ} {L : Set ℝ} (hI : I₁ = I₂) :
    (fun o : Option ℕ => o.elim L I₁) = fun o => o.elim L I₂ := by
  subst hI
  rfl

/-- Varying families of heterogeneously equal pairs are heterogeneously equal. -/
theorem pkb_varyingFamily_heq {I₁ I₂ : ℕ → Set ℝ} {L : Set ℝ}
    {P₁ : ∀ n, MetricFlowPair.{u} (I₁ n)} {P₂ : ∀ n, MetricFlowPair.{u} (I₂ n)}
    (Q : MetricFlowPair.{u} L) (hI : I₁ = I₂) (hP : HEq P₁ P₂) :
    HEq (varyingFamily P₁ Q) (varyingFamily P₂ Q) := by
  subst hI
  obtain rfl := eq_of_heq hP
  rfl

/-- Point convergence of row points along `κ` within heterogeneously equal correspondences of
heterogeneously equal varying families, with heterogeneously equal point conditions. -/
theorem pkb_varyingFamily_points_iff_of_heq {I₁ I₂ : ℕ → Set ℝ}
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
theorem pkb_slabPoint_pred_heq_of_eq [NeZero (Module.finrank ℝ E)] {M : Type u}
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

/-! ## Split static rows as limit rows: the `𝔽`-limit data -/

namespace SplitStaticRows

variable {k : ℕ} {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ}

/-- The limit-row tolerances of split static rows with pole time `0` tend to `0`. -/
theorem pkb_limitRow_tolerance_tendsto (hrows : SplitStaticRows k A X δ y)
    (htime : ∀ i, (X i).time = 0) :
    Tendsto (fun i => (hrows.limitRow i).tolerance) atTop (𝓝 0) := by
  have h := tendsto_neg_atBot_atTop.comp (hrows.kernelStart_tendsto_atBot htime)
  refine (tendsto_inv_atTop_zero.comp h).congr fun i => ?_
  change (-(X i).kernelStart)⁻¹ = ((X i).time - (X i).kernelStart)⁻¹
  rw [htime i, zero_sub]

/-- **The radius floor passes to the limit row.** The curvature radius of the source on its
full domain is at most that of the limit row, which is the same flow on the kernel slab. -/
theorem pkb_curvatureRadius_le (hrows : SplitStaticRows k A X δ y) (i : ℕ)
    (x : (X i).data.M) (t : ℝ) :
    curvatureRadius (X i).data.S x t ≤ curvatureRadius (hrows.limitRow i).S x t := by
  unfold curvatureRadius parabolicBoundRadius
  refine iSup₂_le fun r hr => le_iSup₂_of_le
    (f := fun r (_ : IsParabolicBoundRadius _ _ (hrows.limitRow i).D.carrier x t r) =>
      ENNReal.ofReal r) r ⟨hr.1, fun s hs => hr.2 s ?_⟩ le_rfl
  exact (X i).domain.regular_subset ((hrows.hasRegularKernelSlab i).2 hs)

variable [NeZero (Module.finrank ℝ E)]

omit [NeZero (Module.finrank ℝ E)] in
/-- The time domains of the kernel-slab family and of the limit-row family agree. -/
theorem pkb_rowSlabFamily_times_eq (hrows : SplitStaticRows k A X δ y)
    (htime : ∀ i, (X i).time = 0) (φ : ℕ → ℕ) :
    (fun o : Option ℕ => o.elim (Iic (0 : ℝ))
      (fun n => Icc (X (φ n)).kernelStart (X (φ n)).time)) =
    fun o => o.elim (Iic (0 : ℝ)) (fun n => Icc (hrows.limitRow (φ n)).shiftStart 0) :=
  pkb_varyingFamily_times_eq (funext fun n => (hrows.limitRow_slab_eq (htime (φ n))).symm)

/-- The kernel-slab pairs and the limit-row slab pairs, along `φ`. -/
theorem pkb_kernelSlabPairs_heq (hrows : SplitStaticRows k A X δ y)
    (htime : ∀ i, (X i).time = 0) (φ : ℕ → ℕ) :
    HEq (fun n => (X (φ n)).kernelSlabPair (hrows.hasRegularKernelSlab (φ n)))
      (fun n => (hrows.limitRow (φ n)).slabPair) := by
  refine Function.hfunext rfl fun n n' h => ?_
  obtain rfl := eq_of_heq h
  exact (hrows.limitRow_slabPair_heq (htime (φ n))).symm

/-- The kernel-slab family and the limit-row family are heterogeneously equal. -/
theorem pkb_rowSlabFamily_heq (hrows : SplitStaticRows k A X δ y)
    (htime : ∀ i, (X i).time = 0) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ))) :
    HEq (rowSlabFamily X hrows.hasRegularKernelSlab φ R)
      (limitRowFamily hrows.limitRow φ R) :=
  pkb_varyingFamily_heq R (funext fun n => (hrows.limitRow_slab_eq (htime (φ n))).symm)
    (hrows.pkb_kernelSlabPairs_heq htime φ)

/-- The kernel-slab correspondence as a limit-row correspondence. -/
def pkbCorrespondence (hrows : SplitStaticRows k A X δ y)
    (htime : ∀ i, (X i).time = 0) {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (rowSlabFamily X hrows.hasRegularKernelSlab φ R o).flow) (Iic (0 : ℝ))) :
    MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily hrows.limitRow φ R o).flow)
      (Iic (0 : ℝ)) :=
  pkbTransportPairs (hrows.pkb_rowSlabFamily_times_eq htime φ)
    (hrows.pkb_rowSlabFamily_heq htime φ R) C

theorem pkbCorrespondence_heq (hrows : SplitStaticRows k A X δ y)
    (htime : ∀ i, (X i).time = 0) {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (rowSlabFamily X hrows.hasRegularKernelSlab φ R o).flow) (Iic (0 : ℝ))) :
    HEq (hrows.pkbCorrespondence htime C) C :=
  pkbTransportPairs_heq _ _ C

/-- An `𝔽`-limit of the kernel-slab pairs is a limit-row slab limit of the limit rows, along
the transported correspondence. -/
theorem pkb_isLimitRowSlabLimit (hrows : SplitStaticRows k A X δ y)
    (htime : ∀ i, (X i).time = 0) {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u}
      (fun o => (rowSlabFamily X hrows.hasRegularKernelSlab φ R o).flow) (Iic (0 : ℝ))}
    (hφ : StrictMono φ) (hR : R.times = Iic 0) (hfut : R.flow.IsFutureContinuous)
    (hbounds : ∀ J ⊆ Iic (0 : ℝ),
      R.CompactnessBounds J (bamlerHn (Module.finrank ℝ E)) 0 (fun _ => 1) 1)
    (hsing : R.HasSingletonSlice 0) (hcomplete : ∀ t, CompleteSpace (C.Space t))
    (hsep : ∀ t, TopologicalSpace.SeparableSpace (C.Space t))
    (hconv : ConvergesWithinOnCompacts (rowSlabFamily X hrows.hasRegularKernelSlab φ R) C ∅) :
    IsLimitRowSlabLimit hrows.limitRow φ R (hrows.pkbCorrespondence htime C) := by
  unfold IsLimitRowSlabLimit
  have hI := hrows.pkb_rowSlabFamily_times_eq htime φ
  have hP := hrows.pkb_rowSlabFamily_heq htime φ R
  have hC := hrows.pkbCorrespondence_heq htime C
  refine ⟨hφ, hR, hfut, hbounds, hsing, ?_, ?_, ?_⟩
  · exact (pkb_completeSpace_iff_of_heq hI hP hC.symm).1 hcomplete
  · exact (pkb_separableSpace_iff_of_heq hI hP hC.symm).1 hsep
  · exact pkb_convergesWithinOnCompacts_of_heq hI.symm hP.symm hC hconv

/-- **Row points converge within the kernel-slab correspondence iff they converge within the
transported limit-row correspondence** (`LimitRowAlongPointsConverge`). -/
theorem pkb_rowPointsConvergeWithin_iff (hrows : SplitStaticRows k A X δ y)
    (htime : ∀ i, (X i).time = 0) {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (rowSlabFamily X hrows.hasRegularKernelSlab φ R o).flow) (Iic (0 : ℝ)))
    (κ : ℕ → ℕ) (s : ℕ → ℝ) (x : ∀ n, (X (φ (κ n))).data.M) (p : R.flow.SpaceTime) :
    RowPointsConvergeWithin C κ s x p ↔
      LimitRowAlongPointsConverge (hrows.pkbCorrespondence htime C) κ s x p := by
  refine pkb_varyingFamily_points_iff_of_heq
    (P₁ := fun n => (X (φ n)).kernelSlabPair (hrows.hasRegularKernelSlab (φ n)))
    (P₂ := fun n => (hrows.limitRow (φ n)).slabPair) κ p
    (fun n z => (z.time : ℝ) = s n ∧ Subtype.val z.point = x n)
    (fun n z => (z.time : ℝ) = s n ∧ Subtype.val z.point = x n)
    (funext fun n => (hrows.limitRow_slab_eq (htime (φ n))).symm)
    (hrows.pkb_kernelSlabPairs_heq htime φ) (hrows.pkbCorrespondence_heq htime C).symm ?_
  refine Function.hfunext rfl fun n n' h => ?_
  obtain rfl := eq_of_heq h
  have ht := htime (φ (κ n))
  have hreg := hrows.hasRegularKernelSlab (φ (κ n))
  exact (pkb_slabPoint_pred_heq_of_eq (M := (X (φ (κ n))).data.M)
    (hrows.limitRow (φ (κ n))).shift_isRicciFlowOn
    (hrows.limitRow (φ (κ n))).shift_isEvolvingHeatKernelOn
    (hrows.limitRow (φ (κ n))).isGreatest_slab
    ((X (φ (κ n))).isRicciFlowOn_kernelSlab hreg)
    ((X (φ (κ n))).isEvolvingHeatKernelOn_kernelSlab hreg)
    ((X (φ (κ n))).isGreatest_kernelSlab hreg) (X (φ (κ n))).data.basepoint
    (hrows.limitRow_shiftStart ht) ht.symm (hrows.limitRow_shiftMetric ht)
    (hrows.limitRow_shiftKernel ht) (s n) (x n)).symm

end SplitStaticRows

/-! ## The bridge -/

/-- `LimitRowRegularScaleLimitCompactStatement'` implies `LimitRowRegularScaleLimitSliceStatement'`:
every limit lies in the compact set `K` of the slice manifold. -/
theorem pkb_limitSlice_of_limitCompact
    (hCpt : LimitRowRegularScaleLimitCompactStatement'.{u} E) :
    LimitRowRegularScaleLimitSliceStatement'.{u} E := by
  intro _ Y Z hlim φ R C hZ a ha ρ hρ κ hκ s hs x hx p hp
  obtain ⟨K, -, hK⟩ := hCpt Y Z hlim φ R C hZ a ha ρ hρ
  obtain ⟨z, -, hz⟩ := hK κ hκ s hs x hx p hp
  exact ⟨z, hz⟩

/-- **Child (a) from Lane C's subconvergence and slice statements.** Read the rows as limit
rows (`SplitStaticRows.limitRow`) and the correspondence as a limit-row correspondence; the
floors `r_Rm ≥ ρ`, `f ≤ G` give the single-scale floor `ρ' = min ρ (max G 1)⁻¹` at the ages
`s m = time - t (φ (σ m)) → a`. Subconvergence gives `σ'` and `p`, the slice statement puts
`p` in `ℛ_{-a}`, and the convergence transports back to the kernel-slab correspondence. -/
theorem limitPointRegularGen'_of_subconverge_slice {n k Δ : ℕ}
    (hSub : LimitRowRegularScaleSubconvergeStatement'.{u} E)
    (hSlice : LimitRowRegularScaleLimitSliceStatement'.{u} E) :
    LimitPointRegularGen'.{u} E n k Δ := by
  intro hdim hn _ A X δ y hrows htime _ φ hφ R hR hfc hRb hR0 C hCc hCs hconv t _ a ha hlim σ
    hσ ρ hρ G x hxρ hxG
  subst hdim
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hZ := hrows.pkb_isLimitRowSlabLimit htime hφ hR hfc hRb hR0 hCc hCs hconv
  have htol := hrows.pkb_limitRow_tolerance_tendsto htime
  have ha0 : 0 < a := by linarith [ha.1]
  obtain ⟨s, hs_def⟩ : ∃ s : ℕ → ℝ, s = fun m => (X (φ (σ m))).time - t (φ (σ m)) :=
    ⟨_, rfl⟩
  have hs : Tendsto s atTop (𝓝 a) := by
    rw [hs_def]
    exact hlim.comp (hφ.comp hσ).tendsto_atTop
  have hρ' : 0 < min ρ (max G 1)⁻¹ := (limitPointRegularFloor_of_le (r := ⊤) (f := G) hρ
    le_top le_rfl).1
  have hfloor : ∀ m, (hrows.limitRow (φ (σ m))).RegularScaleFloor' (s m)
      (min ρ (max G 1)⁻¹) (x m) := by
    intro m
    have e : (hrows.limitRow (φ (σ m))).T - s m = t (φ (σ m)) := by
      rw [hs_def]
      change (X (φ (σ m))).time - ((X (φ (σ m))).time - t (φ (σ m))) = t (φ (σ m))
      ring
    obtain ⟨-, h1, h2⟩ := limitPointRegularFloor_of_le hρ
      ((hxρ m).trans (hrows.pkb_curvatureRadius_le _ _ _)) (hxG m)
    refine ⟨?_, ?_⟩
    · rw [e]
      exact h1
    · rw [e]
      exact h2
  obtain ⟨κ', hκ', p, hp⟩ := hSub A hrows.limitRow htol φ R (hrows.pkbCorrespondence htime C)
    hZ a ha0 _ hρ' σ hσ s hs x hfloor
  obtain ⟨z, hz⟩ := hSlice A hrows.limitRow htol φ R (hrows.pkbCorrespondence htime C) hZ a ha0
    _ hρ' (σ ∘ κ') (hσ.comp hκ') (fun m => s (κ' m)) (hs.comp hκ'.tendsto_atTop)
    (fun m => x (κ' m)) (fun m => hfloor (κ' m)) p hp
  refine ⟨κ', hκ', p, ⟨z, hz⟩, ?_⟩
  refine (hrows.pkb_rowPointsConvergeWithin_iff htime C (fun m => σ (κ' m)) _ _ p).2 ?_
  obtain ⟨xs, hxs, hc⟩ := hp
  refine ⟨xs, fun m => ⟨?_, (hxs m).2⟩, hc⟩
  rw [(hxs m).1, hs_def]
  simp [htime]

/-- **Child (a) from Lane C's subconvergence statement alone**: the slice statement is
`limitRowRegularScaleLimitSlice'`. -/
theorem limitPointRegularGen'_of_subconverge {n k Δ : ℕ}
    (hSub : LimitRowRegularScaleSubconvergeStatement'.{u} E) :
    LimitPointRegularGen'.{u} E n k Δ :=
  limitPointRegularGen'_of_subconverge_slice hSub limitRowRegularScaleLimitSlice'

/-- **Child (a) from Lane C's subconvergence and compact-capture statements.** -/
theorem limitPointRegularGen'_of_subconverge_compact {n k Δ : ℕ}
    (hSub : LimitRowRegularScaleSubconvergeStatement'.{u} E)
    (hCpt : LimitRowRegularScaleLimitCompactStatement'.{u} E) :
    LimitPointRegularGen'.{u} E n k Δ :=
  limitPointRegularGen'_of_subconverge_slice hSub (pkb_limitSlice_of_limitCompact hCpt)

/-- **`RowSlicePointKernelLimitStatementGen'` over Lane C's subconvergence statement.** Child
(a) is `limitPointRegularGen'_of_subconverge`; child (b) is `kernelConvergenceGen'_holds`. -/
theorem rowSlicePointKernelLimitGen'_of_subconverge {n k Δ : ℕ}
    (hSub : LimitRowRegularScaleSubconvergeStatement'.{u} E) :
    RowSlicePointKernelLimitStatementGen'.{u} E n k Δ :=
  rowSlicePointKernelLimitGen'_of_limitPointRegular (limitPointRegularGen'_of_subconverge hSub)

/-- **`RowSlicePointKernelLimitStatementGen'` over Lane C's subconvergence and compact-capture
statements**, without the proved slice statement. -/
theorem rowSlicePointKernelLimitGen'_of_subconverge_compact {n k Δ : ℕ}
    (hSub : LimitRowRegularScaleSubconvergeStatement'.{u} E)
    (hCpt : LimitRowRegularScaleLimitCompactStatement'.{u} E) :
    RowSlicePointKernelLimitStatementGen'.{u} E n k Δ :=
  rowSlicePointKernelLimitGen'_of_limitPointRegular
    (limitPointRegularGen'_of_subconverge_compact hSub hCpt)

end RicciFlow.Bamler.Structure
