/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastWindowCoordBoundGenPort
import RicciFlow.Bamler.Structure.CentredPastBaseChangeTransportChildren
import RicciFlow.Bamler.Structure.CentredPastBaseChangeTopAbsorbProof
import RicciFlow.Bamler.Structure.CentredPastBaseChangeFutureContinuousProof
import RicciFlow.Bamler.Structure.ExtendAmbientReindexPointProof
import RicciFlow.Bamler.Structure.CentredLimitCentreClaimGenProof

/-! # (a′-Gen) the change of basepoint for the Gen rows, over its children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 7123–7131 (`SYNChangeBaseConv`);
Bamler II, arXiv:2008.09298v2, Theorem 6.40 (`Thm_change_basepoints`), Definitions 5.1, 6.10,
9.11 and Lemma 3.4.

`centredPastBaseChangeTransportGen'_of_children` proves (a′-Gen)
`CentredPastBaseChangeTransportStatementGen'` (`CentredPastTiedLinesProof.lean:304`). It is the
line-for-line port of the `n = 4` closer `centredPastBaseChangeTransport'_of_children`
(`CentredPastBaseChangeTransportChildren.lean:401`): rows `h.limitRow ↦ h.pastLimitRow Y hent`,
`limitRow_centre_floor ↦ pastLimitRow_centre_floor`, `centredBaseEntropy ↦ baseEntropy`. The base
pair `BasePast.pair R x∞`, the slice isometries `BasePast.sliceIso` and the generic children are
reused unchanged; they do not mention the rows or `n`:

* child 1 `ShiftTransportTopStatement`: PROVED (`shiftTransportTop`);
* child 3 `BasePastFutureContinuousStatement`: PROVED (`basePastFutureContinuous`);
* child 7 `ExtendAmbientReindexPointStatement`: PROVED (`extendAmbientReindexPoint`);
* children 4 `BasePastRegularIffStatement`, 5 `BasePastRepointedIsoStatement`,
  6 `ShiftTransportPointStatement`: OPEN, dimension-free, shared with `n = 4`;
* child 2 is the only row-level child; its Gen port is the NEW child
  `CentredBaseRowValIsoStatementGen` below.

`centredLimitWindowGradientLinesGen'_of_baseChangeChildren` is (α2a′-Gen) over hComp-Gen,
(b-lines-Gen) and these children.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child 2-Gen: the base slab pair is the re-pointed forward slab pair, shifted, point by
point** (Bamler III line 7123; port of `CentredBaseRowValIsoStatement`, rows
`CentredPastRows ↦ CentredSplitRowsGen`, forward rows `h.pastLimitRow` with pole `sᵢ + 1/2`,
base rows `h.baseRow` with pole `sᵢ`). For the forward slab point `xp` at shifted time `-1/2`
with value `pᵢ`, the base slab pair is almost always isometric to the forward slab pair
re-pointed at `xp` and shifted by `+1/2`, the isometry is defined at every base time `u < 0`,
and it keeps the underlying point of `M`.

*Why true.* Both are support pairs of regular-slab kernels of the same solution, which agree on
the common slab (`CentredSplitRowsGen.pole_base_conjugateKernelMeasure_eq`,
`shift_conjugateKernelMeasure_eq`, `shiftMetric_eq`, all proved for every `n`) and have full
support before their poles. The slice maps are the explicit re-wraps of
`RowSlabShift.isAEIsometricOn_repointed_shift` (used by `CentredSplitRowsGen.slabIdentification`)
composed with the shift by `+1/2`, which keep `Subtype.val`. The base top time `0` (forward
`-1/2`) is the only missing time. Neither `n`, the floor pack `Φ` nor the splitting maps enter.
*Paper check.* Not vacuous: static flat rows, the identity of `M`. Without the value hypothesis
on `xp` it is false (another basepoint has another conjugate flow).
*Size.* As `n = 4` child 2: 200–300. -/
def CentredBaseRowValIsoStatementGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] (Φ : FiberFloorPack.{u} E (n - 2)) (A : ℝ)
    (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (h : CentredSplitRowsGen n Φ A X y s p B δ D) (Y : ℝ) (hent : h.PastPoleEntropy Y)
    (Y' : ℝ) (hent' : h.BaseEntropy Y') (i : ℕ)
    (xp : (h.pastLimitRow Y hent i).slabPair.flow.SpaceTime),
    (xp.time : ℝ) = -1 / 2 → Subtype.val xp.point = p i →
    ∃ ε : AEIsometry (h.baseRow Y' hent' i).slabPair
        (((h.pastLimitRow Y hent i).slabPair.repointed xp.time xp.point).parabolicRescale 1
          (1 / 2)),
      (∀ u ∈ Icc (h.baseRow Y' hent' i).shiftStart 0, u < 0 → u ∈ ε.times) ∧
      ∀ (u : ℝ) (hu : u ∈ ε.times)
        (v : (h.baseRow Y' hent' i).slabPair.flow.Slice ⟨u, ε.subset_left hu⟩),
        (Subtype.val (ScaledMetric.val (ε.iso.slice ⟨u, hu⟩ v)) : (X i).data.M) =
          (Subtype.val v : (X i).data.M)

/-! ## The closer -/

/-- **(a′-Gen) over child 2-Gen and the generic children 4, 5, 6** (children 1, 3, 7 proved;
port of `centredPastBaseChangeTransport'_of_children`). Along `σ` the poles subconverge within
`C` to `x∞` at time `-1/2`; the change of basepoint gives the convergence of the re-pointed
forward rows within `C` truncated; child 2-Gen and child 5 give the isometries of the base slab
pairs and of `R' = BasePast.pair R x∞` with the shifted re-pointed pairs; child 1 transports the
convergence to `(φ ∘ σ ∘ κ, R', C')`. Child 3 gives future continuity, child 4 the regular parts,
and children 6, 7 the compatibility. -/
theorem centredPastBaseChangeTransportGen'_of_children {n : ℕ}
    (h2 : CentredBaseRowValIsoStatementGen.{u} E n) (h4 : BasePastRegularIffStatement.{u})
    (h5 : BasePastRepointedIsoStatement.{u}) (h6 : ShiftTransportPointStatement.{u}) :
    CentredPastBaseChangeTransportStatementGen'.{u} E n := by
  intro _ _ _ A X y s p B δ D h Y hent φ R C hlim σ hσ
  have hR : R.times = Iic 0 := hlim.2.1
  have hH := (hlim.2.2.2.1 (Iic 0) subset_rfl).concentrated
  -- (a′1) the poles subconverge along `σ`
  obtain ⟨ρ₀, hρ₀, hfl⟩ := h.pastLimitRow_centre_floor Y hent
  obtain ⟨κ, hκ, xinf, xs, hxs, hpt⟩ := limitRowRegularScaleSubconverge' (E := E) Y
    (h.pastLimitRow Y hent) (h.pastLimitRow_tolerance_tendsto Y hent) φ R C hlim (1 / 2)
    (by norm_num) ρ₀ hρ₀ σ hσ (fun _ => 1 / 2) tendsto_const_nhds
    (fun k => p (φ (σ k))) (fun k => hfl (φ (σ k)))
  have hxs1 : ∀ n, ((xs n).time : ℝ) = -1 / 2 := fun n => by
    have h1 : ((xs n).time : ℝ) = -(1 / 2) := (hxs n).1
    linarith
  have hxt : (xinf.time : ℝ) = -1 / 2 := by
    have hT : Tendsto (fun n => ((xs n).time : ℝ)) atTop (𝓝 (xinf.time : ℝ)) :=
      ((MetricFlow.Correspondence.pointConvergesWithin_iff _ _ _ _).1 hpt).1
    exact tendsto_nhds_unique hT (tendsto_const_nhds.congr fun n => (hxs1 n).symm)
  have hθ : StrictMono (σ ∘ κ) := hσ.comp hκ
  have hleft : ∃ s : ℝ, s < (xinf.time : ℝ) ∧ Ioo s (xinf.time : ℝ) ⊆ R.times :=
    ⟨-1, by rw [hxt]; norm_num, fun t ht => by
      rw [hR]
      exact mem_Iic.mpr (by linarith [ht.2])⟩
  -- (BP) the re-pointed forward rows converge within `C` truncated
  have hBP := ((hlim.2.2.2.2.2.2.2).comp_strictMono hθ).repointed ordConnected_Iic hH _ _ hpt
    hleft
  have hent' : h.BaseEntropy A := h.baseEntropy
  -- the isometries of the limit and of the rows
  obtain ⟨einf, heinf_times, heinf_map⟩ := h5 R xinf hR (1 / 2) (by rw [hxt]; norm_num)
  have hrow := fun n => h2 _ A X y s p B δ D h Y hent A hent' (φ ((σ ∘ κ) n))
    (xs n) (hxs1 n) (hxs n).2
  choose er her_times her_val using hrow
  let eF : ∀ o, AEIsometry
      (limitRowFamily (h.baseRow A hent') (φ ∘ σ ∘ κ) (BasePast.pair R xinf hR) o)
      (((limitRowFamily (h.pastLimitRow Y hent) φ R (o.map (σ ∘ κ))).repointed
        (SmoothConvergence.extend
          (P := fun o => limitRowFamily (h.pastLimitRow Y hent) φ R (o.map (σ ∘ κ))) xinf xs o).time
        (SmoothConvergence.extend
          (P := fun o => limitRowFamily (h.pastLimitRow Y hent) φ R (o.map (σ ∘ κ))) xinf xs
            o).point).parabolicRescale 1 (1 / 2)) :=
    fun o => match o with
    | none => einf
    | some n => er n
  have hfwd : ∀ k, (h.pastLimitRow Y hent k).shiftStart =
      (h.baseRow A hent' k).shiftStart - 1 / 2 := fun k => by
    rw [h.pastLimitRow_shiftStart, h.baseRow_shiftStart_eq]
    ring
  have hAB : parabolicTimes (Iic (0 : ℝ) ∩ (R.times ∩ Iio (xinf.time : ℝ))) 1 (1 / 2) ⊆
      Iic 0 := by
    intro s hs
    have h2 : (s - 1 / 2) / ((1 : ℝ≥0) : ℝ) ^ 2 < (xinf.time : ℝ) :=
      (show (s - 1 / 2) / ((1 : ℝ≥0) : ℝ) ^ 2 ∈
        Iic (0 : ℝ) ∩ (R.times ∩ Iio (xinf.time : ℝ)) from hs).2.2
    rw [hxt, NNReal.coe_one, one_pow, div_one] at h2
    exact mem_Iic.mpr (by linarith)
  -- (a′3) shift and transport: the base rows converge within `C'`
  have hconv := shiftTransportTop hBP (1 / 2) 0
    (limitRowFamily (h.baseRow A hent') (φ ∘ σ ∘ κ) (BasePast.pair R xinf hR)) eF hAB
    measurableSet_Iic (fun t ht => ht)
    (fun t ht hlt => ⟨mem_Iic.mpr (by linarith),
      show t - 1 / 2 < (xinf.time : ℝ) by rw [hxt]; linarith⟩)
    (fun n t ht hn => by
      have h3 := (show t - 1 / 2 ∈ Icc (h.pastLimitRow Y hent (φ ((σ ∘ κ) n))).shiftStart 0
        from hn.1).1
      rw [hfwd] at h3
      exact (⟨by linarith, ht⟩ : t ∈ Icc (h.baseRow A hent' (φ ((σ ∘ κ) n))).shiftStart 0))
    (fun n => (LimitRow.isGreatest_slab (h.baseRow A hent' (φ ((σ ∘ κ) n)))).1)
    (fun _ => ordConnected_Icc)
  have : ∀ t, CompleteSpace (C.Space t) := hlim.2.2.2.2.2.1
  have : ∀ t, SeparableSpace (C.Space t) := hlim.2.2.2.2.2.2.1
  refine ⟨κ, hκ, A, hent', BasePast.pair R xinf hR, _, ⟨hlim.1.comp hθ, rfl,
    basePastFutureContinuous R xinf hR hlim.2.2.1,
    fun J hJ => BasePast.pair_compactnessBounds R xinf hR hH hJ,
    BasePast.pair_hasSingletonSlice R xinf hR, ?_, ?_, hconv⟩,
    fun t t' ht hlt => BasePast.sliceIso R xinf hR t t' (by rw [ht, hxt]; ring)
      (by rw [hxt]; exact hlt), fun t t' ht hlt v => h4 R xinf hR t t' _ _ v, ?_⟩
  · exact fun t => @Correspondence.extendAmbient_completeSpace _ _ _ _ _ _ _
      (fun _ => by change CompleteSpace (ScaledMetric 1 (C.Space _)); infer_instance) t
  · exact fun t => @Correspondence.extendAmbient_separableSpace _ _ _ _ _ _ _
      (fun _ => by change SeparableSpace (ScaledMetric 1 (C.Space _)); infer_instance) t
  -- (a′4) compatibility
  intro t t' ht hlt v _ ρ _ xs' hcv
  obtain ⟨ys, hys, hpc⟩ := hcv
  have hpc' := (SmoothConvergence.pointConvergesWithin_reindex_map_map_iff (C := C)
    (σ := σ ∘ κ) (κ := ρ) (⟨t, v⟩ : R.flow.SpaceTime) ys).2 hpc
  have hyt : ∀ n, ((ys n).time : ℝ) = t := fun n => (hys n).1
  have hlt' : (t : ℝ) < xinf.time := by rw [hxt]; exact hlt
  have hltn : ∀ n, ((ys n).time : ℝ) < (xs (ρ n)).time := fun n => by
    rw [hyt, hxs1]
    exact hlt
  -- the base points: the same points of `M`, through the row isometries
  have hpts : ∀ n, ∃ q : (h.baseRow A hent' (φ ((σ ∘ κ) (ρ n)))).slabPair.flow.SpaceTime,
      (q.time : ℝ) = t' ∧ Subtype.val q.point = xs' n ∧
      ∀ hε : (q.time : ℝ) ∈ (er (ρ n)).times,
        (⟨parabolicPreTime ⟨_, (er (ρ n)).subset_right hε⟩,
          ScaledMetric.val ((er (ρ n)).iso.slice ⟨_, hε⟩ q.point)⟩ :
          ((h.pastLimitRow Y hent (φ ((σ ∘ κ) (ρ n)))).slabPair.repointed (xs (ρ n)).time
            (xs (ρ n)).point).flow.SpaceTime) =
          ⟨⟨(ys n).time, (ys n).time.2, hltn n⟩, (ys n).point⟩ := by
    intro n
    have hmem : (t' : ℝ) ∈ Icc (h.baseRow A hent' (φ ((σ ∘ κ) (ρ n)))).shiftStart 0 := by
      have h3 := (show ((ys n).time : ℝ) ∈
        Icc (h.pastLimitRow Y hent (φ ((σ ∘ κ) (ρ n)))).shiftStart 0 from (ys n).time.2).1
      rw [hfwd, hyt] at h3
      exact ⟨by rw [ht]; linarith, by rw [ht]; linarith⟩
    have hdef : (t' : ℝ) ∈ (er (ρ n)).times :=
      her_times (ρ n) t' hmem (by rw [ht]; linarith)
    have hpre : (⟨(ys n).time, (ys n).time.2, hltn n⟩ :
        ((h.pastLimitRow Y hent (φ ((σ ∘ κ) (ρ n)))).slabPair.repointed (xs (ρ n)).time
          (xs (ρ n)).point).times) = parabolicPreTime ⟨t', (er (ρ n)).subset_right hdef⟩ :=
      Subtype.ext (by simp [hyt, ht])
    let q : (h.baseRow A hent' (φ ((σ ∘ κ) (ρ n)))).slabPair.flow.SpaceTime :=
      ⟨⟨t', (er (ρ n)).subset_left hdef⟩, ((er (ρ n)).iso.slice ⟨t', hdef⟩).symm
        (ScaledMetric.mk ((((h.pastLimitRow Y hent (φ ((σ ∘ κ) (ρ n)))).slabPair.repointed
          (xs (ρ n)).time (xs (ρ n)).point).flow.sliceCongr hpre (ys n).point)))⟩
    have hq : ScaledMetric.val ((er (ρ n)).iso.slice ⟨t', hdef⟩ q.point) =
        (((h.pastLimitRow Y hent (φ ((σ ∘ κ) (ρ n)))).slabPair.repointed
          (xs (ρ n)).time (xs (ρ n)).point).flow.sliceCongr hpre (ys n).point) := by
      exact congrArg ScaledMetric.val (IsometryEquiv.apply_symm_apply _ _)
    have hsc : ∀ (a b : ((h.pastLimitRow Y hent (φ ((σ ∘ κ) (ρ n)))).slabPair.repointed
        (xs (ρ n)).time (xs (ρ n)).point).times) (hab : a = b)
        (r : ((h.pastLimitRow Y hent (φ ((σ ∘ κ) (ρ n)))).slabPair.repointed
          (xs (ρ n)).time (xs (ρ n)).point).flow.Slice a),
        (Subtype.val ((((h.pastLimitRow Y hent (φ ((σ ∘ κ) (ρ n)))).slabPair.repointed
          (xs (ρ n)).time (xs (ρ n)).point).flow.sliceCongr hab r)) :
            (X (φ ((σ ∘ κ) (ρ n)))).data.M) = (Subtype.val r : (X (φ ((σ ∘ κ) (ρ n)))).data.M) := by
      intro a b hab r
      subst hab
      rfl
    refine ⟨q, rfl, ?_, fun _ => ?_⟩
    · have hv := her_val (ρ n) t' hdef q.point
      have hw : (Subtype.val (ScaledMetric.val ((er (ρ n)).iso.slice ⟨t', hdef⟩ q.point)) :
          (X (φ ((σ ∘ κ) (ρ n)))).data.M) = Subtype.val (ys n).point := by
        rw [hq]
        exact hsc _ _ hpre _
      exact hv.symm.trans (hw.trans (hys n).2)
    · change (⟨parabolicPreTime ⟨t', (er (ρ n)).subset_right hdef⟩,
        ScaledMetric.val ((er (ρ n)).iso.slice ⟨t', hdef⟩ q.point)⟩ :
          ((h.pastLimitRow Y hent (φ ((σ ∘ κ) (ρ n)))).slabPair.repointed (xs (ρ n)).time
            (xs (ρ n)).point).flow.SpaceTime) = _
      rw [hq]
      exact ShiftCorr.spaceTime_mk_sliceCongr _ hpre _
  choose ys' hys't hys'v hys'm using hpts
  have key := h6 (fun o => limitRowFamily (h.pastLimitRow Y hent) φ R ((o.map ρ).map (σ ∘ κ)))
    ((C.reindex (Option.map (σ ∘ κ))).reindex (Option.map ρ))
    (fun o => (SmoothConvergence.extend
      (P := fun o => limitRowFamily (h.pastLimitRow Y hent) φ R (o.map (σ ∘ κ))) xinf xs
        (o.map ρ)).time)
    (fun o => (SmoothConvergence.extend
      (P := fun o => limitRowFamily (h.pastLimitRow Y hent) φ R (o.map (σ ∘ κ))) xinf xs
        (o.map ρ)).point) (1 / 2)
    (fun o => limitRowFamily (h.baseRow A hent') (φ ∘ σ ∘ κ) (BasePast.pair R xinf hR)
      (o.map ρ)) (fun o => eF (o.map ρ)) hAB
    (SmoothConvergence.extend
      (P := fun o => limitRowFamily (h.pastLimitRow Y hent) φ R ((o.map ρ).map (σ ∘ κ)))
      (⟨t, v⟩ : R.flow.SpaceTime) ys)
    (fun o => match o with
      | none => hlt'
      | some n => hltn n)
    (SmoothConvergence.extend
      (P := fun o => limitRowFamily (h.baseRow A hent') (φ ∘ σ ∘ κ) (BasePast.pair R xinf hR)
        (o.map ρ))
      (⟨t', BasePast.sliceIso R xinf hR t t' (by rw [ht, hxt]; ring) hlt' v⟩ :
        (BasePast.pair R xinf hR).flow.SpaceTime) ys') hpc'
    (fun o => match o with
      | none => ht
      | some n => by
          change ((ys' n).time : ℝ) = (ys n).time + 1 / 2
          rw [hys't n, hyt n]
          exact ht)
    (fun o => match o with
      | none => fun s _ hs => heinf_times s (by
          have hs' : s ≤ (t' : ℝ) := hs
          rw [ht] at hs'
          linarith)
      | some n => fun s hs hle => her_times (ρ n) s hs (by
          have hs' : s ≤ ((ys' n).time : ℝ) := hle
          rw [hys't n, ht] at hs'
          linarith))
    (fun o => match o with
      | none => fun hε => heinf_map t t' _ hlt' hε v
      | some n => fun hε => hys'm n hε)
    (fun o => match o with
      | none => fun _ hs _ => hs
      | some n => fun s hs _ => by
          have hs' : s < (xinf.time : ℝ) := hs
          change s < ((xs (ρ n)).time : ℝ)
          rw [hxs1]
          rw [hxt] at hs'
          exact hs')
    (by
      have hRm : MeasurableSet R.times := by rw [hR]; exact measurableSet_Iic
      exact measurableSet_Iic.inter (hRm.inter measurableSet_Iio))
    (fun s hs _ => by
      have hs' : s < (t' : ℝ) := hs
      change (s - 1 / 2) / ((1 : ℝ≥0) : ℝ) ^ 2 ∈ Iic (0 : ℝ) ∩ (R.times ∩ Iio (xinf.time : ℝ))
      rw [NNReal.coe_one, one_pow, div_one, hxt]
      rw [ht] at hs'
      exact ⟨mem_Iic.mpr (by linarith), hR.symm.subset (mem_Iic.mpr (by linarith)),
        mem_Iio.mpr (by linarith)⟩)
  exact ⟨ys', fun n => ⟨hys't n, hys'v n⟩, extendAmbientReindexPoint _ hAB ρ _ _ _ key⟩


/-- **(α2a′-Gen) over hComp-Gen, (b-lines-Gen) and the (a′-Gen) children**:
`centredLimitWindowGradientLinesGen'_of_compBaseChangeLines` with (a′-Gen) from
`centredPastBaseChangeTransportGen'_of_children`. -/
theorem centredLimitWindowGradientLinesGen'_of_baseChangeChildren {n : ℕ}
    (hComp : Thm1550CompletenessStatement.{u} E n 2 (n - 2))
    (h2 : CentredBaseRowValIsoStatementGen.{u} E n) (h4 : BasePastRegularIffStatement.{u})
    (h5 : BasePastRepointedIsoStatement.{u}) (h6 : ShiftTransportPointStatement.{u})
    (hlines : LimitRowTiedLinesOfTieStatementGen.{u} E n (n - 2)) :
    CentredLimitWindowGradientLinesStatementGen'.{u} E n :=
  centredLimitWindowGradientLinesGen'_of_compBaseChangeLines hComp
    (centredPastBaseChangeTransportGen'_of_children h2 h4 h5 h6) hlines

end RicciFlow.Bamler.Structure
