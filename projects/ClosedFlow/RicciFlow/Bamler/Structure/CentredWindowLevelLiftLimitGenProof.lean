/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredWindowLevelSegmentLiftGenSplit

/-! # (SL-2-Gen) limits of lifted window points are lifted, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7137–7143 (`Σ⁰_∞` complete, `F_t` continuous). Target: (SL-2)
`CentredWindowLevelLiftLimitStatementGen E n` (`CentredWindowLevelSegmentLiftGenSplit.lean`),
job J394.

* `windowLevelLiftGen_of_tendsto` (any metric flow with time-independent transitions): if regular
  points `x_k → x_∞` at a window time `t ∈ (-3/4, -1/2)` have level lifts `q_k` with
  `d_{g(-1/2)}(p₀, q_k) ≤ ρ_k → ρ`, then `x_∞` has a level lift `q'` with `d(p₀, q') ≤ ρ`.
  The `q_k` lie in `{yinf = 0} ∩ B(q, r)` for one `r` (finite distance inside the component of
  `q`, `edist_ne_top_of_mem_connectedComponent`), compact by `hfib`; a subsequence converges to
  `q*`, level, in the component of `q` (closed), with `d(p₀, q*) ≤ ρ` (continuity of the
  distance). `hsurv` at a time `t' ∈ (-3/4, t)` gives a chart `c'` over `[t', -1/2]` through
  `c(q*, -1/2)`; the open embedding `c'` pulls `c(q_k, -1/2) → c'(q'', -1/2)` back to points
  `b_k → q''`, worldline uniqueness (`regularChart_worldline_eq_of_eq`) on `[t, -1/2]` gives
  `x_k = c'(b_k, t) → c'(q'', t)`, and the regular part is Hausdorff, so `x_∞ = c'(q'', t)`.
* `centredWindowLevelLiftLimitGen`: (SL-2) itself, with time-independent transitions from the
  `H`-concentration of the limit (`hlim`).

No `hLim`, CSR, curvature decay, `hstar`, B1, `NashRowOriginalRadius*` is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection (hessTensorAt)
open DifferentialGeometry.Geometry.Operator (gradientFun)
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

section Generic

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- **Limits of lifted window points are lifted** (Bamler III lines 7137–7143), for any metric
flow with time-independent transitions. -/
theorem windowLevelLiftGen_of_tendsto {m : ℕ} (hTI : F.TransitionsTimeIndependent)
    (c : F.RegularChart) (hq : (-1 / 2 : ℝ) ∈ c.times) (hint : (-1 / 2 : ℝ) ∈ interior c.times)
    (q : c.Carrier) (yinf : Fin m → c.Carrier → ℝ)
    (hfib : ∀ r : ℝ, IsCompact ({q' | ∀ a, yinf a q' = 0} ∩
      closure (riemannianBallOf (c.metric (-1 / 2)) q r)))
    (hsurv : ∀ q' : c.Carrier, (∀ a, yinf a q' = 0) → ∀ t ∈ Ioo (-3 / 4 : ℝ) (-1 / 4),
      ∃ (c' : F.RegularChart) (q'' : c'.Carrier) (h₁ : (-1 / 2 : ℝ) ∈ c'.times),
        t ∈ c'.times ∧ uIcc t (-1 / 2) ⊆ c'.times ∧
        c'.toSpaceTime (q'', ⟨-1 / 2, h₁⟩) = c.toSpaceTime (q', ⟨-1 / 2, hq⟩))
    {t : ℝ} (ht : t ∈ Ioo (-3 / 4 : ℝ) (-1 / 2)) (xs : ℕ → F.regularPart) (x : F.regularPart)
    (hxs : Tendsto xs atTop (𝓝 x)) (qs : ℕ → c.Carrier) (p₀ : c.Carrier) (ρ : ℕ → ℝ) (ρl : ℝ)
    (hρ : Tendsto ρ atTop (𝓝 ρl))
    (hqs : ∀ k, windowLevelLiftGen c hq q yinf t (xs k : F.SpaceTime) (qs k) ∧
      riemannianEDistOf (c.metric (-1 / 2)) p₀ (qs k) ≤ ENNReal.ofReal (ρ k)) :
    ∃ q' : c.Carrier, windowLevelLiftGen c hq q yinf t (x : F.SpaceTime) q' ∧
      riemannianEDistOf (c.metric (-1 / 2)) p₀ q' ≤ ENNReal.ofReal ρl := by
  classical
  choose hL hd using hqs
  unfold windowLevelLiftGen at hL
  choose ck bk htk h1k hIk hbk hbasek hcck hlevk using hL
  have hcO : (-1 / 2 : ℝ) ∈ c.openTimes :=
    ⟨hq, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hint)⟩
  -- Step 1: the `q_k` lie in one compact set.
  obtain ⟨M', hM0, hρM⟩ : ∃ M' : ℝ, 0 ≤ M' ∧ ∀ k, ρ k ≤ M' := by
    obtain ⟨M, hM⟩ := hρ.bddAbove_range
    exact ⟨max M 0, le_max_right _ _, fun k => (hM ⟨k, rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨D0, hD0, hD⟩ : ∃ D0 : ℝ, 0 ≤ D0 ∧
      ENNReal.ofReal D0 = riemannianEDistOf (c.metric (-1 / 2)) q (qs 0) :=
    ⟨_, ENNReal.toReal_nonneg, ENNReal.ofReal_toReal
      (WindowFiberLinkMapProof.edist_ne_top_of_mem_connectedComponent c (-1 / 2) (hcck 0))⟩
  have hK : ∀ k, qs k ∈ {q' | ∀ a, yinf a q' = 0} ∩
      closure (riemannianBallOf (c.metric (-1 / 2)) q (D0 + 2 * M' + 1)) := by
    intro k
    refine ⟨hlevk k, subset_closure ?_⟩
    have e0 : riemannianEDistOf (c.metric (-1 / 2)) (qs 0) p₀ ≤ ENNReal.ofReal M' := by
      rw [riemannianEDistOf_comm]
      exact (hd 0).trans (ENNReal.ofReal_le_ofReal (hρM 0))
    have ek : riemannianEDistOf (c.metric (-1 / 2)) p₀ (qs k) ≤ ENNReal.ofReal M' :=
      (hd k).trans (ENNReal.ofReal_le_ofReal (hρM k))
    change riemannianEDistOf (c.metric (-1 / 2)) q (qs k) < ENNReal.ofReal (D0 + 2 * M' + 1)
    calc riemannianEDistOf (c.metric (-1 / 2)) q (qs k)
        ≤ riemannianEDistOf (c.metric (-1 / 2)) q (qs 0) +
            (riemannianEDistOf (c.metric (-1 / 2)) (qs 0) p₀ +
              riemannianEDistOf (c.metric (-1 / 2)) p₀ (qs k)) :=
          (riemannianEDistOf_triangle _ _ (qs 0) _).trans
            (add_le_add le_rfl (riemannianEDistOf_triangle _ _ p₀ _))
      _ ≤ riemannianEDistOf (c.metric (-1 / 2)) q (qs 0) +
            (ENNReal.ofReal M' + ENNReal.ofReal M') := add_le_add le_rfl (add_le_add e0 ek)
      _ = ENNReal.ofReal (D0 + 2 * M') := by
          rw [two_mul, ENNReal.ofReal_add hD0 (add_nonneg hM0 hM0), ENNReal.ofReal_add hM0 hM0,
            hD]
      _ < ENNReal.ofReal (D0 + 2 * M' + 1) :=
          (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  -- Step 2: a convergent subsequence `q_{ψ' k} → q*`.
  let _ : FirstCountableTopology c.Carrier :=
    ⟨fun y => by
      rw [← (chartAt (EuclideanSpace ℝ (Fin c.dim)) y).symm_map_nhds_eq (mem_chart_source _ y)]
      infer_instance⟩
  obtain ⟨qstar, hqK, ψ', hψ', hconvq⟩ := (hfib (D0 + 2 * M' + 1)).tendsto_subseq hK
  have hlev : ∀ a, yinf a qstar = 0 := hqK.1
  have hcc : qstar ∈ connectedComponent q :=
    isClosed_connectedComponent.mem_of_tendsto hconvq
      (Eventually.of_forall fun k => hcck (ψ' k))
  have hdist : riemannianEDistOf (c.metric (-1 / 2)) p₀ qstar ≤ ENNReal.ofReal ρl := by
    have h1 : Tendsto (fun k => riemannianEDistOf (c.metric (-1 / 2)) p₀ (qs (ψ' k))) atTop
        (𝓝 (riemannianEDistOf (c.metric (-1 / 2)) p₀ qstar)) :=
      ((DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist
        (c.metric (-1 / 2)) p₀).tendsto qstar).comp hconvq
    exact le_of_tendsto_of_tendsto' h1 ((ENNReal.tendsto_ofReal hρ).comp hψ'.tendsto_atTop)
      fun k => hd (ψ' k)
  -- Step 3: the survival chart of `q*` over `[t', -1/2]`, `t' < t`.
  obtain ⟨c', b', h₁', -, hU', hb'⟩ := hsurv qstar hlev ((t - 3 / 4) / 2)
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hc'I : Icc ((t - 3 / 4) / 2) (-1 / 2) ⊆ c'.times := by
    rw [← uIcc_of_le (by linarith [ht.2])]
    exact hU'
  have htc' : t ∈ c'.times := hc'I ⟨by linarith [ht.1], ht.2.le⟩
  have hc'Itt : Icc t (-1 / 2) ⊆ c'.times := fun s hs => hc'I ⟨by linarith [hs.1, ht.1], hs.2⟩
  have hc'ot : t ∈ c'.openTimes :=
    regularChart_Ioo_subset_openTimes c' (Ioo_subset_Icc_self.trans hc'I)
      ⟨by linarith [ht.1], ht.2⟩
  have hc'oh : (-1 / 2 : ℝ) ∈ c'.openTimes := regularChart_mem_openTimes_of_eq c' c h₁' hcO hb'
  -- Step 4: pull `c(q_k, -1/2) → c'(q'', -1/2)` back through the open embedding `c'`.
  have hz : Tendsto (fun k => c.toSpaceTime (qs (ψ' k), ⟨-1 / 2, hq⟩)) atTop
      (𝓝 (c'.toSpaceTime (b', ⟨-1 / 2, h₁'⟩))) := by
    rw [hb']
    exact (c.isOpenEmbedding_toSpaceTime.continuous.tendsto _).comp
      (hconvq.prodMk_nhds tendsto_const_nhds)
  have hev : ∀ᶠ k in atTop, c.toSpaceTime (qs (ψ' k), ⟨-1 / 2, hq⟩) ∈ range c'.toSpaceTime :=
    hz.eventually (c'.isOpen_range_toSpaceTime.mem_nhds (mem_range_self _))
  have : Nonempty (c'.Carrier × c'.times) := ⟨(b', ⟨-1 / 2, h₁'⟩)⟩
  let w : ℕ → c'.Carrier × c'.times := fun k =>
    Function.invFun c'.toSpaceTime (c.toSpaceTime (qs (ψ' k), ⟨-1 / 2, hq⟩))
  have hw : ∀ᶠ k in atTop, c'.toSpaceTime (w k) = c.toSpaceTime (qs (ψ' k), ⟨-1 / 2, hq⟩) :=
    hev.mono fun k hk => Function.invFun_eq hk
  have hwc : Tendsto w atTop (𝓝 (b', ⟨-1 / 2, h₁'⟩)) :=
    c'.isOpenEmbedding_toSpaceTime.isInducing.tendsto_nhds_iff.2
      (hz.congr' (hw.mono fun k hk => hk.symm))
  have hwt : ∀ᶠ k in atTop, ((w k).2 : ℝ) = -1 / 2 :=
    hw.mono fun k hk => congrArg (fun z : F.SpaceTime => (z.time : ℝ)) hk
  -- Step 5: worldline uniqueness on `[t, -1/2]`: `x_k = c'(b_k, t)`.
  have hxk : ∀ᶠ k in atTop, ((xs (ψ' k) : F.regularPart) : F.SpaceTime) =
      c'.toSpaceTime ((w k).1, ⟨t, htc'⟩) := by
    filter_upwards [hw, hwt] with k hk hkt
    have hIj : Icc t (-1 / 2) ⊆ (ck (ψ' k)).times := by
      rw [← uIcc_of_le ht.2.le]
      exact hIk (ψ' k)
    have hjt : t ∈ (ck (ψ' k)).openTimes :=
      RegularChart.mem_openTimes_of_isRegularPoint (ck (ψ' k)) (bk (ψ' k), ⟨t, htk (ψ' k)⟩)
        (by rw [hbk (ψ' k)]; exact (xs (ψ' k)).2)
    have hjh : (-1 / 2 : ℝ) ∈ (ck (ψ' k)).openTimes :=
      regularChart_mem_openTimes_of_eq (ck (ψ' k)) c (h1k (ψ' k)) hcO (hbasek (ψ' k))
    have hmeet : (ck (ψ' k)).toSpaceTime (bk (ψ' k), ⟨-1 / 2, hIj ⟨ht.2.le, le_rfl⟩⟩) =
        c'.toSpaceTime ((w k).1, ⟨-1 / 2, hc'Itt ⟨ht.2.le, le_rfl⟩⟩) :=
      (hbasek (ψ' k)).trans (hk.symm.trans
        (congrArg c'.toSpaceTime (Prod.ext rfl (Subtype.ext hkt))))
    have e := regularChart_worldline_eq_of_eq hTI (ck (ψ' k)) c' hIj hc'Itt hjt hjh hc'ot hc'oh
      (p := bk (ψ' k)) (q := (w k).1) (s₀ := -1 / 2) (s₁ := t) ⟨ht.2.le, le_rfl⟩
      ⟨le_rfl, ht.2.le⟩ hmeet
    rw [← hbk (ψ' k)]
    exact e
  -- Step 6: `x_k → c'(q'', t)`, and the regular part is Hausdorff.
  have hQ : Tendsto (fun k => ((xs (ψ' k) : F.regularPart) : F.SpaceTime)) atTop
      (𝓝 (c'.toSpaceTime (b', ⟨t, htc'⟩))) := by
    have h1 : Tendsto (fun k => c'.toSpaceTime ((w k).1, (⟨t, htc'⟩ : c'.times))) atTop
        (𝓝 (c'.toSpaceTime (b', ⟨t, htc'⟩))) :=
      (c'.isOpenEmbedding_toSpaceTime.continuous.tendsto _).comp
        (((continuous_fst.tendsto _).comp hwc).prodMk_nhds tendsto_const_nhds)
    exact h1.congr' (hxk.mono fun k hk => hk.symm)
  have hQreg : F.IsRegularPoint (c'.toSpaceTime (b', ⟨t, htc'⟩)) := c'.isRegularPoint _ hc'ot.2
  have hx : x = ⟨_, hQreg⟩ :=
    tendsto_nhds_unique (hxs.comp hψ'.tendsto_atTop) (tendsto_subtype_rng.2 hQ)
  refine ⟨qstar, ⟨c', b', htc', h₁', ?_, (congrArg Subtype.val hx).symm, hb', hcc, hlev⟩,
    hdist⟩
  rw [uIcc_of_le ht.2.le]
  exact hc'Itt

end Generic

/-- **(SL-2-Gen) proved**: `CentredWindowLevelLiftLimitStatementGen` holds, by
`windowLevelLiftGen_of_tendsto` with time-independent transitions from the `H`-concentration of
the limit (`hlim`); only `hint`, `hfib` and `hsurv` of the chart data are used. -/
theorem centredWindowLevelLiftLimitGen {n : ℕ} :
    CentredWindowLevelLiftLimitStatementGen.{u} E n := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlim _ _ _ _ _ _ _ _ _ _ _ c q hq yinf _ hint
    _ _ _ _ _ hfib hsurv _ _ _ _ _ _ _ _ _ _ _ _ _ _ t ht xs x hxs _ qs p₀ ρ ρl hρ hqs
  exact windowLevelLiftGen_of_tendsto
    (hlim.2.2.2.1 (Iic 0) Subset.rfl).concentrated.transitionsTimeIndependent c hq hint q yinf
    hfib hsurv ht xs x hxs qs p₀ ρ ρl hρ hqs

/-- **(SB-2-Gen) over (SL-1) and the time link** (SL-2 proved above), through
`centredWindowLevelSegmentLiftGen_of_children`. -/
theorem centredWindowLevelSegmentLiftGen_of_step {n : ℕ}
    (h1 : CentredWindowLevelSegmentStepStatementGen.{u} E n)
    (hT : CentredWindowTimeLinkStatementGen.{u} E n) :
    CentredWindowLevelSegmentLiftStatementGen.{u} E n :=
  centredWindowLevelSegmentLiftGen_of_children h1 centredWindowLevelLiftLimitGen hT

/-- **(κ4-Gen) over (SL-1), the time link, (M′-Gen) and (LC-Gen)** (SL-2 proved above), through
`centredLimitWindowLevelSurvivalGen_of_segmentStep`. -/
theorem centredLimitWindowLevelSurvivalGen_of_segmentStepLeaves {n : ℕ}
    (h1 : CentredWindowLevelSegmentStepStatementGen.{u} E n)
    (hT : CentredWindowTimeLinkStatementGen.{u} E n)
    (hM' : CentredWindowLevelComponentMeetStatementGen.{u} E n)
    (hLC : CentredWindowLevelCarrierComponentStatementGen.{u} E n) :
    CentredLimitWindowLevelSurvivalStatementGen.{u} E n :=
  centredLimitWindowLevelSurvivalGen_of_segmentStep h1 centredWindowLevelLiftLimitGen hT hM' hLC

end RicciFlow.Bamler.Structure
