/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredWindowLevelLinkClosedGenSplit
import RicciFlow.Bamler.Structure.CentredWindowLevelSurvivorReachGenSplit
import RicciFlow.Bamler.Structure.CentredWindowLevelCarrierComponentGenSplit
import RicciFlow.Bamler.Structure.CentredWindowTimeLinkRowCoordSupGenPort
import RicciFlow.Bamler.MetricFlow.ChartRealizationProof

/-! # Child (LC-b) of (M′-1): the window slice closedness over the time link

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7138–7144. Target: (LC-b) `CentredWindowSliceLimitClosedStatementGen`
(`CentredWindowLevelLinkClosedGenSplit.lean`, J401), job J410. Lean times are the paper's
halved: window `(-3/4, -1/2)`, survival interval `(-3/4, -1/4)`, `Σ⁰` at `-1/2`.

## What the paper uses (lines 7138–7144)

* Line 7141: "by passing Assumption (v) to the limit and using [SYNChangeBaseConv], … every
  point of `Σ⁰_∞` survives within `ℛ` until any time of `(-3/2, -1/2)`". In Lean this is the
  hypothesis `hsurv` of (LC-b) (pointwise, for every point of the level set `{yinf = 0}`).
* Line 7131: the splitting `ℛ_{(-∞,-1)} ≅ ℛ' × ℝ^{n-2}` by `y∞`
  (`Thm_limit_from_strong_splitting`, `Prop_eps_reg_codim_2`). In Lean: `hS`
  (`IsPastSpacetimeSplittingGen`: the `ℝ^{n-2}`-action `Ψ`, mapping regular charts to regular
  charts, with `u' ∘ Ψ_v = u' + v`).
* Lines 7142–7144: "the image `Σ⁰_∞(t)` … corresponds to `ℛ'⁰_t × {0}` … `ℛ'⁰` … corresponds to a
  constant flow … Therefore, the component of `ℛ_{(-3/2,-1)}` that intersects the worldline of
  `x_∞` corresponds to a constant flow on `N = ℝⁿ/Γ`". The content used here is: the points of
  `ℛ'⁰_t × ℝ^{n-2}` near the worldline all survive over the window (each is `Ψ_v` of a point on
  the worldline of a level point), and an open set of survivors is the carrier of ONE chart over
  the window — the flow box of Bamler II (Inventiones 2023) Theorem 9.12 / Lemma 9.23, which is
  PROVED in Lean (`RegularChart.flowBox`, `RegularChart.toSpaceTime_flowBox_self`, lane FB-9).
* The identification of `y∞` along worldlines (`Σ⁰_∞(t) ↔ ℛ'⁰_t × {0}`, i.e. `y∞(x(t)) = y∞(x)`)
  is the time link (SR-3-Gen) `CentredWindowTimeLinkStatementGen`
  (`CentredWindowLevelSurvivorReachGenSplit.lean`), an existing spine leaf (TL-b2, J395). It is
  not equivalent to (LC-b): it is a statement about the values of `u'` along chart worldlines
  over `[t, -1/2]`, with no survival or window chart in it.

## The proof (`centredWindowSliceLimitClosedGen_of_timeLink`)

Let `x = c'(b, -5/8)` on the worldline of `q' ∈ Σ⁰`. For `b'` near `b` put `z = c'(b', -5/8)` and
`P(b') = Ψ_{-u'(z)}(z)` (`windowLevelProjGen`, continuous). By the time link `u'(c'(b, -5/8)) =
yinf q' = 0`, so `P(b) = x`; hence for `b'` near `b`, `P(b') = c'(b₀, -5/8)` with `c'(b₀, -1/2) =
c(q₀, -1/2)`. Then `u'(P b') = 0` (shift law) and the time link give `yinf q₀ = 0`, so by `hsurv`
at `t' = (t - 3/4)/2` a chart `c_t` carries `q₀` over `[t', -1/2]`; worldline uniqueness gives
`c_t(q_t, -5/8) = P(b')`, and `Ψ_{u'(z)}` maps `c_t` to a chart through `z` over `(t', -1/2)`.
So `z` survives until every window time `t`. The survivors form a neighbourhood of `x` in the
slice manifold, and the flow box over it is a window chart through `x`.

The hypothesis `x ∈ closure W` of (LC-b) is not needed.

No `hLim`, `CanonicalSplittingRegularity`, curvature decay, `hstar`, B1, `NashRowOriginalRadius*`,
(A-Gen), (AC-L-Gen), (ii-b-Gen), (M-Gen) or (κ4-Gen) is used.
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

/-! ## Generic: survival along a chart, and the flow-box window chart -/

section Generic

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- **A chart point survives until every relatively open time of its chart** (journal
Definition 9.3): if `z = ψ(p, τ)` with `τ, s` relatively open times of `ψ`, then `s` lies in the
survival times of `z` in `R = F.regularPartSpacetime hI hIn hcompat`. -/
theorem regularChart_mem_survivalTimes (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (ψ : F.RegularChart) (p : ψ.Carrier) {τ s : ℝ} (hτ : τ ∈ ψ.openTimes)
    (hs : s ∈ ψ.openTimes) (z : F.regularPart) (hz : ψ.toSpaceTime (p, ⟨τ, hτ.1⟩) = z) :
    s ∈ (F.regularPartSpacetime hI hIn hcompat).survivalTimes z := by
  have hseg : uIcc τ s ⊆ ψ.openTimes := ψ.ordConnected_openTimes.uIcc_subset hτ hs
  have h := RicciFlow.Geometry.RicciFlowSpacetime.survivesTo_chart
    (𝓢 := F.regularPartSpacetime hI hIn hcompat) ⟨ψ, rfl⟩ p hτ hs hseg
  have hz' : ψ.toRegularPartChart (p, ⟨τ, hτ⟩) = z := Subtype.ext hz
  rw [hz'] at h
  exact h.mem_survivalTimes

/-- **Survivors near a slice point give a window chart** (the flow box, Bamler II Theorem 9.12 /
Lemma 9.23, lane FB-9). If every point of the slice manifold at `-5/8` near `x` survives until
every time of the window `(-3/4, -1/2) ⊆ I`, then `x` is a window point: the flow-box chart over
an open neighbourhood of survivors has times `(-3/4, -1/2)` and is the inclusion at `-5/8`. -/
theorem mem_windowSlicePointsGen_of_eventually_survival (hI : I.OrdConnected)
    (hIn : I.Nontrivial)
    (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (hJI : Ioo (-3 / 4 : ℝ) (-1 / 2) ⊆ I) {n : ℕ} {x : SliceManifold F (-5 / 8) n}
    (hx : ∀ᶠ z : SliceManifold F (-5 / 8) n in 𝓝 x, Ioo (-3 / 4 : ℝ) (-1 / 2) ⊆
      (F.regularPartSpacetime hI hIn hcompat).survivalTimes (z : F.regularPart)) :
    x ∈ windowSlicePointsGen F n := by
  obtain ⟨U, hUs, hUo, hxU⟩ := mem_nhds_iff.1 hx
  have hJ : ∀ r ∈ Ioo (-3 / 4 : ℝ) (-1 / 2), Ioo (-3 / 4 : ℝ) (-1 / 2) ∈ 𝓝[I] r :=
    fun r hr => mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hr)
  have hm : (-5 / 8 : ℝ) ∈ Ioo (-3 / 4 : ℝ) (-1 / 2) := ⟨by norm_num, by norm_num⟩
  let S : Opens (SliceManifold F (-5 / 8) n) := ⟨U, hUo⟩
  have hsurv : ∀ y ∈ S, Ioo (-3 / 4 : ℝ) (-1 / 2) ⊆
      (F.regularPartSpacetime hI hIn hcompat).survivalTimes (y : F.regularPart) :=
    fun y hy => hUs hy
  exact ⟨RegularChart.flowBox hI hIn hcompat S ordConnected_Ioo hJI hJ hsurv, ⟨x, hxU⟩, hm,
    subset_rfl, RegularChart.toSpaceTime_flowBox_self hI hIn hcompat S ordConnected_Ioo hJI hJ
      hsurv hm ⟨x, hxU⟩⟩

/-- `Ψ_v ∘ Ψ_{-v} = id` on `ℛ_{<-1/2}` (action laws of the splitting). -/
theorem pastSliceActionPointGen_neg_cancel {k : ℕ} {u' : Fin k → F.SpaceTime → ℝ}
    {Ψ : ∀ t : I, EuclideanSpace ℝ (Fin k) → F.Slice t → F.Slice t}
    (hS : IsPastSpacetimeSplittingGen F u' Ψ) {z : F.SpaceTime} (hz : z ∈ pastRegularPart F)
    (v : EuclideanSpace ℝ (Fin k)) :
    pastSliceActionPointGen Ψ v (pastSliceActionPointGen Ψ (-v) z) = z := by
  have hadd := hS.add z hz v (-v)
  rw [add_neg_cancel, hS.zero z hz] at hadd
  unfold pastSliceActionPointGen
  dsimp only
  rw [← hadd]

end Generic

/-! ## (LC-b) over the time link -/

/-- **(LC-b) over the time link (SR-3-Gen)** (Bamler III lines 7138–7144). See the module
docstring: survivors of the window form a neighbourhood of `x` (level points by `hsurv`, the rest
by the translations `Ψ` of `hS`, matched through the time link), and the flow box over it is a
window chart through `x`. -/
theorem centredWindowSliceLimitClosedGen_of_timeLink {n : ℕ}
    (hTL : CentredWindowTimeLinkStatementGen.{u} E n) :
    CentredWindowSliceLimitClosedStatementGen.{u} E n := by
  intro _ hP161 hdim h2n _ A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr
    hhe ξ hξ u' Ψ htie' hS q' hq' c' b h₁ h₂ hI e₁ x e₂ _
  have hTI : R.flow.TransitionsTimeIndependent :=
    (hlim.2.2.2.1 (Iic 0) Subset.rfl).concentrated.transitionsTimeIndependent
  have hlink := hTL hP161 hdim h2n A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d
    hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl
    hgr hhe ξ hξ u' Ψ htie' hS
  have hcompat := RegularChart.compatible_toRegularPartChart_of_transitionsTimeIndependent hTI
  have hRt : R.times = Iic 0 := hlim.2.1
  have hIo : R.times.OrdConnected := by rw [hRt]; exact ordConnected_Iic
  have hIn : R.times.Nontrivial := by
    rw [hRt]; exact ⟨-1, (by norm_num : (-1 : ℝ) ≤ 0), 0, (le_refl (0 : ℝ)), by norm_num⟩
  have hJI : Ioo (-3 / 4 : ℝ) (-1 / 2) ⊆ R.times := by
    rw [hRt]; exact fun r hr => (mem_Iic.2 (by linarith [hr.2]) : r ∈ Iic (0 : ℝ))
  have hl : (-5 / 8 : ℝ) ∈ Icc (-5 / 8 : ℝ) (-1 / 2) := ⟨le_rfl, by norm_num⟩
  have hr : (-1 / 2 : ℝ) ∈ Icc (-5 / 8 : ℝ) (-1 / 2) := ⟨by norm_num, le_rfl⟩
  have ho : (-5 / 8 : ℝ) ∈ c'.openTimes :=
    ⟨h₂, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 (hI hl))⟩
  have hn : c'.dim = n := SliceManifold.dim_eq_of_toSpaceTime_eq x c' h₂ e₂
  have hxe : x = c'.toSliceManifold ho hn b := SliceManifold.ext (Subtype.ext e₂.symm)
  have hIcc : Icc (-5 / 8 : ℝ) (-1 / 2) ⊆ c'.times := hI.trans interior_subset
  have hw58 : (-5 / 8 : ℝ) ∈ Ioo (-3 / 4 : ℝ) (-1 / 2) := ⟨by norm_num, by norm_num⟩
  have hq0 : ∀ a, yinf a q' = 0 := (windowLevelComponentGen_subset c q yinf hq').2
  -- the level projection at `-5/8` in the chart `c'`
  set P := windowLevelProjGen c' u' Ψ h₂ with hPdef
  have hPc : Continuous P := continuous_windowLevelProjGen c' hS h₂ ho (by norm_num)
  have hPb : P b = c'.toSpaceTime (b, ⟨-5 / 8, h₂⟩) :=
    windowLevelProjGen_eq_self c' hS h₂ ho (by norm_num) b fun a => by
      rw [hlink q' c' b (-5 / 8) h₂ h₁ hw58 hIcc e₁ a, hq0 a]
  -- the open set of chart points over `c` at `-1/2`
  let G : c'.Carrier → R.flow.SpaceTime := fun b' => c'.toSpaceTime (b', ⟨-1 / 2, h₁⟩)
  have hG : Continuous G :=
    c'.isOpenEmbedding_toSpaceTime.continuous.comp (continuous_id.prodMk continuous_const)
  let O : Set c'.Carrier := G ⁻¹' range c.toSpaceTime
  have hO : IsOpen O := c.isOpen_range_toSpaceTime.preimage hG
  have hbO : b ∈ O := ⟨(q', ⟨-1 / 2, hq⟩), e₁.symm⟩
  have hWsp : IsOpen (c'.toSpaceTime '' (O ×ˢ univ)) :=
    c'.isOpenEmbedding_toSpaceTime.isOpenMap _ (hO.prod isOpen_univ)
  have hPW : P b ∈ c'.toSpaceTime '' (O ×ˢ univ) := by
    rw [hPb]
    exact ⟨(b, ⟨-5 / 8, h₂⟩), ⟨hbO, mem_univ _⟩, rfl⟩
  have hev : ∀ᶠ b' in 𝓝 b, P b' ∈ c'.toSpaceTime '' (O ×ˢ univ) :=
    hPc.continuousAt.preimage_mem_nhds (hWsp.mem_nhds hPW)
  subst hxe
  refine mem_windowSlicePointsGen_of_eventually_survival hIo hIn hcompat hJI ?_
  rw [← (c'.isOpenEmbedding_toSliceManifold ho hn).map_nhds_eq b, eventually_map]
  filter_upwards [hev] with b' hb'
  intro t ht
  obtain ⟨⟨b₀, τ₀⟩, ⟨hb₀O, -⟩, hb₀⟩ := hb'
  have hτ₀ : (τ₀ : ℝ) = -5 / 8 := by
    have h := congrArg (fun z : R.flow.SpaceTime => (z.time : ℝ)) hb₀
    simpa [hPdef, windowLevelProjGen, pastSliceActionPointGen] using h
  obtain rfl : τ₀ = ⟨-5 / 8, h₂⟩ := Subtype.ext hτ₀
  obtain ⟨⟨q₀', σ⟩, hσ⟩ := hb₀O
  have hσ' : (σ : ℝ) = -1 / 2 := by
    have h := congrArg (fun z : R.flow.SpaceTime => (z.time : ℝ)) hσ
    simpa [G] using h
  obtain rfl : σ = ⟨-1 / 2, hq⟩ := Subtype.ext hσ'
  have e₀ : c'.toSpaceTime (b₀, ⟨-1 / 2, h₁⟩) = c.toSpaceTime (q₀', ⟨-1 / 2, hq⟩) := hσ.symm
  -- `u'` vanishes at `P b'`, hence `q₀'` is a level point
  have hz'm : c'.toSpaceTime (b', ⟨-5 / 8, h₂⟩) ∈ pastRegularPart R.flow :=
    regularChart_mem_pastRegularPart c' h₂ ho (by norm_num) b'
  have huP : ∀ a, u' a (P b') = 0 := by
    intro a
    have hsh := hS.shift _ hz'm (-windowVecGen u' (c'.toSpaceTime (b', ⟨-5 / 8, h₂⟩))) a
    rw [hPdef, windowLevelProjGen, hsh]
    simp [windowVecGen]
  have hy0 : ∀ a, yinf a q₀' = 0 := fun a => by
    rw [← hlink q₀' c' b₀ (-5 / 8) h₂ h₁ hw58 hIcc e₀ a, hb₀, huP a]
  -- a chart over `[t', -1/2]` through the level point `q₀'`
  have ht'w : (t - 3 / 4) / 2 ∈ Ioo (-3 / 4 : ℝ) (-1 / 4) :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨ct, qt, k₁, -, kU, ke⟩ := hsurv q₀' hy0 _ ht'w
  rw [uIcc_of_le (by linarith [ht.2])] at kU
  have i₁ : (-1 / 2 : ℝ) ∈ interior ct.times :=
    WindowFiberLinkMapProof.mem_interior_of_toSpaceTime_eq ct c qt q₀' k₁ hq ke hint
  have hIoo : Ioo ((t - 3 / 4) / 2) (-1 / 2) ⊆ interior ct.times := by
    rw [← interior_Icc]
    exact interior_mono kU
  have h58 : (-5 / 8 : ℝ) ∈ Ioo ((t - 3 / 4) / 2) (-1 / 2) :=
    ⟨by linarith [ht.2], by norm_num⟩
  have iI : Icc (-5 / 8 : ℝ) (-1 / 2) ⊆ interior ct.times :=
    ct.ordConnected_times.interior.out (hIoo h58) i₁
  have hw := WindowFiberLinkMapProof.toSpaceTime_eq_of_eq hTI ct c' qt b₀ iI hI hr
    (ke.trans e₀.symm) hl
  -- the translated chart through `c'(b', -5/8)`
  obtain ⟨cv, f, hcvt, hcvp, -⟩ := hS.chart ct (windowVecGen u' (c'.toSpaceTime (b', ⟨-5 / 8, h₂⟩)))
  have hopen : Ioo ((t - 3 / 4) / 2) (-1 / 2) ⊆ ct.openTimes := fun r hr =>
    ⟨interior_subset (hIoo hr), mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 (hIoo hr))⟩
  have hIoo' : Ioo ((t - 3 / 4) / 2) (-1 / 2) ⊆ interior cv.times := by
    rw [← isOpen_Ioo.interior_eq]
    exact interior_mono fun r hr => hcvt ⟨hopen hr, hr.2⟩
  have hcvo : ∀ r ∈ Ioo ((t - 3 / 4) / 2) (-1 / 2), r ∈ cv.openTimes := fun r hr =>
    ⟨interior_subset (hIoo' hr),
      mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 (hIoo' hr))⟩
  obtain ⟨_, hcv⟩ := hcvp qt ⟨-5 / 8, interior_subset (iI hl)⟩ (hopen h58) (by norm_num)
  refine regularChart_mem_survivalTimes hIo hIn hcompat cv (f qt) (hcvo _ h58)
    (hcvo t ⟨by linarith [ht.1], ht.2⟩) _ (hcv.trans ?_)
  rw [hw, hb₀]
  exact pastSliceActionPointGen_neg_cancel hS hz'm _

/-! ## Unconditional consequences (the time link is proved, J411) -/

/-- **(LC-b) holds for every `n`**: `centredWindowSliceLimitClosedGen_of_timeLink` over the proved
time link `centredWindowTimeLinkGen` (J411). -/
theorem centredWindowSliceLimitClosedGen (n : ℕ) :
    CentredWindowSliceLimitClosedStatementGen.{u} E n :=
  centredWindowSliceLimitClosedGen_of_timeLink (centredWindowTimeLinkGen n)

/-- **(M′-1) holds for every `n`**: `centredWindowLevelLinkClosedGen_of_sliceClosed` (J401) over
(LC-b). -/
theorem centredWindowLevelLinkClosedGen (n : ℕ) :
    CentredWindowLevelLinkClosedStatementGen.{u} E n :=
  centredWindowLevelLinkClosedGen_of_sliceClosed (centredWindowSliceLimitClosedGen n)

/-- **(M′-Gen) holds for every `n`**: `centredWindowLevelComponentMeetGen_of_closed` (J390) over
(M′-1). -/
theorem centredWindowLevelComponentMeetGen (n : ℕ) :
    CentredWindowLevelComponentMeetStatementGen.{u} E n :=
  centredWindowLevelComponentMeetGen_of_closed (centredWindowLevelLinkClosedGen n)

end RicciFlow.Bamler.Structure
