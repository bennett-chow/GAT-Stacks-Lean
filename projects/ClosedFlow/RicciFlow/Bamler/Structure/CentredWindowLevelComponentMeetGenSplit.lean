/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredWindowLevelFlowOutMeetGenSplit
import RicciFlow.Bamler.Structure.WindowFiberLinkMapGenPort

/-! # Child (M′-Gen) of (M-Gen): split over link closedness, link openness, link connectivity

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7140–7144. Target: (M′-Gen) `CentredWindowLevelComponentMeetStatementGen`
(`CentredWindowLevelFlowOutMeetGenSplit.lean`, J377), job J390. Lean times are the paper's
halved: window `(-3/4, -1/2)`.

## The split

Write `T = windowLinkedSetGen c hq n` for the points `q'` of the carrier of `c` whose point at
`-1/2` is linked by one regular chart over `[-5/8, -1/2]` (`WindowFiberLinkGen`) to a WINDOW point
of the slice `-5/8` (one chart over `(-3/4, -1/2)`, `windowSlicePointsGen`).

* (M′-1) `CentredWindowLevelLinkClosedStatementGen`: `closure T ∩ Σ⁰ ⊆ T`. The geometric child,
  OPEN; equivalent to (M′-Gen) (`centredWindowLevelLinkClosedGen_of_meet`).
* (M′-2) `WindowLinkedSetOpenStatement`: `T` is open. Generic in the metric flow. PROVED
  (`windowLinkedSetOpen`).
* (M′-3) `WindowLinkedComponentStatement`: the window points linked to a preconnected subset of
  `T` lie in one component of the window points. Generic (worldline uniqueness). PROVED
  (`windowLinkedComponent`).

Glue `centredWindowLevelComponentMeetGen_of_children`, PROVED: `q ∈ T` (the chart `c₀` over
`(-3/2, 0)` links `q` to the centre point), `Σ⁰` is preconnected, so (M′-1) + (M′-2) give
`Σ⁰ ⊆ T`; (M′-3) puts every linked window point into the component `S` of the centre. Hence
(M′-Gen) ⇐ (M′-1) (`centredWindowLevelComponentMeetGen_of_closed`).

## Why not "one chart from charts at every `t`" (the J377 hint)

The generic form "a worldline surviving at every `t` of an OPEN interval has one regular chart
over the whole interval" is not a general fact: the regular neighbourhoods of the worldline may
shrink as `t` tends to the open endpoint (no fixed carrier). The fixed spatial size is what the
flat complete flow-out supplies (line 7144), and it is used only in (M′-1), at a limit point of
`T` inside `Σ⁰`. Openness (M′-2) and connectivity (M′-3) need no geometry.

No `hLim`, `CanonicalSplittingRegularity`, curvature decay, `hstar`, B1, `NashRowOriginalRadius*`,
(A-Gen), (AC-L-Gen), (ii-b-Gen) or (M-Gen) is used.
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

/-! ## The window-linked set (generic) -/

section Generic

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- **The window-linked set** `T`: the points `q'` of the carrier of `c` linked at `-1/2`, by one
regular chart over `[-5/8, -1/2]`, to a window point of the slice `-5/8` in dimension `n`. -/
def windowLinkedSetGen (c : F.RegularChart) (hq : (-1 / 2 : ℝ) ∈ c.times) (n : ℕ) :
    Set c.Carrier :=
  {q' | ∃ x : SliceManifold F (-5 / 8) n,
    x ∈ windowSlicePointsGen F n ∧ WindowFiberLinkGen c hq q' x}

end Generic

/-- **Child (M′-2): the window-linked set is open** (generic in the metric flow). If `q'` is linked
by `c''` to the window point `x = c''(b, -5/8)` with window chart `c₃`, then for `q''` near `q'`
the point `c(q'', -1/2)` lies in the open range of `c''`, equal to `c''(b'', -1/2)` with `b''`
near `b` (`c''.toSpaceTime` is an open embedding), and `c''(b'', -5/8)` lies in the open range of
`c₃` at time `-5/8`, so it is a window point linked to `q''` by `c''`. *Size.* 60–80. -/
def WindowLinkedSetOpenStatement : Prop :=
  ∀ (I : Set ℝ) (F : MetricFlow.{u} I) (n : ℕ) (c : F.RegularChart)
    (hq : (-1 / 2 : ℝ) ∈ c.times), IsOpen (windowLinkedSetGen c hq n)

/-- **Child (M′-3): linked window points of a preconnected set share a window component**
(generic; Bamler II Claim 9.12.1 worldline uniqueness). With time-independent transitions and
`-1/2` interior to the times of `c`, a window point linked to a point of `T` is unique
(`WindowFiberLinkMapGenPort.link_uniqueGen`), and the link map `K → windowSlicePointsGen F n`
is continuous on `K ⊆ T` (same open-embedding argument as (M′-2), with
`regularChart_worldline_eq_of_eq` on `[-5/8, -1/2]` identifying the nearby linked points). The
image of the preconnected `K` is preconnected and lies in the window points. *Size.* 70–100. -/
def WindowLinkedComponentStatement : Prop :=
  ∀ (I : Set ℝ) (F : MetricFlow.{u} I), F.TransitionsTimeIndependent →
    ∀ (n : ℕ) (c : F.RegularChart) (hq : (-1 / 2 : ℝ) ∈ c.times),
      (-1 / 2 : ℝ) ∈ interior c.times →
      ∀ K : Set c.Carrier, K ⊆ windowLinkedSetGen c hq n → IsPreconnected K →
      ∀ q₁ ∈ K, ∀ q₂ ∈ K, ∀ x₁ x₂ : SliceManifold F (-5 / 8) n,
        x₁ ∈ windowSlicePointsGen F n → x₂ ∈ windowSlicePointsGen F n →
        WindowFiberLinkGen c hq q₁ x₁ → WindowFiberLinkGen c hq q₂ x₂ →
        x₂ ∈ connectedComponentIn (windowSlicePointsGen F n) x₁

/-- **Child (M′-1): a limit point of `T` in `Σ⁰` lies in `T`** (Bamler III lines 7141–7144).
Under the binders of (M′-Gen): if `q' ∈ Σ⁰` is in the closure of the window-linked set, then
`q'` is window-linked.

*TeX.* "every point of `Σ⁰_∞` survives within `ℛ` until any time of `(-3/2, -1/2)`" (line 7141);
"`Σ⁰_∞(t)` corresponds to `ℛ'⁰_t × {0}` … `ℛ'⁰` … corresponds to a constant flow" (7142–7144).
*Why true.* By line 7143 the component of `ℛ_{(-3/4,-1/2)}` meeting the worldline of `x_∞` is
a constant flat flow `N × (-3/4, -1/2)`, carried by ONE regular chart; the backward worldline of
every point of `Σ⁰` lies in it. The Lean gap is that one chart through the worldline of `q'`:
`hsurv` covers `[t, -1/2]` for each `t > -3/4` separately, and a window chart of a nearby
`q'' ∈ T` may thin out as `t → -3/4`. Uniform spatial size comes from flatness (`hRm`), time
independence of `y∞` and of the flat metric (`hS`), and completeness of `Σ⁰` (`hfib`). It is
not a generic fact about worldlines (regular neighbourhoods may shrink at an open endpoint).
Implied by (M′-Gen) (`centredWindowLevelLinkClosedGen_of_meet`), so with (M′-2), (M′-3) proved,
(M′-1) ⇔ (M′-Gen). `n = 2`: `Σ⁰ = comp(q)`. *Size.* 200–300. -/
def CentredWindowLevelLinkClosedStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], EpsRegCodimTwoDomainStatement.{u} E →
  Module.finrank ℝ E = n → 2 ≤ n →
  ∀ [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))]
    (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C →
    (∀ (c : R.flow.RegularChart) (t : ℝ), t ∈ c.times → t < -1 / 2 → c.dim = n →
      ∀ q, metricRm04At (c.metric t) q = 0) →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times) (hc₀d : c₀.dim = n) (hc₀t : Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times),
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun j => p (φ (κ j)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∀ κ' : ℕ → ℕ, StrictMono κ' → ∀ (c : R.flow.RegularChart) (q : c.Carrier)
      (hq : (-1 / 2 : ℝ) ∈ c.times) (yinf : Fin (n - 2) → c.Carrier → ℝ),
      c.dim = n → (-1 / 2 : ℝ) ∈ interior c.times →
      c.toSpaceTime (q, ⟨-1 / 2, hq⟩) = c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩) →
      (∀ a, ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (yinf a)) →
      (∀ [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim)))],
        (∀ a b q', (c.metric (-1 / 2)).inner q' (gradientFun (c.metric (-1 / 2)) (yinf a) q')
          (gradientFun (c.metric (-1 / 2)) (yinf b) q') = if a = b then 1 else 0) ∧
        ∀ a q', hessTensorAt (c.metric (-1 / 2)) (yinf a) q' = 0) →
      (∀ a, yinf a q = 0) →
      (∀ (q' : c.Carrier) (xs : ∀ j, (X (φ (κ (κ' j)))).data.M),
        CentredLimitPointsConverge C (κ ∘ κ') (fun _ => -1 / 2) xs
          (c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) →
        ∀ a, Tendsto (fun j => centredSplitCoordGen (B (φ (κ (κ' j)))) (y (φ (κ (κ' j))))
          (s (φ (κ (κ' j)))) (p (φ (κ (κ' j)))) a (xs j)) atTop (𝓝 (yinf a q'))) →
      (∀ r : ℝ, IsCompact ({q' | ∀ a, yinf a q' = 0} ∩
        closure (riemannianBallOf (c.metric (-1 / 2)) q r))) →
      (∀ q' : c.Carrier, (∀ a, yinf a q' = 0) → ∀ t ∈ Ioo (-3 / 4 : ℝ) (-1 / 4),
        ∃ (c' : R.flow.RegularChart) (q'' : c'.Carrier) (h₁ : (-1 / 2 : ℝ) ∈ c'.times),
          t ∈ c'.times ∧ uIcc t (-1 / 2) ⊆ c'.times ∧
          c'.toSpaceTime (q'', ⟨-1 / 2, h₁⟩) = c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) →
    ∀ (Lc : SliceConvergence (h.pastLimitRow Y hent) φ (-5 / 8)
        (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))),
      (∀ x : windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t),
        CentredLimitPointsConverge C (κ ∘ κ') (fun _ => -5 / 8)
          (fun j => Lc.chart ((κ ∘ κ') j) x)
          (((x : SliceManifold R.flow (-5 / 8) n) : R.flow.regularPart) : R.flow.SpaceTime)) →
    ∀ (ψ : ℕ → ℕ), StrictMono ψ →
    ∀ yS : Fin (n - 2) → windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t) →
        ℝ,
      Lc.CoordinateLimit (centredPoleCoordsGen B y s p) (κ ∘ κ' ∘ ψ) yS →
      (∀ a b x, (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t)).inner x
        (gradientFun (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))
          (yS a) x)
        (gradientFun (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))
          (yS b) x) = if a = b then 1 else 0) →
      (∀ a x, hessTensorAt (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))
        (yS a) x = 0) →
    ∀ ξ : ℕ → ℕ, StrictMono ξ → ∀ (u' : Fin (n - 2) → R.flow.SpaceTime → ℝ)
      (Ψ : ∀ t, EuclideanSpace ℝ (Fin (n - 2)) → R.flow.Slice t → R.flow.Slice t),
      (∀ x ∈ pastRegularPart R.flow,
        CentredLimitPointTieAtGen C ((κ ∘ κ' ∘ ψ) ∘ ξ) (x.time : ℝ) (fun a => u' a x) x) →
      IsPastSpacetimeSplittingGen R.flow u' Ψ →
    ∀ q' : c.Carrier, q' ∈ windowLevelComponentGen c q yinf →
      q' ∈ closure (windowLinkedSetGen c hq n) → q' ∈ windowLinkedSetGen c hq n

/-! ## The glue, proved -/

/-- **(M′-Gen) over (M′-1), (M′-2) and (M′-3).** The chart `c₀` over `(-3/2, 0)` links `q` to the
centre point; `Σ⁰` is preconnected, so `Σ⁰ ⊆ T` by (M′-1) and (M′-2); (M′-3) puts the window point
linked to `q' ∈ Σ⁰` into the component `S` of the centre point. -/
theorem centredWindowLevelComponentMeetGen_of_children {n : ℕ}
    (h1 : CentredWindowLevelLinkClosedStatementGen.{u} E n)
    (h2 : WindowLinkedSetOpenStatement.{u}) (h3 : WindowLinkedComponentStatement.{u}) :
    CentredWindowLevelComponentMeetStatementGen.{u} E n := by
  intro _ hP161 hdim h2n _ A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr
    hhe ξ hξ u' Ψ htie' hS q' hq'
  have hTI : R.flow.TransitionsTimeIndependent :=
    (hlim.2.2.2.1 (Iic 0) Subset.rfl).concentrated.transitionsTimeIndependent
  have h58 : (-5 / 8 : ℝ) ∈ c₀.times := hc₀t ⟨by norm_num, by norm_num⟩
  have hcen : WindowFiberLinkGen c hq q (windowCentrePointGen c₀ q₀ hc₀d hc₀t) := by
    refine ⟨c₀, q₀, hq₀, h58, fun t ht => hc₀t ?_, hx.symm, rfl⟩
    rw [uIcc_of_le (by norm_num)] at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcenW : windowCentrePointGen c₀ q₀ hc₀d hc₀t ∈ windowSlicePointsGen R.flow n :=
    windowSliceComponentGen_subset _ _ (windowCentrePointGen_mem c₀ q₀ hc₀d hc₀t)
  have hqS0 : q ∈ windowLevelComponentGen c q yinf := mem_connectedComponentIn hzero
  have hsub : windowLevelComponentGen c q yinf ⊆ windowLinkedSetGen c hq n :=
    isPreconnected_connectedComponentIn.subset_of_closure_inter_subset (h2 _ R.flow n c hq)
      ⟨q, hqS0, _, hcenW, hcen⟩ fun q'' hq'' =>
        h1 hP161 hdim h2n A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
          κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr
          hhe ξ hξ u' Ψ htie' hS q'' hq''.2 hq''.1
  obtain ⟨x, hxW, hlink⟩ := hsub hq'
  have hmem := h3 _ R.flow hTI n c hq hint _ hsub isPreconnected_connectedComponentIn q hqS0 q'
    hq' _ x hcenW hxW hcen hlink
  exact ⟨⟨x, hmem⟩, hlink⟩

/-! ## The generic children (M′-2) and (M′-3), proved -/

section GenericProofs

open WindowFiberLinkMapProof WindowFiberLinkMapGenPort

/-- **(M′-2) proved: the window-linked set is open.** -/
theorem windowLinkedSetOpen : WindowLinkedSetOpenStatement.{u} := by
  intro I F n c hq
  rw [isOpen_iff_mem_nhds]
  rintro q' ⟨x, ⟨c₃, b₃, h₃, hJ, e₃⟩, c'', b, h₁, h₂, hU, e₁, e₂⟩
  have hn : c₃.dim = n := SliceManifold.dim_eq_of_toSpaceTime_eq x c₃ h₃ e₃
  have ht₃ := mem_openTimes_of_window c₃ hJ
  let G : c.Carrier → F.SpaceTime := fun y => c.toSpaceTime (y, ⟨-1 / 2, hq⟩)
  have hG : Continuous G :=
    c.isOpenEmbedding_toSpaceTime.continuous.comp (continuous_id.prodMk continuous_const)
  let W : Set c''.Carrier :=
    (fun b' => c''.toSpaceTime (b', ⟨-5 / 8, h₂⟩)) ⁻¹' range c₃.toSpaceTime
  have hW : IsOpen W := c₃.isOpen_range_toSpaceTime.preimage
    (c''.isOpenEmbedding_toSpaceTime.continuous.comp (continuous_id.prodMk continuous_const))
  have hO : IsOpen (c''.toSpaceTime '' (W ×ˢ univ)) :=
    c''.isOpenEmbedding_toSpaceTime.isOpenMap _ (hW.prod isOpen_univ)
  have hbW : b ∈ W := ⟨(b₃, ⟨-5 / 8, h₃⟩), e₃.trans e₂.symm⟩
  refine Filter.mem_of_superset (hG.continuousAt.preimage_mem_nhds
    (hO.mem_nhds ⟨(b, ⟨-1 / 2, h₁⟩), ⟨hbW, trivial⟩, e₁⟩)) ?_
  rintro q'' ⟨⟨b'', τ⟩, ⟨⟨⟨b₃', τ₃⟩, e₃'⟩, -⟩, e₁'⟩
  have hτ : τ = ⟨-1 / 2, h₁⟩ :=
    Subtype.ext (by simpa [G] using congrArg (fun z : F.SpaceTime => (z.time : ℝ)) e₁')
  have hτ₃ : τ₃ = ⟨-5 / 8, h₃⟩ :=
    Subtype.ext (by simpa using congrArg (fun z : F.SpaceTime => (z.time : ℝ)) e₃')
  subst hτ hτ₃
  exact ⟨c₃.toSliceManifold ht₃ hn b₃', ⟨c₃, b₃', h₃, hJ, rfl⟩, c'', b'', h₁, h₂, hU, e₁',
    e₃'.symm⟩

/-- **(M′-3) proved: linked window points of a preconnected set share a window component.** -/
theorem windowLinkedComponent : WindowLinkedComponentStatement.{u} := by
  intro I F hT n c hq hint K hK hKc q₁ hq₁ q₂ hq₂ x₁ x₂ hx₁ hx₂ hl₁ hl₂
  classical
  have hl : (-5 / 8 : ℝ) ∈ Icc (-5 / 8 : ℝ) (-1 / 2) := ⟨le_rfl, by norm_num⟩
  have hr : (-1 / 2 : ℝ) ∈ Icc (-5 / 8 : ℝ) (-1 / 2) := ⟨by norm_num, le_rfl⟩
  let L : c.Carrier → SliceManifold F (-5 / 8) n := fun q'' =>
    if h : q'' ∈ windowLinkedSetGen c hq n then h.choose else x₁
  have hL : ∀ q'' (h : q'' ∈ windowLinkedSetGen c hq n),
      L q'' ∈ windowSlicePointsGen F n ∧ WindowFiberLinkGen c hq q'' (L q'') := by
    intro q'' h
    have h' : L q'' = h.choose := dite_eq_left h
    rw [h']
    exact h.choose_spec
  have huniq : ∀ (q'' : c.Carrier) (z z' : SliceManifold F (-5 / 8) n),
      z ∈ windowSlicePointsGen F n → z' ∈ windowSlicePointsGen F n →
      WindowFiberLinkGen c hq q'' z → WindowFiberLinkGen c hq q'' z' → z = z' := by
    rintro q'' z z' hz hz' ⟨c₁, b₁, k₁, l₁, -, e₁, f₁⟩ ⟨c₂, b₂, k₂, l₂, -, e₂, f₂⟩
    have i₁ := Icc_subset_interior_of_linkGen hint hz c₁ b₁ k₁ l₁ e₁ f₁
    have i₂ := Icc_subset_interior_of_linkGen hint hz' c₂ b₂ k₂ l₂ e₂ f₂
    have h := toSpaceTime_eq_of_eq hT c₁ c₂ b₁ b₂ i₁ i₂ hr (e₁.trans e₂.symm) hl
    exact SliceManifold.ext (Subtype.ext (f₁.symm.trans (h.trans f₂)))
  have hcont : ContinuousOn L (windowLinkedSetGen c hq n) := by
    intro q' hq'
    obtain ⟨hW', c'', b, h₁, h₂, -, e₁, e₂⟩ := hL q' hq'
    have i'' := Icc_subset_interior_of_linkGen hint hW' c'' b h₁ h₂ e₁ e₂
    have ht'' : (-5 / 8 : ℝ) ∈ c''.openTimes :=
      ⟨h₂, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 (i'' hl))⟩
    have hn'' : c''.dim = n := SliceManifold.dim_eq_of_toSpaceTime_eq _ c'' h₂ e₂
    let G : c.Carrier → F.SpaceTime := fun y => c.toSpaceTime (y, ⟨-1 / 2, hq⟩)
    have hG : Continuous G :=
      c.isOpenEmbedding_toSpaceTime.continuous.comp (continuous_id.prodMk continuous_const)
    have hz : G q' ∈ range c''.toSpaceTime := ⟨_, e₁⟩
    have : Nonempty (c''.Carrier × c''.times) := ⟨(b, ⟨-1 / 2, h₁⟩)⟩
    let e := c''.isOpenEmbedding_toSpaceTime.toOpenPartialHomeomorph c''.toSpaceTime
    let Φ : c.Carrier → SliceManifold F (-5 / 8) n := fun y =>
      c''.toSliceManifold ht'' hn'' (e.symm (G y)).1
    have he : G q' ∈ e.target := by
      rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
      exact hz
    have hΦ : ContinuousAt Φ q' :=
      (c''.continuous_toSliceManifold ht'' hn'').continuousAt.comp
        (continuous_fst.continuousAt.comp ((e.continuousAt_symm he).comp hG.continuousAt))
    have hN : G ⁻¹' range c''.toSpaceTime ∈ 𝓝 q' :=
      hG.continuousAt.preimage_mem_nhds (c''.isOpen_range_toSpaceTime.mem_nhds hz)
    have hev : L =ᶠ[𝓝[windowLinkedSetGen c hq n] q'] Φ := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hN] with y hy hyN
      have hrinv : c''.toSpaceTime (e.symm (G y)) = G y :=
        Topology.IsOpenEmbedding.toOpenPartialHomeomorph_right_inv _ _ hyN
      have ht : (e.symm (G y)).2 = ⟨-1 / 2, h₁⟩ :=
        Subtype.ext (by simpa [G] using congrArg (fun z : F.SpaceTime => (z.time : ℝ)) hrinv)
      have hPm : e.symm (G y) = ((e.symm (G y)).1, ⟨-1 / 2, h₁⟩) := Prod.ext rfl ht
      obtain ⟨hyW, cm, bm, k₁, k₂, -, f₁, f₂⟩ := hL y hy
      have iₘ := Icc_subset_interior_of_linkGen hint hyW cm bm k₁ k₂ f₁ f₂
      have heq : cm.toSpaceTime (bm, ⟨-1 / 2, k₁⟩) =
          c''.toSpaceTime ((e.symm (G y)).1, ⟨-1 / 2, h₁⟩) :=
        f₁.trans (hrinv.symm.trans (congrArg c''.toSpaceTime hPm))
      have h := toSpaceTime_eq_of_eq hT cm c'' bm (e.symm (G y)).1 iₘ i'' hr heq hl
      exact SliceManifold.ext (Subtype.ext (f₂.symm.trans h))
    exact hΦ.continuousWithinAt.congr_of_eventuallyEq hev (hev.self_of_nhdsWithin hq')
  have hx₁L : L q₁ = x₁ :=
    huniq q₁ _ _ (hL q₁ (hK hq₁)).1 hx₁ (hL q₁ (hK hq₁)).2 hl₁
  have hx₂L : L q₂ = x₂ :=
    huniq q₂ _ _ (hL q₂ (hK hq₂)).1 hx₂ (hL q₂ (hK hq₂)).2 hl₂
  have himg : IsPreconnected (L '' K) := hKc.image L (hcont.mono hK)
  have hsub : L '' K ⊆ windowSlicePointsGen F n := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hL y (hK hy)).1
  exact himg.subset_connectedComponentIn ⟨q₁, hq₁, hx₁L⟩ hsub ⟨q₂, hq₂, hx₂L⟩

end GenericProofs

/-- **(M′-Gen) over (M′-1) alone**: (M′-2) and (M′-3) are proved. -/
theorem centredWindowLevelComponentMeetGen_of_closed {n : ℕ}
    (h1 : CentredWindowLevelLinkClosedStatementGen.{u} E n) :
    CentredWindowLevelComponentMeetStatementGen.{u} E n :=
  centredWindowLevelComponentMeetGen_of_children h1 windowLinkedSetOpen windowLinkedComponent

/-- **(M′-Gen) ⇒ (M′-1)**: the window component `S` consists of window points, so (M′-1) is no
stronger than (M′-Gen). -/
theorem centredWindowLevelLinkClosedGen_of_meet {n : ℕ}
    (hM' : CentredWindowLevelComponentMeetStatementGen.{u} E n) :
    CentredWindowLevelLinkClosedStatementGen.{u} E n := by
  intro _ hP161 hdim h2n _ A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr
    hhe ξ hξ u' Ψ htie' hS q' hq' _
  obtain ⟨xS, hl⟩ := hM' hP161 hdim h2n A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀
    hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ
    yS hcl hgr hhe ξ hξ u' Ψ htie' hS q' hq'
  exact ⟨xS, windowSliceComponentGen_subset _ _ xS.2, hl⟩

end RicciFlow.Bamler.Structure
