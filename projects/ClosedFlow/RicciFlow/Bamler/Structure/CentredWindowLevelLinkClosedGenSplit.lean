/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredWindowLevelComponentMeetGenSplit

/-! # Child (M′-1) of (M′-Gen): split over the window slice closedness along `Σ⁰`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7140–7144. Target: (M′-1) `CentredWindowLevelLinkClosedStatementGen`
(`CentredWindowLevelComponentMeetGenSplit.lean`, J390), job J401. Lean times are the paper's
halved: window `(-3/4, -1/2)`; `W = windowSlicePointsGen R.flow n` (the window points of the slice
`-5/8`), `T = windowLinkedSetGen c hq n`.

## The split

Let `q* ∈ Σ⁰ ∩ closure T`. By `hsurv` at `t = -11/16` the worldline of `q*` is carried by one
chart `c*` over `[-11/16, -1/2]`, so `[-5/8, -1/2]` is interior to its times; let
`x* = c*(b*, -5/8)`, a point of the `n`-dimensional slice manifold. Then `q*` is linked to `x*`
by `c*`, and it remains to see `x* ∈ W`.

* (LC-a) `WindowLinkLimitSlicePointStatement`: `x* ∈ closure W`. Generic in the metric flow
  (time-independent transitions). PROVED (`windowLinkLimitSlicePoint`): near `q*`, every point
  of `T` is linked to the point of `c*` at `-5/8` above it (worldline uniqueness on
  `[-5/8, -1/2]`), which is a window point, and this point depends continuously on the point
  of `c` at `-1/2`.
* (LC-b) `CentredWindowSliceLimitClosedStatementGen`: `x* ∈ closure W → x* ∈ W` for the slice
  point `x*` on the worldline of a point of `Σ⁰`. The geometric child, OPEN. It is no stronger
  than (M′-Gen) (`centredWindowSliceLimitClosedGen_of_meet`), hence (LC-b) ⇔ (M′-1) ⇔ (M′-Gen).

Glue `centredWindowLevelLinkClosedGen_of_children`, PROVED: (M′-1) ⇐ (LC-a) + (LC-b), so
(M′-1) ⇐ (LC-b) (`centredWindowLevelLinkClosedGen_of_sliceClosed`).

## What (LC-b) still needs (line 7143–7144)

The source: the time-flow image `Σ⁰(t)` is `ℛ'⁰_t × {0}`, `ℛ'⁰` is a CONSTANT flow on a quotient
of `ℝ²`, so the component of `ℛ_{(-3/4,-1/2)}` meeting the worldline of `x_∞` is a constant
flow `N × (-3/4, -1/2)`. In Lean, (LC-b) asks for ONE regular chart over `(-3/4, -1/2)` through
`x*`. A window chart `c₃` of a window point `x''` near `x*` is static and flat (`hRm`, Ric = 0;
`windowChartMetricConstancyGen`); what is missing is a lower bound, uniform in `x''` near `x*`,
for the spatial size of the window charts (a `g_{-5/8}`-ball of fixed radius `r` about `x''` in
the image of `c₃` at `-5/8`); with it, `x* ∈ c₃(·, -5/8)` once `d(x'', x*) < r`. That bound
comes from the completeness of `Σ⁰` (`hfib`), the splitting `hS` (the `ℝ^{n-2}` factor) and the
static flat structure; it is not a generic fact (regular neighbourhoods may shrink as
`t → -3/4`).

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

/-- **Child (LC-a): the slice point above a limit point of `T` is a limit of window points**
(generic in the metric flow). If `q'` lies in the closure of the window-linked set and the chart
`c'` carries the worldline of `q'` over `[-5/8, -1/2]` (interior times), then its point `x` at
`-5/8` lies in the closure of the window points: for `q''` near `q'`, `c(q'', -1/2)` lies in the
open range of `c'`, and if `q'' ∈ T` its linked window point is the point of `c'` at `-5/8` on
the same worldline (`toSpaceTime_eq_of_eq`), which depends continuously on `q''`.
*Size.* 50–70. -/
def WindowLinkLimitSlicePointStatement : Prop :=
  ∀ (I : Set ℝ) (F : MetricFlow.{u} I), F.TransitionsTimeIndependent →
    ∀ (n : ℕ) (c : F.RegularChart) (hq : (-1 / 2 : ℝ) ∈ c.times),
      (-1 / 2 : ℝ) ∈ interior c.times →
      ∀ q' : c.Carrier, q' ∈ closure (windowLinkedSetGen c hq n) →
      ∀ (c' : F.RegularChart) (b : c'.Carrier) (h₁ : (-1 / 2 : ℝ) ∈ c'.times)
        (h₂ : (-5 / 8 : ℝ) ∈ c'.times), Icc (-5 / 8 : ℝ) (-1 / 2) ⊆ interior c'.times →
        c'.toSpaceTime (b, ⟨-1 / 2, h₁⟩) = c.toSpaceTime (q', ⟨-1 / 2, hq⟩) →
      ∀ x : SliceManifold F (-5 / 8) n,
        c'.toSpaceTime (b, ⟨-5 / 8, h₂⟩) = ((x : F.regularPart) : F.SpaceTime) →
        x ∈ closure (windowSlicePointsGen F n)

/-- **Child (LC-b): along `Σ⁰`, a limit of window points is a window point** (Bamler III lines
7141–7144). Under the binders of (M′-1): if `q' ∈ Σ⁰`, the chart `c'` carries the worldline of
`q'` over `[-5/8, -1/2]` (interior times) and its point `x` at `-5/8` is a limit of window
points, then `x` is a window point (one regular chart over `(-3/4, -1/2)` through `x`).

*TeX.* "every point of `Σ⁰_∞` survives within `ℛ` until any time of `(-3/2, -1/2)`" (7141);
"`Σ⁰_∞(t)` corresponds to `ℛ'⁰_t × {0}` … `ℛ'⁰` … corresponds to a constant flow on an isometric
quotient of `ℝ²`. Therefore, the component of `ℛ_{(-3/2,-1)}` that intersects the worldline of
`x_∞` corresponds to a constant flow on an isometric quotient `N = ℝⁿ/Γ`" (7142–7144).
*Why true.* `x` lies on the worldline of `q' ∈ Σ⁰`, so in the constant flat component
`N × (-3/4, -1/2)` of line 7144, which one chart carries. In Lean: window charts are static and
flat (`hRm`; `windowChartMetricConstancyGen`); the gap is a radius `r > 0` such that every window
point `x''` with `d_{-5/8}(x'', x) < r` has a window chart whose image at `-5/8` contains the
`r`-ball about `x''`, from the completeness of `Σ⁰` (`hfib`), the `ℝ^{n-2}` factor of `hS` and
the static flat metric. No stronger than (M′-Gen) (`centredWindowSliceLimitClosedGen_of_meet`).
*Size.* 200–300 (split next along: static flat window charts; uniform window radius near `x`;
capture of `x`). -/
def CentredWindowSliceLimitClosedStatementGen (E : Type uE) [NormedAddCommGroup E]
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
    ∀ (c' : R.flow.RegularChart) (b : c'.Carrier) (h₁ : (-1 / 2 : ℝ) ∈ c'.times)
      (h₂ : (-5 / 8 : ℝ) ∈ c'.times), Icc (-5 / 8 : ℝ) (-1 / 2) ⊆ interior c'.times →
      c'.toSpaceTime (b, ⟨-1 / 2, h₁⟩) = c.toSpaceTime (q', ⟨-1 / 2, hq⟩) →
    ∀ x : SliceManifold R.flow (-5 / 8) n,
      c'.toSpaceTime (b, ⟨-5 / 8, h₂⟩) = ((x : R.flow.regularPart) : R.flow.SpaceTime) →
      x ∈ closure (windowSlicePointsGen R.flow n) → x ∈ windowSlicePointsGen R.flow n

/-! ## (LC-a), proved -/

section GenericProof

open WindowFiberLinkMapProof WindowFiberLinkMapGenPort

/-- **(LC-a) proved.** -/
theorem windowLinkLimitSlicePoint : WindowLinkLimitSlicePointStatement.{u} := by
  intro I F hT n c hq hint q' hq' c' b h₁ h₂ hI e₁ x e₂
  have hl : (-5 / 8 : ℝ) ∈ Icc (-5 / 8 : ℝ) (-1 / 2) := ⟨le_rfl, by norm_num⟩
  have hr : (-1 / 2 : ℝ) ∈ Icc (-5 / 8 : ℝ) (-1 / 2) := ⟨by norm_num, le_rfl⟩
  have ht' : (-5 / 8 : ℝ) ∈ c'.openTimes :=
    ⟨h₂, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 (hI hl))⟩
  have hn : c'.dim = n := SliceManifold.dim_eq_of_toSpaceTime_eq x c' h₂ e₂
  let G : c.Carrier → F.SpaceTime := fun y => c.toSpaceTime (y, ⟨-1 / 2, hq⟩)
  have hG : Continuous G :=
    c.isOpenEmbedding_toSpaceTime.continuous.comp (continuous_id.prodMk continuous_const)
  have hz : G q' ∈ range c'.toSpaceTime := ⟨_, e₁⟩
  have : Nonempty (c'.Carrier × c'.times) := ⟨(b, ⟨-1 / 2, h₁⟩)⟩
  let e := c'.isOpenEmbedding_toSpaceTime.toOpenPartialHomeomorph c'.toSpaceTime
  let Φ : c.Carrier → SliceManifold F (-5 / 8) n := fun y =>
    c'.toSliceManifold ht' hn (e.symm (G y)).1
  have he : G q' ∈ e.target := by
    rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact hz
  have hΦ : ContinuousAt Φ q' :=
    (c'.continuous_toSliceManifold ht' hn).continuousAt.comp
      (continuous_fst.continuousAt.comp ((e.continuousAt_symm he).comp hG.continuousAt))
  have hrinv : ∀ y, G y ∈ range c'.toSpaceTime → c'.toSpaceTime (e.symm (G y)) = G y :=
    fun y hy => Topology.IsOpenEmbedding.toOpenPartialHomeomorph_right_inv _ _ hy
  have hΦq : Φ q' = x := by
    have hb : e.symm (G q') = (b, ⟨-1 / 2, h₁⟩) :=
      c'.injective_toSpaceTime ((hrinv q' hz).trans e₁.symm)
    refine SliceManifold.ext (Subtype.ext ?_)
    rw [← e₂]
    change c'.toSpaceTime ((e.symm (G q')).1, ⟨-5 / 8, h₂⟩) = _
    rw [hb]
  have hN : G ⁻¹' range c'.toSpaceTime ∈ 𝓝 q' :=
    hG.continuousAt.preimage_mem_nhds (c'.isOpen_range_toSpaceTime.mem_nhds hz)
  have hfreq : ∃ᶠ y in 𝓝 q', Φ y ∈ windowSlicePointsGen F n := by
    refine (mem_closure_iff_frequently.1 hq').mp (Filter.mem_of_superset hN ?_)
    rintro y hyN ⟨z, hzW, cm, bm, k₁, k₂, -, f₁, f₂⟩
    have hy := hrinv y hyN
    have ht : (e.symm (G y)).2 = ⟨-1 / 2, h₁⟩ :=
      Subtype.ext (by simpa [G] using congrArg (fun z : F.SpaceTime => (z.time : ℝ)) hy)
    have hPm : e.symm (G y) = ((e.symm (G y)).1, ⟨-1 / 2, h₁⟩) := Prod.ext rfl ht
    have iₘ := Icc_subset_interior_of_linkGen hint hzW cm bm k₁ k₂ f₁ f₂
    have heq : cm.toSpaceTime (bm, ⟨-1 / 2, k₁⟩) =
        c'.toSpaceTime ((e.symm (G y)).1, ⟨-1 / 2, h₁⟩) :=
      f₁.trans (hy.symm.trans (congrArg c'.toSpaceTime hPm))
    have h := toSpaceTime_eq_of_eq hT cm c' bm (e.symm (G y)).1 iₘ hI hr heq hl
    have hzΦ : z = Φ y := SliceManifold.ext (Subtype.ext (f₂.symm.trans h))
    exact hzΦ ▸ hzW
  rw [← hΦq]
  exact mem_closure_of_frequently_of_tendsto hfreq hΦ

end GenericProof

/-! ## The glue, proved -/

/-- **(M′-1) over (LC-a) and (LC-b).** `hsurv` at `-11/16` gives a chart `c*` through the
worldline of `q* ∈ Σ⁰` with `[-5/8, -1/2]` interior to its times; its point `x*` at `-5/8` is a
limit of window points by (LC-a) when `q* ∈ closure T`, hence a window point by (LC-b), and
`c*` links `q*` to `x*`. -/
theorem centredWindowLevelLinkClosedGen_of_children {n : ℕ}
    (ha : WindowLinkLimitSlicePointStatement.{u})
    (hb : CentredWindowSliceLimitClosedStatementGen.{u} E n) :
    CentredWindowLevelLinkClosedStatementGen.{u} E n := by
  intro _ hP161 hdim h2n _ A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr
    hhe ξ hξ u' Ψ htie' hS q' hq' hcT
  have hTI : R.flow.TransitionsTimeIndependent :=
    (hlim.2.2.2.1 (Iic 0) Subset.rfl).concentrated.transitionsTimeIndependent
  have hy0 : ∀ a, yinf a q' = 0 := (windowLevelComponentGen_subset c q yinf hq').2
  obtain ⟨c', b, h₁, ht, hU, e₁⟩ := hsurv q' hy0 (-11 / 16) ⟨by norm_num, by norm_num⟩
  rw [uIcc_of_le (by norm_num)] at hU
  have i₁ : (-1 / 2 : ℝ) ∈ interior c'.times :=
    WindowFiberLinkMapProof.mem_interior_of_toSpaceTime_eq c' c b q' h₁ hq e₁ hint
  have i₂ : (-5 / 8 : ℝ) ∈ interior c'.times :=
    interior_mono hU (by rw [interior_Icc]; exact ⟨by norm_num, by norm_num⟩)
  have hI : Icc (-5 / 8 : ℝ) (-1 / 2) ⊆ interior c'.times :=
    c'.ordConnected_times.interior.out i₂ i₁
  have h₂ : (-5 / 8 : ℝ) ∈ c'.times := interior_subset i₂
  have ht' : (-5 / 8 : ℝ) ∈ c'.openTimes :=
    ⟨h₂, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 i₂)⟩
  have hn : c'.dim = n :=
    (_root_.Bamler.MetricFlow.RegularChart.dim_eq_of_toSpaceTime_eq c' c h₁ hq e₁).trans hcd
  let x : SliceManifold R.flow (-5 / 8) n := c'.toSliceManifold ht' hn b
  have hxW : x ∈ windowSlicePointsGen R.flow n :=
    hb hP161 hdim h2n A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
      κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr
      hhe ξ hξ u' Ψ htie' hS q' hq' c' b h₁ h₂ hI e₁ x rfl
      (ha _ R.flow hTI n c hq hint q' hcT c' b h₁ h₂ hI e₁ x rfl)
  exact ⟨x, hxW, c', b, h₁, h₂, by rw [uIcc_of_le (by norm_num)]; exact hI.trans interior_subset,
    e₁, rfl⟩

/-- **(M′-1) over (LC-b) alone**: (LC-a) is proved. -/
theorem centredWindowLevelLinkClosedGen_of_sliceClosed {n : ℕ}
    (hb : CentredWindowSliceLimitClosedStatementGen.{u} E n) :
    CentredWindowLevelLinkClosedStatementGen.{u} E n :=
  centredWindowLevelLinkClosedGen_of_children windowLinkLimitSlicePoint hb

/-- **(M′-Gen) ⇒ (LC-b)**: (M′-Gen) links `q'` to a window point `xS`; worldline uniqueness on
`[-5/8, -1/2]` identifies `xS` with `x`. So (LC-b) is no stronger than (M′-Gen). -/
theorem centredWindowSliceLimitClosedGen_of_meet {n : ℕ}
    (hM' : CentredWindowLevelComponentMeetStatementGen.{u} E n) :
    CentredWindowSliceLimitClosedStatementGen.{u} E n := by
  intro _ hP161 hdim h2n _ A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr
    hhe ξ hξ u' Ψ htie' hS q' hq' c' b h₁ h₂ hI e₁ x e₂ _
  have hTI : R.flow.TransitionsTimeIndependent :=
    (hlim.2.2.2.1 (Iic 0) Subset.rfl).concentrated.transitionsTimeIndependent
  obtain ⟨xS, cm, bm, k₁, k₂, -, f₁, f₂⟩ := hM' hP161 hdim h2n A X y s p B δ D h Y hent φ R C
    hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie
    hfib hsurv Lc hreach ψ hψ yS hcl hgr hhe ξ hξ u' Ψ htie' hS q' hq'
  have hW : (xS : SliceManifold R.flow (-5 / 8) n) ∈ windowSlicePointsGen R.flow n :=
    windowSliceComponentGen_subset _ _ xS.2
  have hl : (-5 / 8 : ℝ) ∈ Icc (-5 / 8 : ℝ) (-1 / 2) := ⟨le_rfl, by norm_num⟩
  have hr : (-1 / 2 : ℝ) ∈ Icc (-5 / 8 : ℝ) (-1 / 2) := ⟨by norm_num, le_rfl⟩
  have iₘ := WindowFiberLinkMapGenPort.Icc_subset_interior_of_linkGen hint hW cm bm k₁ k₂ f₁ f₂
  have hst := WindowFiberLinkMapProof.toSpaceTime_eq_of_eq hTI c' cm b bm hI iₘ hr
    (e₁.trans f₁.symm) hl
  have hxS : x = xS := SliceManifold.ext (Subtype.ext (e₂.symm.trans (hst.trans f₂)))
  exact hxS ▸ hW

end RicciFlow.Bamler.Structure
