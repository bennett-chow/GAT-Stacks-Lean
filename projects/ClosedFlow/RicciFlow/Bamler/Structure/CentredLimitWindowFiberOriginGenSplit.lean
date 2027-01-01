/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitFlatTranslationSliceGenSplit

/-! # Child (α3a′-Gen) in dimension `n`: the fiber of `S` and the level set of `yinf`, split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7131 and 7140–7143. Target: `CentredLimitWindowFiberOriginStatementGen' E n`
(`CentredLimitFlatTranslationSliceGenSplit.lean`, job J82), the dimension-`n` form of (α3a′).

## The `n = 4` model

`centredLimitWindowFiberOrigin_of_children'` (`CentredLimitWindowFiberOriginProof.lean:68`)
closes (α3a′) over (κ1) `CentredLimitWindowFiberConstancyStatement` (open, S1 leaf 17), (κ3)
`CentredLimitWindowFiberClosedStatement` (proved over (κ1) by
`centredLimitWindowFiberClosed_of_constancy`, `CentredLimitWindowFiberStepLocalChildren.lean:263`)
and (κ4) `CentredLimitWindowLevelSurvivalStatement` (open, over A-closed: G1, AC-T proved, AC-L
leaves 13–16), with (κ2) proved (`centredLimitWindowFiberOpen`). The assembly
(`centredLimitWindowFiberOrigin_of_children`, `CentredLimitWindowFiberOriginChildren.lean:404`)
is pure topology and uses `n = 4` only through the vocabulary (`SliceManifold … 4`, `Fin 2`).

## This file

* `windowFiberLinkedSetGen`: the linked fiber points `Λ` in dimension `n` with `k` coordinates.
* (κ2-Gen) proved: `windowFiberLinkedSetGen_eventually` (port of `centredLimitWindowFiberOpen`,
  chart topology only, no binders of (α3a′) needed).
* Children, each with the binders of (α3a′-Gen) verbatim, only the conclusion changes:
  (κ1-Gen) `CentredLimitWindowFiberConstancyStatementGen`,
  (κ3-Gen) `CentredLimitWindowFiberClosedStatementGen` (stated *given* the conclusion of (κ1-Gen)
  as a hypothesis, which is how the `n = 4` proof of (κ3) uses (κ1); so (κ3-Gen) is a pure port of
  the proved `n = 4` (κ3) tree and does not wait on (κ1-Gen)),
  (κ4-Gen) `CentredLimitWindowLevelSurvivalStatementGen`.
* `centredLimitWindowFiberOriginGen_of_children`: (α3a′-Gen) over (κ1-Gen), (κ3-Gen), (κ4-Gen).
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

/-- **The linked fiber points `Λ` in dimension `n`** (port of `windowFiberLinkedSet`): the points
`x` of the window component `S` with `ȳ(x) = 0` linked (`WindowFiberLinkGen`) to a point `q'` of
the connected component of `q` in `c`. -/
def windowFiberLinkedSetGen {I : Set ℝ} {F : MetricFlow.{u} I} {n k : ℕ} (c : F.RegularChart)
    (q : c.Carrier) (hq : (-1 / 2 : ℝ) ∈ c.times) (x₀ : SliceManifold F (-5 / 8) n)
    (yS : Fin k → windowSliceComponentGen F x₀ → ℝ) : Set (windowSliceComponentGen F x₀) :=
  {x | windowVecGen yS x = 0 ∧ ∃ q' : c.Carrier, q' ∈ connectedComponent q ∧
    WindowFiberLinkGen c hq q' (x : SliceManifold F (-5 / 8) n)}

/-- **(κ2-Gen), proved: the linked fiber points are open in the fiber** (port of
`centredLimitWindowFiberOpen`). If `x = c'(b, -5/8)` with `c'(b, -1/2) = c(q', -1/2)` and `q'`
in the component `U` of `q`, then `U' = {b₁ | c'(b₁, -1/2) ∈ c(U × times)}` is open, and every
point of `S` in the open set `c'(U' × times)` is linked through `c'` to a point of `U`. -/
theorem windowFiberLinkedSetGen_eventually {I : Set ℝ} {F : MetricFlow.{u} I} {n k : ℕ}
    (c : F.RegularChart) (q : c.Carrier) (hq : (-1 / 2 : ℝ) ∈ c.times)
    (x₀ : SliceManifold F (-5 / 8) n) (yS : Fin k → windowSliceComponentGen F x₀ → ℝ) :
    ∀ x ∈ windowFiberLinkedSetGen c q hq x₀ yS,
      ∀ᶠ x₁ in 𝓝 x, windowVecGen yS x₁ = 0 → x₁ ∈ windowFiberLinkedSetGen c q hq x₀ yS := by
  intro x hx
  obtain ⟨-, q', hq', c', b, h₁, h₂, hI, hb1, hb2⟩ := hx
  have : LocallyConnectedSpace c.Carrier :=
    ChartedSpace.locallyConnectedSpace (H := EuclideanSpace ℝ (Fin c.dim)) (M := c.Carrier)
  have hU : IsOpen (connectedComponent q) := isOpen_connectedComponent
  have hW : IsOpen (c.toSpaceTime '' (connectedComponent q ×ˢ univ)) :=
    c.isOpenEmbedding_toSpaceTime.isOpenMap _ (hU.prod isOpen_univ)
  have hf : Continuous fun b₁ : c'.Carrier => c'.toSpaceTime (b₁, ⟨-1 / 2, h₁⟩) :=
    c'.isOpenEmbedding_toSpaceTime.continuous.comp (continuous_id.prodMk continuous_const)
  have hU' : IsOpen ((fun b₁ : c'.Carrier => c'.toSpaceTime (b₁, ⟨-1 / 2, h₁⟩)) ⁻¹'
      (c.toSpaceTime '' (connectedComponent q ×ˢ univ))) := hW.preimage hf
  have hV : IsOpen (c'.toSpaceTime '' (((fun b₁ : c'.Carrier =>
      c'.toSpaceTime (b₁, ⟨-1 / 2, h₁⟩)) ⁻¹' (c.toSpaceTime '' (connectedComponent q ×ˢ univ)))
        ×ˢ univ)) :=
    c'.isOpenEmbedding_toSpaceTime.isOpenMap _ (hU'.prod isOpen_univ)
  have hg : Continuous fun x₁ : windowSliceComponentGen F x₀ =>
      ((((x₁ : SliceManifold F (-5 / 8) n) : F.regularPart)) : F.SpaceTime) :=
    continuous_subtype_val.comp (SliceManifold.continuous_val.comp continuous_subtype_val)
  have hxV : ((((x : SliceManifold F (-5 / 8) n) : F.regularPart)) :
      F.SpaceTime) ∈ c'.toSpaceTime '' (((fun b₁ : c'.Carrier =>
      c'.toSpaceTime (b₁, ⟨-1 / 2, h₁⟩)) ⁻¹' (c.toSpaceTime '' (connectedComponent q ×ˢ univ)))
        ×ˢ univ) :=
    ⟨(b, ⟨-5 / 8, h₂⟩), ⟨⟨(q', ⟨-1 / 2, hq⟩), ⟨hq', mem_univ _⟩, hb1.symm⟩, mem_univ _⟩, hb2⟩
  filter_upwards [hg.continuousAt.preimage_mem_nhds (hV.mem_nhds hxV)] with x₁ hx₁ hv₁
  obtain ⟨⟨b₁, s⟩, ⟨⟨⟨q₁, t⟩, ⟨hq₁, -⟩, ht⟩, -⟩, hs⟩ := hx₁
  have hs58 : (s : ℝ) = -5 / 8 :=
    (congrArg (fun z : F.SpaceTime => (z.time : ℝ)) hs).trans (SliceManifold.time_val _)
  have ht12 : (t : ℝ) = -1 / 2 :=
    congrArg (fun z : F.SpaceTime => (z.time : ℝ)) ht
  obtain rfl : s = ⟨-5 / 8, h₂⟩ := Subtype.ext hs58
  obtain rfl : t = ⟨-1 / 2, hq⟩ := Subtype.ext ht12
  exact ⟨hv₁, q₁, hq₁, c', b₁, h₁, h₂, hI, ht.symm, hs⟩

/-! ## The three open children -/

/-- **Child (κ1-Gen): time constancy along links** (Bamler III lines 7127–7131, 7140–7143;
`Lem_conv_P_star`, `Thm_limit_from_strong_splitting`; Bamler II Theorems 9.24, 9.31(c)). The
binders of (α3a′-Gen). If `x ∈ S` is linked (`WindowFiberLinkGen`) to `q' ∈ c` then
`ȳ_a(x) = yinf_a(q')` for every `a : Fin (n - 2)`.

*Why true.* The rows' normalized coordinates converge locally smoothly on `ℛ` to `y∞`, a solution
of the heat equation with `∇²y∞ = 0` on `ℛ_{(-∞,-1/2)}`, so `∂ₜ y∞ = Δ y∞ = 0` along the
worldline of the link chart over `[-5/8, -1/2]`. The reach of `Lc` along `κ ∘ κ'` identifies
`ȳ(x)` with `y∞(x)` and `htie` identifies `yinf(q')` with `y∞(c(q', -1/2))`. No step uses `n = 4`
(the coordinate index only ranges over `Fin (n - 2)`).
*`n = 4` counterpart:* `CentredLimitWindowFiberConstancyStatement`
(`CentredLimitWindowFiberOriginChildren.lean:96`), OPEN: `_of_children`
(`CentredLimitWindowFiberConstancyChildren.lean:216`) over κ1a (proved) and κ1b, down to the single
open S1 leaf 17 `CentredLimitWindowLinkStepCaptureStatement`
(`CentredLimitWindowCylinderFloorCaptureProof.lean:115`, Bamler II Thm 9.24/9.31(c)).
*Paper check.* `n = 2` (`k = 0`): `a : Fin 0`, so the claim is vacuous (true). `n = 3`
(`k = 1`): one unit-gradient parallel coordinate `y∞` on `ℛ' × ℝ`, constant in time along
worldlines of the flat window. *Size.* Port of the `n = 4` κ1 tree (Gen form of leaf 17 and of
the proved κ1a/κ1b-1/κ1b-2 chain); split first. -/
def CentredLimitWindowFiberConstancyStatementGen (E : Type uE) [NormedAddCommGroup E]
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
    ∀ Φ : windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t) ×
        EuclideanSpace ℝ (Fin (n - 2)) →
        windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t),
      Continuous Φ → (∀ x, Φ (x, 0) = x) → (∀ x v w, Φ (Φ (x, v), w) = Φ (x, v + w)) →
      (∀ x v, windowVecGen yS (Φ (x, v)) = windowVecGen yS x + v) →
    ∀ (x : windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))
      (q' : c.Carrier), WindowFiberLinkGen c hq q' (x : SliceManifold R.flow (-5 / 8) n) →
        ∀ a, yS a x = yinf a q'

/-- **Child (κ3-Gen): the linked fiber points are closed in the fiber, given time constancy**
(Bamler III lines 7131, 7140–7143). The binders of (α3a′-Gen), and the conclusion of (κ1-Gen) as
a hypothesis `hcon`. A fiber point of `S` in the closure of `Λ` lies in `Λ`.

*Why true.* For `xₖ ∈ Λ`, `xₖ → x`, the linked `qₖ` are level points (`hcon`) and
`d_c`-bounded from `q`: the time flow over `[-5/8, -1/2]` is an isometry (`Rm = 0` before `-1/2`,
`hRm`, so `Ric = 0` and the metric is constant in the link charts), so by `hfib` a subsequence
converges to a level point `q'` in the component of `q`; `hsurv` at `t = -11/16` gives a chart
through `c(q', -1/2)` over `[-11/16, -1/2]` containing the worldlines of the `qₖ` for large `k`, so
`x` is its point at `-5/8`, linked to `q'`. No step uses `n = 4`. *`n = 4` counterpart:*
`CentredLimitWindowFiberClosedStatement` (`CentredLimitWindowFiberOriginChildren.lean:248`),
PROVED over (κ1) by `centredLimitWindowFiberClosed_of_constancy`
(`CentredLimitWindowFiberStepLocalChildren.lean:263`), whose proof applies (κ1) only at the
binders of (κ3), i.e. uses exactly `hcon`; the tree (κ3a, κ3b-i `windowChartMetricConstancy`,
κ3b-ii) has no open leaves. *Paper check.* `n = 2` (`k = 0`): `ȳ ≡ 0` and `yinf` is empty, so the
fiber is `S` and the level set is all of `c`; `hfib` makes closed `c`-balls at `-1/2` compact and
the argument above shows the linked points are closed in `S` (a flat surface flow). `n = 3`
(`k = 1`): the same with the fiber `ℛ'⁰_{-5/8} × {0}`. *Size.* Port of the proved `n = 4` tree
(`CentredLimitWindowFiberClosedProof.lean` 371, `…FiberStepChildren.lean` 239,
`…FiberStepLocalChildren.lean` 265 lines; `SliceManifold … 4 ↦ n`, `Fin 2 ↦ Fin (n - 2)`), one
port job per file. -/
def CentredLimitWindowFiberClosedStatementGen (E : Type uE) [NormedAddCommGroup E]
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
    ∀ Φ : windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t) ×
        EuclideanSpace ℝ (Fin (n - 2)) →
        windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t),
      Continuous Φ → (∀ x, Φ (x, 0) = x) → (∀ x v w, Φ (Φ (x, v), w) = Φ (x, v + w)) →
      (∀ x v, windowVecGen yS (Φ (x, v)) = windowVecGen yS x + v) →
    (∀ (x : windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))
      (q' : c.Carrier), WindowFiberLinkGen c hq q' (x : SliceManifold R.flow (-5 / 8) n) →
        ∀ a, yS a x = yinf a q') →
    ∀ x : windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t),
      windowVecGen yS x = 0 →
      x ∈ closure (windowFiberLinkedSetGen c q hq (windowCentrePointGen c₀ q₀ hc₀d hc₀t) yS) →
      x ∈ windowFiberLinkedSetGen c q hq (windowCentrePointGen c₀ q₀ hc₀d hc₀t) yS

/-- **Child (κ4-Gen): the survival step** (Bamler III lines 7131, 7137–7143). The binders of
(α3a′-Gen). A level point `q'` of `yinf` in the component of `q`, in the closure of the linked
level points, has its worldline point at `-5/8` in `S`, linked to `q'`.

*Why true.* By `Thm_limit_from_strong_splitting` and `Prop_eps_reg_codim_2` (line 7131),
`ℛ_{(-∞,-1/2)} ≅ ℛ' × ℝ^{n-2}`, so the singular set near the window is `ℝ^{n-2}`-invariant of
codimension `≥ 4` in the `n`-dimensional limit, hence empty there; with `Rm = 0` (`hRm`) the level
component `Σ⁰` is complete (`hfib`) and flows isometrically (`hsurv`) to complete slices
`ℛ'⁰_t × ℝ^{n-2}` for every `t` in the window (lines 7140–7143). So the component of
`ℛ_{(-3/4,-1/2)}` through the worldline of `x∞` is a constant flat flow, all its points are
window points, and the worldline of `q'` (which meets it through `c` near `-1/2`) has its point at
`-5/8` in `S`, linked to `q'` by the `hsurv` chart at `t = -5/8`. No step uses `n = 4`.
*`n = 4` counterpart:* `CentredLimitWindowLevelSurvivalStatement`
(`CentredLimitWindowFiberOriginChildren.lean:328`), OPEN: `_of_children`
(`CentredLimitWindowLevelSurvivalChildren.lean:223`) over κ4b (proved) and κ4a ⇐ κ4a-i ⇐ (A) ⇐
A-closed `centredLimitWindowComponentClosed_of_spacetimeSplitting`
(`CentredLimitWindowComponentClosedSplitting.lean:176`) over G1 (the splitting node, S1 leaves
1–12), AC-T (proved, `centredWindowSurvivorTranslate`) and G3 AC-L (S1 leaves 13–16). The Gen
port takes G1 as `CentredLimitSpacetimeSplittingStatementGen` (J92) and needs Gen ports of AC-T
and AC-L. *Paper check.* `n = 2` (`k = 0`): `yinf` is empty, the level set is all of `c`, and
the limit is smooth near the window (codim-4 singular set in dimension 2 is empty), so the claim
is that a point of the component of `q` in the closure of linked points flows back to `S`: the
flat window component is a constant flow (lines 7142–7145 with `ℛ' = ℛ`). `n = 3` (`k = 1`):
`ℛ'⁰ × ℝ`, again smooth near the window. *Size.* Split next along the `n = 4` chain
(κ4a, κ4b port, κ4a-i, (A), A-closed over G1-Gen, AC-T-Gen, AC-L-Gen). -/
def CentredLimitWindowLevelSurvivalStatementGen (E : Type uE) [NormedAddCommGroup E]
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
    ∀ Φ : windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t) ×
        EuclideanSpace ℝ (Fin (n - 2)) →
        windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t),
      Continuous Φ → (∀ x, Φ (x, 0) = x) → (∀ x v w, Φ (Φ (x, v), w) = Φ (x, v + w)) →
      (∀ x v, windowVecGen yS (Φ (x, v)) = windowVecGen yS x + v) →
    ∀ q' : c.Carrier, q' ∈ connectedComponent q → (∀ a, yinf a q' = 0) →
      q' ∈ closure {q'' : c.Carrier | ∃ x : windowSliceComponentGen R.flow
        (windowCentrePointGen c₀ q₀ hc₀d hc₀t), windowVecGen yS x = 0 ∧
          WindowFiberLinkGen c hq q'' (x : SliceManifold R.flow (-5 / 8) n)} →
      ∃ x : windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t),
        WindowFiberLinkGen c hq q' (x : SliceManifold R.flow (-5 / 8) n)

/-! ## The assembly -/

/-- **(α3a′-Gen) over (κ1-Gen), (κ3-Gen), (κ4-Gen)**, with (κ2-Gen) proved
(`windowFiberLinkedSetGen_eventually`); port of `centredLimitWindowFiberOrigin_of_children`. The
base point `x₀ = c₀(q₀, -5/8)` is linked to `q` through `c₀`, so it lies in `Λ` by (κ1-Gen). The
fiber `{ȳ = 0}` is the image of the connected `S` under `x ↦ Φ(x, -ȳ(x))`; `Λ` is clopen in it by
(κ2-Gen), (κ3-Gen), hence the whole fiber, and (κ1-Gen) gives `yinf = 0` at the linked points. The
closure clause is (κ4-Gen) with (κ1-Gen). -/
theorem centredLimitWindowFiberOriginGen_of_children {n : ℕ}
    (h1 : CentredLimitWindowFiberConstancyStatementGen.{u} E n)
    (h3 : CentredLimitWindowFiberClosedStatementGen.{u} E n)
    (h4 : CentredLimitWindowLevelSurvivalStatementGen.{u} E n) :
    CentredLimitWindowFiberOriginStatementGen'.{u} E n := by
  intro _ hP161 hdim hn2 _ A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr
    hhe Φ hΦ hΦ0 hadd hshift
  have hcon := h1 hP161 hdim hn2 A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀
    hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS
    hcl hgr hhe Φ hΦ hΦ0 hadd hshift
  have hclosed := h3 hP161 hdim hn2 A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀
    hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS
    hcl hgr hhe Φ hΦ hΦ0 hadd hshift hcon
  have hsurv' := h4 hP161 hdim hn2 A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀
    hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS
    hcl hgr hhe Φ hΦ hΦ0 hadd hshift
  have hopen := windowFiberLinkedSetGen_eventually c q hq (windowCentrePointGen c₀ q₀ hc₀d hc₀t) yS
  -- a linked point with `yinf = 0` has `ȳ = 0`
  have hvec : ∀ (x : windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))
      (q' : c.Carrier), (∀ a, yinf a q' = 0) →
      WindowFiberLinkGen c hq q' (x : SliceManifold R.flow (-5 / 8) n) →
      windowVecGen yS x = 0 := by
    intro x q' hq' hl
    ext a
    simp [windowVecGen, hcon x q' hl a, hq' a]
  -- the base point lies in `Λ`
  have h58 : (-5 / 8 : ℝ) ∈ c₀.times := hc₀t ⟨by norm_num, by norm_num⟩
  have hI : uIcc (-5 / 8 : ℝ) (-1 / 2) ⊆ c₀.times := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    exact hc₀t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let x₀ : windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t) :=
    ⟨windowCentrePointGen c₀ q₀ hc₀d hc₀t, windowCentrePointGen_mem c₀ q₀ hc₀d hc₀t⟩
  have hl₀ : WindowFiberLinkGen c hq q (x₀ : SliceManifold R.flow (-5 / 8) n) :=
    ⟨c₀, q₀, hq₀, h58, hI, hx.symm, rfl⟩
  have hx₀ : x₀ ∈ windowFiberLinkedSetGen c q hq (windowCentrePointGen c₀ q₀ hc₀d hc₀t) yS :=
    ⟨hvec x₀ q hzero hl₀, q, mem_connectedComponent, hl₀⟩
  -- the fiber is preconnected
  have hvc : Continuous (windowVecGen yS) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => (hcl.1 a).continuous)
  have : PreconnectedSpace
      (windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t)) :=
    Subtype.preconnectedSpace isPreconnected_connectedComponentIn
  have hfibre : {x | windowVecGen yS x = 0} =
      range (fun x => Φ (x, -windowVecGen yS x)) := by
    ext x
    refine ⟨fun hx0 => ⟨x, ?_⟩, ?_⟩
    · simp only [mem_ofPred_eq] at hx0
      simp only [hx0, neg_zero, hΦ0]
    · rintro ⟨x', rfl⟩
      simp only [mem_ofPred_eq, hshift, add_neg_cancel]
  have hpc : IsPreconnected {x | windowVecGen yS x = 0} := by
    rw [hfibre]
    exact isPreconnected_range (hΦ.comp (continuous_id.prodMk hvc.neg))
  have := Subtype.preconnectedSpace hpc
  -- `Λ` is clopen in the fiber
  let T : Set {x | windowVecGen yS x = 0} :=
    {x | (x : windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t)) ∈
      windowFiberLinkedSetGen c q hq (windowCentrePointGen c₀ q₀ hc₀d hc₀t) yS}
  have hTo : IsOpen T := by
    refine isOpen_iff_mem_nhds.2 fun x hxT => ?_
    exact Filter.mem_of_superset
      (continuous_subtype_val.continuousAt.preimage_mem_nhds (hopen x hxT))
      fun x' hx' => hx' x'.2
  have hTc : IsClosed T := by
    refine closure_subset_iff_isClosed.1 fun x hxT => ?_
    exact hclosed x x.2 (map_mem_closure continuous_subtype_val hxT fun _ h => h)
  have hTu : T = univ := by
    rcases isClopen_iff.1 ⟨hTc, hTo⟩ with hT | hT
    · exact absurd (hT ▸ (show (⟨x₀, hx₀.1⟩ : {x | windowVecGen yS x = 0}) ∈ T from hx₀))
        (notMem_empty _)
    · exact hT
  refine ⟨fun x hx0 => ?_, fun q' hq' hz' hcl' => ?_⟩
  · have hxT : (⟨x, hx0⟩ : {x | windowVecGen yS x = 0}) ∈ T := hTu ▸ mem_univ _
    obtain ⟨-, q', hq', hl⟩ := hxT
    refine ⟨q', hq', fun a => ?_, hl⟩
    rw [← hcon x q' hl a]
    simpa [windowVecGen] using congrArg (fun v : EuclideanSpace ℝ (Fin (n - 2)) => v a) hx0
  · obtain ⟨x, hl⟩ := hsurv' q' hq' hz' hcl'
    exact ⟨x, hvec x q' hz' hl, hl⟩

end RicciFlow.Bamler.Structure
