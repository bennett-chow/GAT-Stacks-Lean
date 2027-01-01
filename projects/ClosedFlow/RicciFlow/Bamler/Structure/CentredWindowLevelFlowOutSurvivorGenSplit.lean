/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredWindowLevelSurvivorReachGenSplit

/-! # Child (AC-L-ii-b-Gen) FlowOutSurvivor-Gen, split: time link + meeting `S` + worldline glue

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7137–7144 (`Σ⁰_∞` complete, every point of `Σ⁰_∞` survives until any time of `(-3/2, -1/2)`;
the flow-out `Σ⁰_∞(t)` corresponds to `ℛ'⁰_t × {0}`; the constant flow `ℛ'⁰ × ℝ^{n-2}`). Target:
(ii-b-Gen) `CentredWindowLevelFlowOutSurvivorStatementGen E n`
(`CentredWindowLevelSurvivorClosedGenSplit.lean`), job J364. Open at `n = 4` too
(`CentredWindowLevelFlowOutSurvivorStatement`, `CentredWindowLevelFlowOutIdentProof.lean`).

For a flow-out point `x = c'(b, τ)`, `c'(b, -1/2) = c(q', -1/2)`, `q' ∈ comp(q)`, `yinf(q') = 0`,
the two conclusions are:

* `u'(x) = 0`: the **time link** (SR-3-Gen) `CentredWindowTimeLinkStatementGen` of J362
  (`CentredWindowLevelSurvivorReachGenSplit.lean`, shared leaf with (ii-a-Gen)),
  `u'(c'(b, τ)) = yinf(q')` for a chart worldline over `[τ, -1/2]` ending at `c(q', -1/2)`.
* `x ∈ windowSurvivorSetGen`: the **meeting** (M-Gen) `CentredWindowLevelFlowOutMeetStatementGen`
  (some point `x_S` of the window component `S` is linked to `q'` by one chart over
  `[-5/8, -1/2]`), then worldline uniqueness: `windowSurvivorSetGen_of_flowOut_link`, PROVED here
  (any `I`, `F` with time-independent transitions; three applications of
  `regularChart_worldline_eq_of_eq`, the window chart of `x_S` carries `x`).

Glue `centredWindowLevelFlowOutSurvivorGen_of_children` (ii-b-Gen ⇐ SR-3-Gen + M-Gen), PROVED;
(κ4-Gen) ⇐ SliceBounded + SR-1 + SR-2 + SR-3 + M-Gen:
`centredLimitWindowLevelSurvivalGen_of_openLeaves`.

## Refutation pass

* Ties are not vacuous in the window: the Gen past rows start at
  `pastLimitRow_shiftStart = -(1/2 + δᵢ⁻¹)` (J351), so the `n = 4` argument of
  `CentredWindowLevelFlowOutIdentProof.lean` applies; the residual assumption is that regular
  limit points are reached by row points (Bamler II Theorem 9.31). Without it (SR-3) fails for
  `u' + v₀` (`Checks/ClaudeC/PastTieVacuousToyRefute001.lean`).
* `hfib` is kept unchanged in both children.
* Not vacuous: flat `ℝⁿ`, `yinf` = the last `n - 2` coordinates: both children hold.
* Risk in (M-Gen): the flow-out uses `q' ∈ connectedComponent q` of the CARRIER with
  `yinf(q') = 0`, while the paper's `Σ⁰_∞` is the component of the LEVEL SET through `x_∞`
  (line 7140). If `{yinf = 0} ∩ comp(q)` has several components, the meeting for the other
  components needs the whole carrier component to survive the window (the constant flow of
  line 7144), not only the covering of `Σ⁰_∞`; this must not use (κ4-Gen) (circular).

No `hLim`, `CanonicalSplittingRegularity`, curvature decay, `hstar`, B1, `NashRowOriginalRadius*`
is used.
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

/-! ## The worldline glue, proved -/

section Glue

variable {I : Set ℝ} {F : MetricFlow.{u} I} {n : ℕ}

/-- **Worldline glue** (Bamler II Claim 9.12.1). In a flow with time-independent transitions, let
`x = c'(b, τ)` be a regular point at a window time on a chart over `[τ, -1/2]` whose point at
`-1/2` is a regular point `P`, and let `cl` be a chart over `[-5/8, -1/2]` through `P` whose
point at `-5/8` is a point `x_S` of the window component `S`. Then the window chart of `x_S`
carries `x`, so `x` is a window survivor of `S`. -/
theorem windowSurvivorSetGen_of_flowOut_link (hTI : F.TransitionsTimeIndependent)
    (x₀ : SliceManifold F (-5 / 8) n) (x : F.regularPart)
    (hxt : ((x : F.SpaceTime).time : ℝ) ∈ Ioo (-3 / 4 : ℝ) (-1 / 2)) (P : F.SpaceTime)
    (hP : F.IsRegularPoint P) (c' : F.RegularChart) (b : c'.Carrier) (τ : c'.times)
    (h₁ : (-1 / 2 : ℝ) ∈ c'.times) (hU : uIcc (τ : ℝ) (-1 / 2) ⊆ c'.times)
    (hb : c'.toSpaceTime (b, τ) = x) (hb1 : c'.toSpaceTime (b, ⟨-1 / 2, h₁⟩) = P)
    (xS : windowSliceComponentGen F x₀) (cl : F.RegularChart) (bl : cl.Carrier)
    (hl₁ : (-1 / 2 : ℝ) ∈ cl.times) (hl₂ : (-5 / 8 : ℝ) ∈ cl.times)
    (hlU : uIcc (-5 / 8 : ℝ) (-1 / 2) ⊆ cl.times) (hl1 : cl.toSpaceTime (bl, ⟨-1 / 2, hl₁⟩) = P)
    (hl2 : cl.toSpaceTime (bl, ⟨-5 / 8, hl₂⟩) =
      (((xS : SliceManifold F (-5 / 8) n) : F.regularPart) : F.SpaceTime)) :
    x ∈ windowSurvivorSetGen x₀ := by
  have hτx : (τ : ℝ) = ((x : F.SpaceTime).time : ℝ) := by rw [← hb]; rfl
  obtain ⟨cw, bw, hw, hwI, hwx⟩ := windowSliceComponentGen_subset F x₀ xS.2
  have hτw : (τ : ℝ) ∈ Ioo (-3 / 4 : ℝ) (-1 / 2) := hτx ▸ hxt
  have hc'I : Icc (τ : ℝ) (-1 / 2) ⊆ c'.times := by
    rw [← uIcc_of_le hτw.2.le]; exact hU
  have hclI : Icc (-5 / 8 : ℝ) (-1 / 2) ⊆ cl.times := by
    rw [← uIcc_of_le (by norm_num)]; exact hlU
  have hc'o : Icc (τ : ℝ) (-1 / 2) ⊆ c'.openTimes :=
    regularChart_Icc_subset_openTimes c' hc'I
      (RegularChart.mem_openTimes_of_isRegularPoint c' (b, τ) (hb ▸ x.2))
      (RegularChart.mem_openTimes_of_isRegularPoint c' (b, ⟨-1 / 2, h₁⟩) (hb1 ▸ hP))
  have hclo : Icc (-5 / 8 : ℝ) (-1 / 2) ⊆ cl.openTimes :=
    regularChart_Icc_subset_openTimes cl hclI
      (RegularChart.mem_openTimes_of_isRegularPoint cl (bl, ⟨-5 / 8, hl₂⟩)
        (hl2 ▸ ((xS : SliceManifold F (-5 / 8) n) : F.regularPart).2))
      (RegularChart.mem_openTimes_of_isRegularPoint cl (bl, ⟨-1 / 2, hl₁⟩) (hl1 ▸ hP))
  have hwo : Ioo (-3 / 4 : ℝ) (-1 / 2) ⊆ cw.openTimes := regularChart_Ioo_subset_openTimes cw hwI
  refine ⟨cw, bw, ⟨τ, hwI hτw⟩, hw, xS, hwI, ?_, hwx⟩
  rcases le_or_gt (-5 / 8 : ℝ) (τ : ℝ) with hle | hlt
  · -- `τ ∈ [-5/8, -1/2)`: `cl` and `c'` agree on `[τ, -1/2]`, `cw` and `cl` on `[-5/8, τ]`.
    have e1 := regularChart_worldline_eq_of_eq hTI cl c' (a := (τ : ℝ)) (b := -1 / 2)
      (fun t ht => hclI ⟨hle.trans ht.1, ht.2⟩) hc'I (hclo ⟨hle, hτw.2.le⟩)
      (hclo ⟨by norm_num, le_rfl⟩) (hc'o ⟨le_rfl, hτw.2.le⟩) (hc'o ⟨hτw.2.le, le_rfl⟩)
      (p := bl) (q := b) (s₀ := -1 / 2) (s₁ := τ) ⟨hτw.2.le, le_rfl⟩ ⟨le_rfl, hτw.2.le⟩
      (hl1.trans hb1.symm)
    have e2 := regularChart_worldline_eq_of_eq hTI cw cl (a := -5 / 8) (b := (τ : ℝ))
      (fun t ht => hwI ⟨by linarith [ht.1], by linarith [ht.2, hτw.2]⟩)
      (fun t ht => hclI ⟨ht.1, by linarith [ht.2, hτw.2]⟩)
      (hwo ⟨by norm_num, by norm_num⟩) (hwo hτw) (hclo ⟨le_rfl, by norm_num⟩)
      (hclo ⟨hle, hτw.2.le⟩) (p := bw) (q := bl) (s₀ := -5 / 8) (s₁ := τ) ⟨le_rfl, hle⟩
      ⟨hle, le_rfl⟩ (hwx.trans hl2.symm)
    exact e2.trans (e1.trans hb)
  · -- `τ < -5/8`: `c'` and `cl` agree at `-5/8`, then `cw` and `c'` agree on `[τ, -5/8]`.
    have e1 := regularChart_worldline_eq_of_eq hTI c' cl (a := -5 / 8) (b := -1 / 2)
      (fun t ht => hc'I ⟨hlt.le.trans ht.1, ht.2⟩) hclI (hc'o ⟨hlt.le, by norm_num⟩)
      (hc'o ⟨hτw.2.le, le_rfl⟩) (hclo ⟨le_rfl, by norm_num⟩) (hclo ⟨by norm_num, le_rfl⟩)
      (p := b) (q := bl) (s₀ := -1 / 2) (s₁ := -5 / 8) ⟨by norm_num, le_rfl⟩
      ⟨le_rfl, by norm_num⟩ (hb1.trans hl1.symm)
    have e2 := regularChart_worldline_eq_of_eq hTI cw c' (a := (τ : ℝ)) (b := -5 / 8)
      (fun t ht => hwI ⟨by linarith [ht.1, hτw.1], by linarith [ht.2]⟩)
      (fun t ht => hc'I ⟨ht.1, by linarith [ht.2]⟩) (hwo hτw) (hwo ⟨by norm_num, by norm_num⟩)
      (hc'o ⟨le_rfl, by linarith⟩) (hc'o ⟨hlt.le, by norm_num⟩) (p := bw) (q := b)
      (s₀ := -5 / 8) (s₁ := τ) ⟨hlt.le, le_rfl⟩ ⟨le_rfl, hlt.le⟩
      (hwx.trans (hl2.symm.trans e1.symm))
    exact e2.trans hb

end Glue

/-! ## The open child (M-Gen); the time link is J362's (SR-3-Gen) -/

/-- **Child (M-Gen): the worldline of a level point meets `S`** (Bamler III lines 7140–7144).
Under the binders of (ii-b-Gen): every `q' ∈ comp(q)` with `yinf(q') = 0` is linked by one
regular chart over `[-5/8, -1/2]` (`WindowFiberLinkGen`) to a point of the window component
`S = windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ …)`.

*TeX.* "every point of `Σ⁰_∞` survives within `ℛ` until any time of `(-3/2, -1/2)`" (line 7141);
`Σ⁰_∞(t) ↔ ℛ'⁰_t × {0}` and `ℛ'⁰ × ℝ^{n-2}` is a constant flow (lines 7142–7144).
*Why true.* `Σ⁰ ∋ q'` survives to `-5/8` (`hsurv` at `t = -5/8`); the backward worldline map of
the complete `Σ⁰` (`hfib`, `Rm = 0` by `hRm`) is a local isometry into the window points, so the
image of a connected piece containing `q` is a connected set of window points containing
`c₀(q₀, -5/8)` (`c(q, -1/2) = c₀(q₀, -1/2)`), hence inside the component `S`; a window chart of
the image point is over the whole window. Dimension-free; `n = 2`: `Fin 0`, `Σ⁰ = comp(q)`.
*Risk.* See the module docstring: `comp(q)` is the carrier component, not the level-set
component; for a level point of another level-set component the meeting needs the carrier
component to survive the window (constant flow, line 7144), without using (κ4-Gen).
*Size.* 250–350 (path in `comp(q)` lifted to `-5/8`; component argument). -/
def CentredWindowLevelFlowOutMeetStatementGen (E : Type uE) [NormedAddCommGroup E]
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
    ∀ q' : c.Carrier, q' ∈ connectedComponent q → (∀ a, yinf a q' = 0) →
      ∃ xS : windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t),
        WindowFiberLinkGen c hq q' (xS : SliceManifold R.flow (-5 / 8) n)

/-! ## The glue, proved -/

/-- **(ii-b-Gen) FlowOutSurvivor-Gen over (SR-3-Gen) and (M-Gen).** For a flow-out point
`x = c'(b, τ)` with base `q'`: the time link (SR-3-Gen) gives `u'(x) = yinf(q') = 0`; (M-Gen)
links `q'` to a point of `S`, and `windowSurvivorSetGen_of_flowOut_link` (worldline uniqueness
from the `H`-concentration of the limit) makes `x` a window survivor of `S`. -/
theorem centredWindowLevelFlowOutSurvivorGen_of_children {n : ℕ}
    (hTL : CentredWindowTimeLinkStatementGen.{u} E n)
    (hM : CentredWindowLevelFlowOutMeetStatementGen.{u} E n) :
    CentredWindowLevelFlowOutSurvivorStatementGen.{u} E n := by
  intro _ hP161 hdim h2n _ A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr
    hhe ξ hξ u' Ψ htie' hS x hxt hxF
  obtain ⟨-, c', b, τ, h₁, q', hU, hb, hb1, hq'c, hq'0⟩ := hxF
  refine ⟨?_, fun a => ?_⟩
  · have hTI : R.flow.TransitionsTimeIndependent :=
      (hlim.2.2.2.1 (Iic 0) Subset.rfl).concentrated.transitionsTimeIndependent
    have hcP : R.flow.IsRegularPoint (c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) :=
      c.isRegularPoint (q', ⟨-1 / 2, hq⟩)
        (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hint))
    obtain ⟨xS, cl, bl, hl₁, hl₂, hlU, hl1, hl2⟩ := hM hP161 hdim h2n A X y s p B δ D h Y hent
      φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero
      htie hfib hsurv Lc hreach ψ hψ yS hcl hgr hhe ξ hξ u' Ψ htie' hS q' hq'c hq'0
    exact windowSurvivorSetGen_of_flowOut_link hTI _ x hxt _ hcP c' b τ h₁ hU hb hb1 xS cl bl
      hl₁ hl₂ hlU hl1 hl2
  · have hτx : (τ : ℝ) = ((x : R.flow.SpaceTime).time : ℝ) := by rw [← hb]; rfl
    have hτw : (τ : ℝ) ∈ Ioo (-3 / 4 : ℝ) (-1 / 2) := hτx ▸ hxt
    have hIcc : Icc (τ : ℝ) (-1 / 2) ⊆ c'.times := by
      rw [← uIcc_of_le hτw.2.le]; exact hU
    have hL := hTL hP161 hdim h2n A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d
      hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS
      hcl hgr hhe ξ hξ u' Ψ htie' hS q' c' b τ τ.2 h₁ hτw hIcc hb1 a
    rw [← hb]
    exact hL.trans (hq'0 a)

/-- **(κ4-Gen) levelSurvival over its open leaves**: (i-a-1-Gen) SliceBounded (J361), J362's
(SR-1-Gen) level slice connected, (SR-2-Gen) reach clopen, (SR-3-Gen) time link (shared), and
(M-Gen) above; through `centredLimitWindowLevelSurvivalGen_of_leaves` (J351). -/
theorem centredLimitWindowLevelSurvivalGen_of_openLeaves {n : ℕ}
    (hA : CentredWindowLevelFlowOutSliceBoundedStatementGen.{u} E n)
    (h1 : CentredWindowLevelSliceConnectedStatementGen.{u} E n)
    (h2 : CentredWindowLevelSliceReachClopenStatementGen.{u} E n)
    (hTL : CentredWindowTimeLinkStatementGen.{u} E n)
    (hM : CentredWindowLevelFlowOutMeetStatementGen.{u} E n) :
    CentredLimitWindowLevelSurvivalStatementGen.{u} E n :=
  centredLimitWindowLevelSurvivalGen_of_leaves hA
    (centredWindowLevelSurvivorReachGen_of_children h1 h2 hTL)
    (centredWindowLevelFlowOutSurvivorGen_of_children hTL hM)

end RicciFlow.Bamler.Structure
