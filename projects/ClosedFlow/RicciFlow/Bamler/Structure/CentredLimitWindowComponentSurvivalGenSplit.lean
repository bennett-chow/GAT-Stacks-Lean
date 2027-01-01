/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitWindowLevelSurvivalGenSplit
import RicciFlow.Bamler.Structure.ParabolicShiftRegularIffProof
import RicciFlow.Bamler.MetricFlow.ChartRealizationProofPaper
import RicciFlow.Bamler.MetricFlow.SliceBallDimension

/-! # Child (A-Gen) of (κ4-Gen): the window component survives the window, split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines 7131
and 7137–7144. Target: (A-Gen) `CentredLimitWindowComponentSurvivalStatementGen E n`
(`CentredLimitWindowLevelSurvivalGenSplit.lean`), job J340.

## The `n = 4` chain, ported (`4 ↦ n`, `Fin 2 ↦ Fin (n - 2)`)

* `windowSurvivorSet` (`CentredLimitWindowComponentSurvivalChildren.lean:72`) ↦
  `windowSurvivorSetGen`; (A-open) `isOpen_windowSurvivorSet` ↦ `isOpen_windowSurvivorSetGen`,
  proved.
* (A) ⇐ (A-closed) (`centredLimitWindowComponentSurvival_of_children`) ↦
  `centredLimitWindowComponentSurvivalGen_of_children`: (A-Gen) ⇐ (A-closed-Gen), proved.
* (A-closed) ⇐ G1 + AC-T + AC-L (`centredLimitWindowComponentClosed_of_spacetimeSplitting`,
  `CentredLimitWindowComponentClosedSplitting.lean:176`) ↦
  `centredLimitWindowComponentClosedGen_of_spacetimeSplitting`: (A-closed-Gen) ⇐ (G1-Gen)
  `CentredLimitSpacetimeSplittingStatementGen` + (AC-T-Gen) + (AC-L-Gen), proved.
* (AC-T) `centredWindowSurvivorTranslate` (`CentredWindowSurvivorTranslateProof.lean`) ↦
  `centredWindowSurvivorTranslateGen`, proved (it only uses the fields of the splitting, so the
  Gen statement drops the row binders).
* (AC-L) `CentredWindowLevelSurvivorClosedStatement` (open at `n = 4`) ↦ (AC-L-Gen)
  `CentredWindowLevelSurvivorClosedStatementGen`, the open child of this file.

(G1-Gen) is unconditional: `centredLimitSpacetimeSplittingGen_of_parabolicShiftRegularIff`
applied to the proved (RI-3) `parabolicShiftRegularIff` (J330). So (A-closed-Gen), (A-Gen) and
(κ4-Gen) rest on (AC-L-Gen) alone (`centredLimitWindowComponentClosedGen_of_levelClosed`,
`centredLimitWindowComponentSurvivalGen_of_levelClosed`,
`centredLimitWindowLevelSurvivalGen_of_levelClosed`).
No `hLim`, `CanonicalSplittingRegularity`, curvature decay, `hstar`, or `NashRowOriginalRadius*`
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

/-! ## The survivor set and (A-open-Gen), proved -/

section Survivor

variable {I : Set ℝ} {F : MetricFlow.{u} I} {n : ℕ}

/-- **The window survivors of `S` in dimension `n`** (port of `windowSurvivorSet`, `4 ↦ n`): the
regular points `z = c'(b', τ)` on a regular chart `c'` whose times contain the window
`(-3/4, -1/2)` and whose point `c'(b', -5/8)` lies in the window component
`S = windowSliceComponentGen F x₀`. -/
def windowSurvivorSetGen (x₀ : SliceManifold F (-5 / 8) n) : Set F.regularPart :=
  {z | ∃ (c' : F.RegularChart) (b' : c'.Carrier) (τ : c'.times) (h₂ : (-5 / 8 : ℝ) ∈ c'.times)
    (x : windowSliceComponentGen F x₀), Ioo (-3 / 4 : ℝ) (-1 / 2) ⊆ c'.times ∧
      c'.toSpaceTime (b', τ) = (z : F.SpaceTime) ∧
      c'.toSpaceTime (b', ⟨-5 / 8, h₂⟩) =
        (((x : SliceManifold F (-5 / 8) n) : F.regularPart) : F.SpaceTime)}

/-- **(A-open-Gen) The window survivors form an open set** (port of `isOpen_windowSurvivorSet`):
with `z = c'(b', τ)`, the image under `c'` of `B × times`, `B` the open set of `b` with
`c'(b, -5/8) ∈ S`, is an open neighbourhood of `z` of survivors. -/
theorem isOpen_windowSurvivorSetGen (x₀ : SliceManifold F (-5 / 8) n) :
    IsOpen (windowSurvivorSetGen x₀) := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨c', b', τ, h₂, x, hI, hz, hx⟩
  have h58 : (-5 / 8 : ℝ) ∈ c'.openTimes := mem_openTimes_of_window c' hI
  have hd : c'.dim = n :=
    SliceManifold.dim_eq_of_toSpaceTime_eq (x : SliceManifold F (-5 / 8) n) c' h₂ hx
  set B : Set c'.Carrier :=
    c'.toSliceManifold h58 hd ⁻¹' ((windowSliceComponentGen F x₀ : Opens _) : Set _)
  have hB : IsOpen B :=
    (windowSliceComponentGen F x₀).isOpen.preimage (c'.continuous_toSliceManifold h58 hd)
  have hbB : b' ∈ B := by
    have : c'.toSliceManifold h58 hd b' = (x : SliceManifold F (-5 / 8) n) :=
      SliceManifold.ext (Subtype.ext hx)
    change c'.toSliceManifold h58 hd b' ∈ ((windowSliceComponentGen F x₀ : Opens _) : Set _)
    rw [this]
    exact x.2
  have hV : IsOpen (c'.toSpaceTime '' (B ×ˢ univ)) :=
    c'.isOpenEmbedding_toSpaceTime.isOpenMap _ (hB.prod isOpen_univ)
  refine Filter.mem_of_superset ((hV.preimage continuous_subtype_val).mem_nhds
    ⟨(b', τ), ⟨hbB, mem_univ _⟩, hz⟩) ?_
  rintro z' ⟨⟨b'', τ'⟩, ⟨hb'', -⟩, hz'⟩
  exact ⟨c', b'', τ', h₂, ⟨c'.toSliceManifold h58 hd b'', hb''⟩, hI, hz', rfl⟩

end Survivor

/-! ## The children -/

/-- **Child (A-closed-Gen): the window survivors are relatively closed in the window region**
(port of `CentredLimitWindowComponentClosedStatement`, Bamler III lines 7131, 7140–7144). The
binders of (A-Gen) up to the slice action `Φ`. A regular point with time in `(-3/4, -1/2)` in
the closure of `windowSurvivorSetGen x₀` lies in it.

*Why true.* As at `n = 4`: the survivors lie in the component of the window region through `x₀`,
which by line 7131 is the constant flow `ℛ'⁰ × ℝ^{n-2}`, every point of which survives the
window. Closed here over (G1-Gen), (AC-T-Gen), (AC-L-Gen). Given (A-open-Gen), equivalent to
(A-Gen) on the component, so false without the product structure
(`Checks/ClaudeC/NbhdSurvivalToyRefute001.lean`, `n = 4`). *`n = 4` source.*
`CentredLimitWindowComponentClosedStatement` (`CentredLimitWindowComponentSurvivalChildren.lean`
:126). *Size.* Closed here by `centredLimitWindowComponentClosedGen_of_spacetimeSplitting`. -/
def CentredLimitWindowComponentClosedStatementGen (E : Type uE) [NormedAddCommGroup E]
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
    ∀ z : R.flow.regularPart, ((z : R.flow.SpaceTime).time : ℝ) ∈ Ioo (-3 / 4 : ℝ) (-1 / 2) →
      z ∈ closure (windowSurvivorSetGen (windowCentrePointGen c₀ q₀ hc₀d hc₀t)) →
      z ∈ windowSurvivorSetGen (windowCentrePointGen c₀ q₀ hc₀d hc₀t)

/-- **Child (AC-T-Gen): the slice action preserves window survivors** (port of
`CentredWindowSurvivorTranslateStatement`, Bamler III line 7131: the translations of
`ℛ_{<-1/2} ≅ ℛ' × ℝ^{n-2}` commute with `∂_𝔱`; lines 7140–7143). For any `y∞`, `Ψ` with
`IsPastSpacetimeSplittingGen`, a window survivor of `x₀` at time `< -1/2` is carried by every
`Ψ_v` to a window survivor of `x₀`.

*Why true.* The `n = 4` proof `centredWindowSurvivorTranslate` uses only the fields of the
splitting; the dimension of the charts through the path `s ↦ Ψ_{s v}(x₁)` is locally constant,
hence `n`. The `n = 4` statement carries the row binders unused; this one omits them (stronger).
*Size.* Proved below, `centredWindowSurvivorTranslateGen` (~95 lines, port). -/
def CentredWindowSurvivorTranslateStatementGen (n : ℕ) : Prop :=
  ∀ (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (u' : Fin (n - 2) → R.flow.SpaceTime → ℝ)
    (Ψ : ∀ t, EuclideanSpace ℝ (Fin (n - 2)) → R.flow.Slice t → R.flow.Slice t),
    IsPastSpacetimeSplittingGen R.flow u' Ψ → ∀ (x₀ : SliceManifold R.flow (-5 / 8) n)
    (x : R.flow.regularPart), x ∈ windowSurvivorSetGen x₀ →
    ((x : R.flow.SpaceTime).time : ℝ) < -1 / 2 → ∀ (v : EuclideanSpace ℝ (Fin (n - 2)))
    (hv : pastSliceActionPointGen Ψ v x ∈ R.flow.regularPart),
    (⟨_, hv⟩ : R.flow.regularPart) ∈ windowSurvivorSetGen x₀

/-- **Child (AC-L-Gen): level survivors are closed in the window level set** (port of
`CentredWindowLevelSurvivorClosedStatement`, Bamler III lines 7137–7144, with the completeness
of `Σ⁰`). The binders of (A-closed-Gen) up to the coordinate limit `yS`, a subsequence `ξ`, a
spacetime `y∞` tied along `κ ∘ κ' ∘ ψ ∘ ξ` on `ℛ_{<-1/2}` with a past splitting `Ψ` (the output
of (G1-Gen)): a regular point `w` at a window time with `y∞(w) = 0` in the closure of the level
window survivors is a window survivor.

*Why true.* As at `n = 4` (`CentredLimitWindowComponentClosedSplitting.lean`, module docstring):
the backward worldline map `F_τ : Σ⁰ → {y∞ = 0} ∩ ℛ_τ` (defined by `hsurv`) is a local isometry
(`Rm = 0` for times `< -1/2` by `hRm`), `Σ⁰` is complete (`hfib`), so `F_τ` is a covering onto a
component of the level set, which is closed in the level set; the limit `w` lies in it, its
worldline reaches `Σ⁰`, and by the closure clause its time-`-5/8` point lies in `S`. False
without `hfib` (`Checks/ClaudeC/WindowSurvivorClosedToyRefute001.lean`, `n = 4`). *Paper check.*
`n = 2` (`Fin 0`): `y∞` is vacuous, the level set is the window region, `Σ⁰` is the complete
chart `c` at `-1/2`, surviving the window by `hsurv`; `n = 3`: `ℛ'⁰ × ℝ`.
*`n = 4` source.* `CentredWindowLevelSurvivorClosedStatement`
(`CentredLimitWindowComponentClosedSplitting.lean:105`), OPEN (S1 leaves 13–16: SliceClosed
⇐ SliceBounded + BackwardWorldlineAgree; SurvivorReach, FlowOutSurvivor). *Size.* Over 400;
split (i) the covering / level-component closedness, (ii) the identification with `S` and the
window chart. -/
def CentredWindowLevelSurvivorClosedStatementGen (E : Type uE) [NormedAddCommGroup E]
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
    ∀ w' : R.flow.regularPart, ((w' : R.flow.SpaceTime).time : ℝ) ∈ Ioo (-3 / 4 : ℝ) (-1 / 2) →
      (∀ a, u' a w' = 0) →
      (w' : R.flow.SpaceTime) ∈ closure (Subtype.val ''
        (windowSurvivorSetGen (windowCentrePointGen c₀ q₀ hc₀d hc₀t) ∩ {x | ∀ a, u' a x = 0})) →
      w' ∈ windowSurvivorSetGen (windowCentrePointGen c₀ q₀ hc₀d hc₀t)

/-! ## (A-Gen) over (A-closed-Gen) -/

/-- **(A-Gen) over (A-closed-Gen)** (port of `centredLimitWindowComponentSurvival_of_children`),
with (A-open-Gen) `isOpen_windowSurvivorSetGen` proved: the component of the window region
through `x₀` is preconnected and meets the open, relatively closed survivor set, so lies in it. -/
theorem centredLimitWindowComponentSurvivalGen_of_children {n : ℕ}
    (hC : CentredLimitWindowComponentClosedStatementGen.{u} E n) :
    CentredLimitWindowComponentSurvivalStatementGen.{u} E n := by
  intro _ hP161 hdim h2n _ A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr
    hhe Φ hΦ hΦ0 hadd hshift z₁ hz₁ t ht
  have hcl' := hC hP161 hdim h2n A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀
    hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ
    yS hcl hgr hhe Φ hΦ hΦ0 hadd hshift
  set W : Set R.flow.regularPart :=
    {z | ((z : R.flow.SpaceTime).time : ℝ) ∈ Ioo (-3 / 4 : ℝ) (-1 / 2)}
  set x₀ := windowCentrePointGen c₀ q₀ hc₀d hc₀t
  have hwin : Ioo (-3 / 4 : ℝ) (-1 / 2) ⊆ c₀.times := window_subset_Ioo.trans hc₀t
  have hx₀G : ((x₀ : SliceManifold R.flow (-5 / 8) n) : R.flow.regularPart) ∈
      windowSurvivorSetGen x₀ :=
    ⟨c₀, q₀, ⟨-5 / 8, hwin ⟨by norm_num, by norm_num⟩⟩, hwin ⟨by norm_num, by norm_num⟩,
      ⟨x₀, windowCentrePointGen_mem c₀ q₀ hc₀d hc₀t⟩, hwin, rfl, rfl⟩
  have hx₀W : ((x₀ : SliceManifold R.flow (-5 / 8) n) : R.flow.regularPart) ∈ W := by
    change ((((x₀ : SliceManifold R.flow (-5 / 8) n) : R.flow.regularPart) :
      R.flow.SpaceTime).time : ℝ) ∈ Ioo (-3 / 4 : ℝ) (-1 / 2)
    rw [SliceManifold.time_val]
    exact ⟨by norm_num, by norm_num⟩
  have hsub : connectedComponentIn W ((x₀ : SliceManifold R.flow (-5 / 8) n) :
      R.flow.regularPart) ⊆ windowSurvivorSetGen x₀ :=
    isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
      (isOpen_windowSurvivorSetGen x₀) ⟨_, mem_connectedComponentIn hx₀W, hx₀G⟩
      fun z' hz' => hcl' z' (show z' ∈ W from connectedComponentIn_subset _ _ hz'.2) hz'.1
  have hz₁W : ((z₁ : R.flow.SpaceTime).time : ℝ) ∈ Ioo (-3 / 4 : ℝ) (-1 / 2) :=
    (show z₁ ∈ W from connectedComponentIn_subset _ _ hz₁)
  obtain ⟨c', b', ⟨τ, hτ⟩, -, -, hI, hz, -⟩ := hsub hz₁
  have hτz : ((z₁ : R.flow.SpaceTime).time : ℝ) = τ := by
    rw [← hz]
    rfl
  refine ⟨c', b', hτz ▸ hτ, fun r hr => hI ?_, ?_⟩
  · exact (ordConnected_Ioo.uIcc_subset ht hz₁W) hr
  · have hs : (⟨_, hτz ▸ hτ⟩ : c'.times) = ⟨τ, hτ⟩ := Subtype.ext hτz
    rw [hs]
    exact hz

/-! ## (AC-T-Gen), proved -/

/-- **(AC-T-Gen) proved** (port of `centredWindowSurvivorTranslate`, `4 ↦ n`,
`Fin 2 ↦ Fin (n - 2)`). With `x = c'(b', τ)`, `x₁ = c'(b', -5/8) ∈ S`: the `chart` field gives
charts over the window through `Ψ_{s v}(x₁)`; their dimension is locally constant in `s`, hence
`n`; the path `s ↦ Ψ_{s v}(x₁)` of window points joins `x₁` to `Ψ_v(x₁)` inside `S`. -/
theorem centredWindowSurvivorTranslateGen {n : ℕ} :
    CentredWindowSurvivorTranslateStatementGen.{u} n := by
  intro R u' Ψ hS x₀ x hx hxt v hv
  obtain ⟨c', b', τ, h₂, x₁, hI, hxe, hx₁⟩ := hx
  have hwin : ∀ t ∈ Ioo (-3 / 4 : ℝ) (-1 / 2), t ∈ c'.openTimes ∩ Iio (-1 / 2) := fun t ht =>
    ⟨⟨hI ht, mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) hI)⟩,
      ht.2⟩
  have h58 : (-5 / 8 : ℝ) ∈ Ioo (-3 / 4 : ℝ) (-1 / 2) := ⟨by norm_num, by norm_num⟩
  set x₁' : R.flow.SpaceTime :=
    (((x₁ : SliceManifold R.flow (-5 / 8) n) : R.flow.regularPart) : R.flow.SpaceTime)
    with hx₁'
  have hx₁P : x₁' ∈ pastRegularPart R.flow := by
    refine ⟨((x₁ : SliceManifold R.flow (-5 / 8) n) : R.flow.regularPart).2, ?_⟩
    rw [hx₁', SliceManifold.time_val]
    norm_num
  -- the charts over the window through the translates of `x₁`
  have hchart : ∀ s : EuclideanSpace ℝ (Fin (n - 2)), ∃ (χ : R.flow.RegularChart)
      (a : χ.Carrier) (hχ : (-5 / 8 : ℝ) ∈ χ.times), Ioo (-3 / 4 : ℝ) (-1 / 2) ⊆ χ.times ∧
        χ.toSpaceTime (a, ⟨-5 / 8, hχ⟩) = pastSliceActionPointGen Ψ s x₁' := by
    intro s
    obtain ⟨c'', f, hsub, hmap, -⟩ := hS.chart c' s
    obtain ⟨hχ, hχe⟩ := hmap b' ⟨-5 / 8, h₂⟩ (hwin _ h58).1 (by norm_num)
    exact ⟨c'', f b', hχ, fun t ht => hsub (hwin t ht), hχe.trans (by rw [hx₁])⟩
  set γ : ℝ → R.flow.SpaceTime := fun s => pastSliceActionPointGen Ψ (s • v) x₁' with hγ
  have hγc : Continuous γ :=
    hS.continuousOn.comp_continuous ((continuous_id.smul continuous_const).prodMk
      continuous_const) fun _ => ⟨mem_univ _, hx₁P⟩
  have hγ0 : γ 0 = x₁' := by
    change pastSliceActionPointGen Ψ ((0 : ℝ) • v) x₁' = x₁'
    rw [zero_smul]
    change (⟨x₁'.time, Ψ x₁'.time 0 x₁'.point⟩ : R.flow.SpaceTime) = x₁'
    rw [hS.zero _ hx₁P]
  -- the dimension of the charts through `γ s` is `n`
  choose χ a hχ hχI hχe using fun s : ℝ => hchart (s • v)
  have hdim_any : ∀ s (ψ : R.flow.RegularChart) (b : ψ.Carrier) (hb : (-5 / 8 : ℝ) ∈ ψ.times),
      ψ.toSpaceTime (b, ⟨-5 / 8, hb⟩) = γ s → ψ.dim = (χ s).dim := fun s ψ b hb hψ =>
    RegularChart.dim_eq_of_toSpaceTime_eq_of_mem ψ (χ s) hb (hχ s) (hψ.trans (hχe s).symm)
  have hloc : IsLocallyConstant fun s => (χ s).dim := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro s₀
    have hopen := (χ s₀).isOpen_range_toSpaceTime
    have hmem : γ s₀ ∈ range (χ s₀).toSpaceTime := ⟨_, hχe s₀⟩
    filter_upwards [hγc.continuousAt.preimage_mem_nhds (hopen.mem_nhds hmem)] with s hs
    obtain ⟨⟨b, r⟩, hbr⟩ := hs
    have hr : (r : ℝ) = -5 / 8 := by
      have := congrArg (fun w : R.flow.SpaceTime => (w.time : ℝ)) hbr
      simp only [RegularChart.toSpaceTime_time] at this
      rw [this]
      change ((x₁'.time : ℝ)) = -5 / 8
      rw [hx₁', SliceManifold.time_val]
    obtain ⟨r, hr'⟩ := r
    simp only at hr
    subst hr
    exact ((hdim_any s (χ s₀) b hr' hbr).symm)
  have hdim0 : (χ 0).dim = n :=
    SliceManifold.dim_eq_of_toSpaceTime_eq (x₁ : SliceManifold R.flow (-5 / 8) n) (χ 0) (hχ 0)
      ((hχe 0).trans hγ0)
  have hdim : ∀ s, (χ s).dim = n := fun s =>
    (hloc.apply_eq_of_preconnectedSpace s 0).trans hdim0
  -- the path in the slice manifold
  set σ : ℝ → SliceManifold R.flow (-5 / 8) n := fun s =>
    (χ s).toSliceManifold (mem_openTimes_of_window (χ s) (hχI s)) (hdim s) (a s) with hσ
  have hσγ : ∀ s, ((σ s : R.flow.regularPart) : R.flow.SpaceTime) = γ s := hχe
  have hσc : Continuous σ := by
    refine ((Topology.IsEmbedding.subtypeVal.comp
      SliceManifold.isEmbedding_val).continuous_iff).2 ?_
    exact hγc.congr fun s => (hσγ s).symm
  have hσW : range σ ⊆ windowSlicePointsGen R.flow n := by
    rintro _ ⟨s, rfl⟩
    exact ⟨χ s, a s, hχ s, hχI s, rfl⟩
  have hσ0 : σ 0 = x₁ := SliceManifold.ext (Subtype.ext ((hσγ 0).trans hγ0))
  have hx₁S : (x₁ : SliceManifold R.flow (-5 / 8) n) ∈
      connectedComponentIn (windowSlicePointsGen R.flow n) x₀ := x₁.2
  have hσS : σ 1 ∈ connectedComponentIn (windowSlicePointsGen R.flow n) x₀ := by
    rw [connectedComponentIn_eq hx₁S]
    exact (isPreconnected_range hσc).subset_connectedComponentIn ⟨0, hσ0⟩ hσW ⟨1, rfl⟩
  -- the translated survivor
  obtain ⟨c'', f, hsub, hmap, -⟩ := hS.chart c' v
  have hτo : (τ : ℝ) ∈ c'.openTimes :=
    c'.mem_openTimes_of_isRegularPoint (b', τ) (by rw [hxe]; exact x.2)
  have hτlt : (τ : ℝ) < -1 / 2 := by
    have := hxt
    rw [← hxe, RegularChart.toSpaceTime_time] at this
    exact this
  obtain ⟨hτ'', hτe⟩ := hmap b' τ hτo hτlt
  obtain ⟨h58'', h58e⟩ := hmap b' ⟨-5 / 8, h₂⟩ (hwin _ h58).1 (by norm_num)
  refine ⟨c'', f b', ⟨τ, hτ''⟩, h58'', ⟨σ 1, hσS⟩, fun t ht => hsub (hwin t ht), ?_, ?_⟩
  · rw [hτe, hxe]
  · rw [h58e, hx₁]
    change _ = ((σ 1 : R.flow.regularPart) : R.flow.SpaceTime)
    rw [hσγ 1]
    change _ = pastSliceActionPointGen Ψ ((1 : ℝ) • v) x₁'
    rw [one_smul]

/-! ## (A-closed-Gen) over (G1-Gen), (AC-T-Gen), (AC-L-Gen) -/

/-- **(A-closed-Gen) over the splitting, (AC-T-Gen) and (AC-L-Gen)** (port of
`centredLimitWindowComponentClosed_of_spacetimeSplitting`). For `z` in the closure of the
survivors put `v = y∞(z)`, `w = Ψ_{-v}(z)`: the map `x ↦ Ψ_{-y∞(x)}(x)` is continuous on
`ℛ_{<-1/2}` and sends survivors to level survivors, so `w` survives by (AC-L-Gen), and
`z = Ψ_v(w)` survives by (AC-T-Gen). -/
theorem centredLimitWindowComponentClosedGen_of_spacetimeSplitting {n : ℕ}
    (hsp : CentredLimitSpacetimeSplittingStatementGen.{u} E n)
    (hT : CentredWindowSurvivorTranslateStatementGen.{u} n)
    (hL : CentredWindowLevelSurvivorClosedStatementGen.{u} E n) :
    CentredLimitWindowComponentClosedStatementGen.{u} E n := by
  intro _ hP161 hdim h2n _ A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr
    hhe _ _ _ _ _ z₁ hz₁ hcl₁
  obtain ⟨ξ, hξ, u', Ψ, htie', hS⟩ := hsp hP161 hdim h2n A X y s p B δ D h Y hent φ R C hlim
    (κ ∘ κ' ∘ ψ) (hκ.comp (hκ'.comp hψ))
  set G := windowSurvivorSetGen (windowCentrePointGen c₀ q₀ hc₀d hc₀t) with hG
  have hzP : (z₁ : R.flow.SpaceTime) ∈ pastRegularPart R.flow := ⟨z₁.2, hz₁.2⟩
  set vec : R.flow.SpaceTime → EuclideanSpace ℝ (Fin (n - 2)) := windowVecGen u' with hvec
  set g : R.flow.SpaceTime → R.flow.SpaceTime := fun x => pastSliceActionPointGen Ψ (-vec x) x
    with hgdef
  have hvc : ContinuousWithinAt vec (pastRegularPart R.flow) z₁ :=
    (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin (n - 2) => ℝ)).continuousAt
      |>.comp_continuousWithinAt (continuousWithinAt_pi.2 fun a => hS.continuousOn_coord a _ hzP)
  have hg : ContinuousWithinAt g (pastRegularPart R.flow) z₁ :=
    (hS.continuousOn _ ⟨mem_univ _, hzP⟩).comp (hvc.neg.prodMk continuousWithinAt_id)
      fun x hx => ⟨mem_univ _, hx⟩
  have hPn : pastRegularPart R.flow ∈ 𝓝 (z₁ : R.flow.SpaceTime) :=
    (R.flow.isOpen_regularPart.inter (isOpen_lt R.flow.continuous_time continuous_const)).mem_nhds
      hzP
  have hlev : ∀ x ∈ pastRegularPart R.flow, ∀ a, u' a (g x) = 0 := by
    intro x hx a
    rw [hS.shift x hx]
    simp [hvec, windowVecGen]
  have hTx : ∀ x : R.flow.regularPart, x ∈ G → (x : R.flow.SpaceTime) ∈ pastRegularPart R.flow →
      ∀ v (hv : pastSliceActionPointGen Ψ v x ∈ R.flow.regularPart),
        (⟨_, hv⟩ : R.flow.regularPart) ∈ G :=
    fun x hxG hxP v hv => hT R u' Ψ hS _ x hxG hxP.2 v hv
  have hwreg : g z₁ ∈ R.flow.regularPart := hS.regular _ hzP _
  have hwclos : g z₁ ∈ closure (Subtype.val '' (G ∩ {x | ∀ a, u' a x = 0})) := by
    rw [mem_closure_iff_nhds]
    intro U hU
    have h1 : g ⁻¹' U ∈ 𝓝 (z₁ : R.flow.SpaceTime) := by
      have := hg hU
      rwa [nhdsWithin_eq_nhds.2 hPn] at this
    obtain ⟨x, hxV, hxG⟩ := mem_closure_iff_nhds.1 hcl₁ _
      (continuous_subtype_val.continuousAt.preimage_mem_nhds (inter_mem h1 hPn))
    exact ⟨g x, hxV.1, ⟨g x, hS.regular _ hxV.2 _⟩, ⟨hTx x hxG hxV.2 _ _, hlev x hxV.2⟩, rfl⟩
  have hwG : (⟨g z₁, hwreg⟩ : R.flow.regularPart) ∈ G :=
    hL hP161 hdim h2n A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
      hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr
      hhe ξ hξ u' Ψ htie' hS ⟨g z₁, hwreg⟩ hz₁ (hlev _ hzP) hwclos
  have hback := hTx _ hwG ⟨hwreg, hzP.2⟩ (vec z₁) (hS.regular _ ⟨hwreg, hzP.2⟩ _)
  convert hback using 1
  apply Subtype.ext
  change (z₁ : R.flow.SpaceTime) = ⟨(z₁ : R.flow.SpaceTime).time,
    Ψ _ (vec z₁) (Ψ _ (-vec z₁) (z₁ : R.flow.SpaceTime).point)⟩
  rw [← hS.add _ hzP, add_neg_cancel, hS.zero _ hzP]

/-! ## Assemblies -/

/-- **(A-Gen) over (G1-Gen) and (AC-L-Gen)**, with (AC-T-Gen) proved. -/
theorem centredLimitWindowComponentSurvivalGen_of_splitting_levelClosed {n : ℕ}
    (hsp : CentredLimitSpacetimeSplittingStatementGen.{u} E n)
    (hL : CentredWindowLevelSurvivorClosedStatementGen.{u} E n) :
    CentredLimitWindowComponentSurvivalStatementGen.{u} E n :=
  centredLimitWindowComponentSurvivalGen_of_children
    (centredLimitWindowComponentClosedGen_of_spacetimeSplitting hsp
      centredWindowSurvivorTranslateGen hL)

/-- **(A-closed-Gen) over (AC-L-Gen) alone**: (G1-Gen) from the proved (RI-3)
`parabolicShiftRegularIff` (J330) through
`centredLimitSpacetimeSplittingGen_of_parabolicShiftRegularIff`, (AC-T-Gen) proved. -/
theorem centredLimitWindowComponentClosedGen_of_levelClosed {n : ℕ}
    (hL : CentredWindowLevelSurvivorClosedStatementGen.{u} E n) :
    CentredLimitWindowComponentClosedStatementGen.{u} E n :=
  centredLimitWindowComponentClosedGen_of_spacetimeSplitting
    (centredLimitSpacetimeSplittingGen_of_parabolicShiftRegularIff parabolicShiftRegularIff)
    centredWindowSurvivorTranslateGen hL

/-- **(A-Gen) over (AC-L-Gen) alone.** -/
theorem centredLimitWindowComponentSurvivalGen_of_levelClosed {n : ℕ}
    (hL : CentredWindowLevelSurvivorClosedStatementGen.{u} E n) :
    CentredLimitWindowComponentSurvivalStatementGen.{u} E n :=
  centredLimitWindowComponentSurvivalGen_of_children
    (centredLimitWindowComponentClosedGen_of_levelClosed hL)

/-- **(κ4-Gen) over (AC-L-Gen) alone**, through
`centredLimitWindowLevelSurvivalGen_of_componentSurvival`. -/
theorem centredLimitWindowLevelSurvivalGen_of_levelClosed {n : ℕ}
    (hL : CentredWindowLevelSurvivorClosedStatementGen.{u} E n) :
    CentredLimitWindowLevelSurvivalStatementGen.{u} E n :=
  centredLimitWindowLevelSurvivalGen_of_componentSurvival
    (centredLimitWindowComponentSurvivalGen_of_levelClosed hL)

end RicciFlow.Bamler.Structure
