/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitSpacetimeSplittingChildren
import RicciFlow.Bamler.Structure.CentredLimitWindowComponentSurvivalChildren

/-! # (A-closed) over the past spacetime splitting and the completeness `hfib`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines 7131
and 7137–7144. `centredLimitWindowComponentClosed_of_spacetimeSplitting` proves the frozen
(A-closed) `CentredLimitWindowComponentClosedStatement` over

* the frozen splitting `CentredLimitSpacetimeSplittingStatement` (line 7131), applied along
  `κ ∘ κ' ∘ ψ`;
* (AC-T) `CentredWindowSurvivorTranslateStatement`: the slice action maps window survivors at
  times `< -1/2` to window survivors;
* (AC-L) `CentredWindowLevelSurvivorClosedStatement`: a regular window point on the level set
  `{y∞ = 0}` in the closure of the level survivors is a survivor. This is where `hfib`
  (completeness of the level set `Σ⁰` at `-1/2`, line 7137) enters.

The glue: for `z` in the closure of the survivors put `v = y∞(z)` and `w = Ψ_{-v}(z)`. The map
`x ↦ Ψ_{-y∞(x)}(x)` is continuous on `ℛ_{<-1/2}` and sends survivors to level survivors (AC-T and
the shift), so `w` is in the closure of the level survivors and on the level set; by (AC-L) `w`
survives, and `z = Ψ_v(w)` survives by (AC-T).

## Refutation pass

* (AC-T) True: `Ψ_v` maps the window chart of a survivor to a chart over the window (the `chart`
  field over the open times `< -1/2`, which contain the window), and the path `s ↦ Ψ_{s v}(x₁)`
  of window points keeps the time-`-5/8` point in the component `S`. Risk: the time-`-5/8`
  point must lie on a `4`-dimensional chart; the limit charts are `4`-dimensional
  (`finrank E = 4`, Bamler II Theorem 9.12). Toy: `nbhdSurvival_of_invariant`
  (`Checks/ClaudeC/NbhdSurvivalToyRefute001.lean`) is the static version.
* (AC-L) True with `hfib`, false without it: the toy
  `Checks/ClaudeC/WindowSurvivorClosedToyRefute001.lean` (a plane singular from `-3/5`) has an
  `ℝ²`-invariant regular set and level survival but a non-surviving regular limit of
  survivors; there the level set at `-1/2` is incomplete, so `hfib` fails. Route: the backward
  worldline map `F_τ : Σ⁰ → {y∞ = 0} ∩ ℛ_τ` (defined by `hsurv`) is a local isometry (`Rm = 0`
  for `s < -1/2` by `hRm`, continuity at `-1/2`); `Σ⁰` is complete (`hfib`), so `F_τ` is a
  covering onto a component of the level set, which is therefore closed in the level set; the
  limit `w` lies in that component, its worldline reaches `Σ⁰`, and by the closure clause of
  (α3a′) its time-`-5/8` point lies in `S`; the window chart is that of the fiber point of `S`.
  Size: over 400; split (i) the covering / component closedness, (ii) the identification with
  `S` and the window chart.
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

attribute [local instance] neZero_finrank_euclidean_four

/-- **Child (AC-T): the slice action preserves window survivors** (Bamler III line 7131, the
translations of `ℛ_{<-1/2} ≅ ℛ' × ℝ²` commute with `∂_𝔱`; lines 7140–7143). In the centred
setting, for any `y∞`, `Ψ` with `IsPastSpacetimeSplitting`, a window survivor of `x₀` at time
`< -1/2` is carried by every `Ψ_v` to a window survivor of `x₀`. See the module docstring for the
route and the dimension risk. -/
def CentredWindowSurvivorTranslateStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C →
    ∀ (u' : Fin 2 → R.flow.SpaceTime → ℝ)
      (Ψ : ∀ t, EuclideanSpace ℝ (Fin 2) → R.flow.Slice t → R.flow.Slice t),
      IsPastSpacetimeSplitting R.flow u' Ψ → ∀ (x₀ : SliceManifold R.flow (-5 / 8) 4)
      (x : R.flow.regularPart), x ∈ windowSurvivorSet x₀ →
      (((x : R.flow.SpaceTime).time : ℝ)) < -1 / 2 → ∀ (v : EuclideanSpace ℝ (Fin 2))
      (hv : pastSliceActionPoint Ψ v x ∈ R.flow.regularPart),
      (⟨_, hv⟩ : R.flow.regularPart) ∈ windowSurvivorSet x₀

/-- **Child (AC-L): level survivors are closed in the window level set** (Bamler III lines
7137–7144, with the completeness of `Σ⁰`). The binders of (A-closed) up to the coordinate limit
`yS`, a subsequence `ξ`, a spacetime `y∞` tied along `κ ∘ κ' ∘ ψ ∘ ξ` on `ℛ_{<-1/2}` with a
past splitting `Ψ`: a regular point `w` at a window time with `y∞(w) = 0` in the closure of the
level window survivors is a window survivor. Uses `hfib`; see the module docstring. -/
def CentredWindowLevelSurvivorClosedStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], EpsRegCodimTwoDomainStatement.{u} E →
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C →
    (∀ (c : R.flow.RegularChart) (s : ℝ), s ∈ c.times → s < -1 / 2 → c.dim = 4 →
      ∀ q, metricRm04At (c.metric s) q = 0) →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times) (hc₀d : c₀.dim = 4) (hc₀t : Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times),
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun n => p (φ (κ n)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∀ κ' : ℕ → ℕ, StrictMono κ' → ∀ (c : R.flow.RegularChart) (q : c.Carrier)
      (hq : (-1 / 2 : ℝ) ∈ c.times) (yinf : Fin 2 → c.Carrier → ℝ),
      c.dim = 4 → (-1 / 2 : ℝ) ∈ interior c.times →
      c.toSpaceTime (q, ⟨-1 / 2, hq⟩) = c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩) →
      (∀ a, ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (yinf a)) →
      (∀ [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim)))],
        (∀ a b q', (c.metric (-1 / 2)).inner q' (gradientFun (c.metric (-1 / 2)) (yinf a) q')
          (gradientFun (c.metric (-1 / 2)) (yinf b) q') = if a = b then 1 else 0) ∧
        ∀ a q', hessTensorAt (c.metric (-1 / 2)) (yinf a) q' = 0) →
      (∀ a, yinf a q = 0) →
      (∀ (q' : c.Carrier) (xs : ∀ n, (X (φ (κ (κ' n)))).data.M),
        CentredLimitPointsConverge C (κ ∘ κ') (fun _ => -1 / 2) xs
          (c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) →
        ∀ a, Tendsto (fun n => centredSplitCoord (B (φ (κ (κ' n)))) (y (φ (κ (κ' n))))
          (z (φ (κ (κ' n)))).time (p (φ (κ (κ' n)))) a (xs n)) atTop (𝓝 (yinf a q'))) →
      (∀ r : ℝ, IsCompact ({q' | ∀ a, yinf a q' = 0} ∩
        closure (riemannianBallOf (c.metric (-1 / 2)) q r))) →
      (∀ q' : c.Carrier, (∀ a, yinf a q' = 0) → ∀ t ∈ Ioo (-3 / 4 : ℝ) (-1 / 4),
        ∃ (c' : R.flow.RegularChart) (q'' : c'.Carrier) (h₁ : (-1 / 2 : ℝ) ∈ c'.times),
          t ∈ c'.times ∧ uIcc t (-1 / 2) ⊆ c'.times ∧
          c'.toSpaceTime (q'', ⟨-1 / 2, h₁⟩) = c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) →
    ∀ (Lc : SliceConvergence (h.limitRow Y hent) φ (-5 / 8)
        (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t))),
      (∀ x : windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t),
        CentredLimitPointsConverge C (κ ∘ κ') (fun _ => -5 / 8)
          (fun n => Lc.chart ((κ ∘ κ') n) x)
          (((x : SliceManifold R.flow (-5 / 8) 4) : R.flow.regularPart) : R.flow.SpaceTime)) →
    ∀ (ψ : ℕ → ℕ), StrictMono ψ →
    ∀ yS : Fin 2 → windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t) → ℝ,
      Lc.CoordinateLimit (centredPoleCoords B y (fun i => (z i).time) p) (κ ∘ κ' ∘ ψ) yS →
      (∀ a b x, (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t)).inner x
        (gradientFun (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t)) (yS a) x)
        (gradientFun (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t)) (yS b) x) =
          if a = b then 1 else 0) →
      (∀ a x, hessTensorAt (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t))
        (yS a) x = 0) →
    ∀ ξ : ℕ → ℕ, StrictMono ξ → ∀ (u' : Fin 2 → R.flow.SpaceTime → ℝ)
      (Ψ : ∀ t, EuclideanSpace ℝ (Fin 2) → R.flow.Slice t → R.flow.Slice t),
      (∀ x ∈ pastRegularPart R.flow,
        CentredLimitPointTieAt C ((κ ∘ κ' ∘ ψ) ∘ ξ) (x.time : ℝ) (fun a => u' a x) x) →
      IsPastSpacetimeSplitting R.flow u' Ψ →
    ∀ w' : R.flow.regularPart, ((w' : R.flow.SpaceTime).time : ℝ) ∈ Ioo (-3 / 4 : ℝ) (-1 / 2) →
      (∀ a, u' a w' = 0) →
      (w' : R.flow.SpaceTime) ∈ closure (Subtype.val ''
        (windowSurvivorSet (windowCentrePoint c₀ q₀ hc₀d hc₀t) ∩ {x | ∀ a, u' a x = 0})) →
      w' ∈ windowSurvivorSet (windowCentrePoint c₀ q₀ hc₀d hc₀t)

/-- **(A-closed) over the splitting, (AC-T) and (AC-L).** -/
theorem centredLimitWindowComponentClosed_of_spacetimeSplitting
    (hsp : CentredLimitSpacetimeSplittingStatement.{u} E)
    (hT : CentredWindowSurvivorTranslateStatement.{u} E)
    (hL : CentredWindowLevelSurvivorClosedStatement.{u} E) :
    CentredLimitWindowComponentClosedStatement.{u} E := by
  intro _ hP161 hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr
    hhe _ _ _ _ _ z₁ hz₁ hcl₁
  obtain ⟨ξ, hξ, u', Ψ, htie', hS⟩ := hsp hP161 hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim
    (κ ∘ κ' ∘ ψ) (hκ.comp (hκ'.comp hψ))
  set G := windowSurvivorSet (windowCentrePoint c₀ q₀ hc₀d hc₀t) with hG
  have hzP : (z₁ : R.flow.SpaceTime) ∈ pastRegularPart R.flow := ⟨z₁.2, hz₁.2⟩
  set vec : R.flow.SpaceTime → EuclideanSpace ℝ (Fin 2) := windowVec u' with hvec
  set g : R.flow.SpaceTime → R.flow.SpaceTime := fun x => pastSliceActionPoint Ψ (-vec x) x
    with hgdef
  have hvc : ContinuousWithinAt vec (pastRegularPart R.flow) z₁ :=
    (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 2 => ℝ)).continuousAt.comp_continuousWithinAt
      (continuousWithinAt_pi.2 fun a => hS.continuousOn_coord a _ hzP)
  have hg : ContinuousWithinAt g (pastRegularPart R.flow) z₁ :=
    (hS.continuousOn _ ⟨mem_univ _, hzP⟩).comp (hvc.neg.prodMk continuousWithinAt_id)
      fun x hx => ⟨mem_univ _, hx⟩
  have hPn : pastRegularPart R.flow ∈ 𝓝 (z₁ : R.flow.SpaceTime) :=
    (R.flow.isOpen_regularPart.inter (isOpen_lt R.flow.continuous_time continuous_const)).mem_nhds
      hzP
  have hlev : ∀ x ∈ pastRegularPart R.flow, ∀ a, u' a (g x) = 0 := by
    intro x hx a
    rw [hS.shift x hx]
    simp [hvec, windowVec]
  have hTx : ∀ x : R.flow.regularPart, x ∈ G → (x : R.flow.SpaceTime) ∈ pastRegularPart R.flow →
      ∀ v (hv : pastSliceActionPoint Ψ v x ∈ R.flow.regularPart),
        (⟨_, hv⟩ : R.flow.regularPart) ∈ G :=
    fun x hxG hxP v hv => hT hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim u' Ψ hS _ x hxG
      hxP.2 v hv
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
    hL hP161 hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
      hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr
      hhe ξ hξ u' Ψ htie' hS ⟨g z₁, hwreg⟩ hz₁ (hlev _ hzP) hwclos
  have hback := hTx _ hwG ⟨hwreg, hzP.2⟩ (vec z₁) (hS.regular _ ⟨hwreg, hzP.2⟩ _)
  convert hback using 1
  apply Subtype.ext
  change (z₁ : R.flow.SpaceTime) = ⟨(z₁ : R.flow.SpaceTime).time,
    Ψ _ (vec z₁) (Ψ _ (-vec z₁) (z₁ : R.flow.SpaceTime).point)⟩
  rw [← hS.add _ hzP, add_neg_cancel, hS.zero _ hzP]

end RicciFlow.Bamler.Structure
