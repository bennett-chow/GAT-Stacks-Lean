/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitWindowLevelNbhdSurvivalChildren

/-! # Children of (A): the window component survives the window

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 7131 and 7140–7144. The frozen (A)
`CentredLimitWindowComponentSurvivalStatement` (`CentredLimitWindowLevelNbhdSurvivalChildren.lean`)
is closed by `centredLimitWindowComponentSurvival_of_children` over:

* `windowSurvivorSet x₀` (vocabulary): the regular points lying on a regular chart whose times
  contain the window `(-3/4, -1/2)` and whose time-`-5/8` point lies in the window component
  `S = windowSliceComponent R.flow x₀`. No spacetime coordinate is needed.
* (A-open) `isOpen_windowSurvivorSet`, proved: chart images are open and `S` is open.
* (A-closed) `CentredLimitWindowComponentClosedStatement`, open: a regular window point in the
  closure of `windowSurvivorSet x₀` lies in it. This is where the product structure enters.

The assembly: `x₀` lies in the set (chart `c₀`), the component of the window region through `x₀`
is preconnected, the set is open and relatively closed in the window region, so the component
lies in it; a chart over the window covers `[t, t(z)]` for every window time `t`.

## Why not (A1) invariance and (A2) saturation as separate children

Both would quantify over one `ℝ²`-action on the window region; as two existential children they
would obtain it twice. Defining it needs a spacetime `y∞` (none exists in the tree: the
`CoordinateLimit` of `LimitFromStrongSplitting.lean` is slice-wise, and the glued maps of
`LimitRowSpacetime*` carry no coordinates). The open/closed split needs no new coordinate, and
the `ℝ²`-invariance and saturation are the route of (A-closed).

## Refutation of (A-closed)

Given (A-open), (A-closed) is equivalent to (A) on the component, so the compiled toy
`Checks/ClaudeC/NbhdSurvivalToyRefute001.lean` refutes it without the product structure: there
the window component contains the points `(0, 0, r, 0)` near the level set that die before
`-3/4`, so the survivor set is open but not relatively closed.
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

/-! ## The survivor set and (A-open), proved -/

section Survivor

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- **The window survivors of `S`**: the regular points `z = c'(b', τ)` on a regular chart `c'`
whose times contain the window `(-3/4, -1/2)` and whose point `c'(b', -5/8)` lies in the window
component `S = windowSliceComponent F x₀`. -/
def windowSurvivorSet (x₀ : SliceManifold F (-5 / 8) 4) : Set F.regularPart :=
  {z | ∃ (c' : F.RegularChart) (b' : c'.Carrier) (τ : c'.times) (h₂ : (-5 / 8 : ℝ) ∈ c'.times)
    (x : windowSliceComponent F x₀), Ioo (-3 / 4 : ℝ) (-1 / 2) ⊆ c'.times ∧
      c'.toSpaceTime (b', τ) = (z : F.SpaceTime) ∧
      c'.toSpaceTime (b', ⟨-5 / 8, h₂⟩) =
        (((x : SliceManifold F (-5 / 8) 4) : F.regularPart) : F.SpaceTime)}

/-- **(A-open) The window survivors form an open set**: with `z = c'(b', τ)`, the image under
`c'` of `B × times`, `B` the open set of `b` with `c'(b, -5/8) ∈ S`, is an open neighbourhood of
`z` of survivors. -/
theorem isOpen_windowSurvivorSet (x₀ : SliceManifold F (-5 / 8) 4) :
    IsOpen (windowSurvivorSet x₀) := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨c', b', τ, h₂, x, hI, hz, hx⟩
  have h58 : (-5 / 8 : ℝ) ∈ c'.openTimes := mem_openTimes_of_window c' hI
  have hd : c'.dim = 4 :=
    SliceManifold.dim_eq_of_toSpaceTime_eq (x : SliceManifold F (-5 / 8) 4) c' h₂ hx
  set B : Set c'.Carrier :=
    c'.toSliceManifold h58 hd ⁻¹' ((windowSliceComponent F x₀ : Opens _) : Set _)
  have hB : IsOpen B :=
    (windowSliceComponent F x₀).isOpen.preimage (c'.continuous_toSliceManifold h58 hd)
  have hbB : b' ∈ B := by
    have : c'.toSliceManifold h58 hd b' = (x : SliceManifold F (-5 / 8) 4) :=
      SliceManifold.ext (Subtype.ext hx)
    change c'.toSliceManifold h58 hd b' ∈ ((windowSliceComponent F x₀ : Opens _) : Set _)
    rw [this]
    exact x.2
  have hV : IsOpen (c'.toSpaceTime '' (B ×ˢ univ)) :=
    c'.isOpenEmbedding_toSpaceTime.isOpenMap _ (hB.prod isOpen_univ)
  refine Filter.mem_of_superset ((hV.preimage continuous_subtype_val).mem_nhds
    ⟨(b', τ), ⟨hbB, mem_univ _⟩, hz⟩) ?_
  rintro z' ⟨⟨b'', τ'⟩, ⟨hb'', -⟩, hz'⟩
  exact ⟨c', b'', τ', h₂, ⟨c'.toSliceManifold h58 hd b'', hb''⟩, hI, hz', rfl⟩

end Survivor

/-! ## (A-closed), open -/

/-- **Child (A-closed): the window survivors are relatively closed in the window region**
(Bamler III lines 7131, 7140–7144). The binders of (α3a′). A regular point with time in
`(-3/4, -1/2)` in the closure of `windowSurvivorSet x₀` lies in it.

*Truth check.* The survivors lie in the component `K` of the window region through `x₀` (a
chart over the window joins `z` to its point in the connected `S`), and `K` is closed in the
window region (a component of an open subset of the locally connected `ℛ`); in the true limit
`K` is the constant flow `ℛ'⁰ × ℝ²` of lines 7140–7143 (`ℛ_{(-∞,-1/2)} ≅ ℛ' × ℝ²` at line 7131,
`Σ⁰` complete by `hfib` and surviving by `hsurv`), every point of which survives the window with
its time-`-5/8` point in `S`. Route: a limit `z` of survivors `zₖ` has, by the `ℝ²`-splitting,
`zₖ = Ψ_{vₖ}(wₖ)` with `wₖ` on the flow-out of `Σ⁰`, survival is `ℝ²`-invariant, and the flow-out
of the complete `Σ⁰` is closed. False without the product structure
(`Checks/ClaudeC/NbhdSurvivalToyRefute001.lean`). Must not use
`CodimTwoWorldlineEndpointRadiusFloor*` or `SurvivalFloorExit*`. Not vacuous (flat `ℝ⁴`).
Size: over 400; the next split is (i) the spacetime `ℝ²`-action of `y∞` on the window region
with survival invariance, (ii) the closedness of the flow-out of `Σ⁰`. -/
def CentredLimitWindowComponentClosedStatement (E : Type uE) [NormedAddCommGroup E]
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
    ∀ Φ : windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t) ×
        EuclideanSpace ℝ (Fin 2) → windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t),
      Continuous Φ → (∀ x, Φ (x, 0) = x) → (∀ x v w, Φ (Φ (x, v), w) = Φ (x, v + w)) →
      (∀ x v, windowVec yS (Φ (x, v)) = windowVec yS x + v) →
    ∀ z : R.flow.regularPart, ((z : R.flow.SpaceTime).time : ℝ) ∈ Ioo (-3 / 4 : ℝ) (-1 / 2) →
      z ∈ closure (windowSurvivorSet (windowCentrePoint c₀ q₀ hc₀d hc₀t)) →
      z ∈ windowSurvivorSet (windowCentrePoint c₀ q₀ hc₀d hc₀t)

/-! ## The assembly -/

/-- **(A) over (A-closed)**, with (A-open) `isOpen_windowSurvivorSet` proved. -/
theorem centredLimitWindowComponentSurvival_of_children
    (hC : CentredLimitWindowComponentClosedStatement.{u} E) :
    CentredLimitWindowComponentSurvivalStatement.{u} E := by
  intro _ hP161 hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr
    hhe Φ hΦ hΦ0 hadd hshift z₁ hz₁ t ht
  have hcl' := hC hP161 hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀
    hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ
    yS hcl hgr hhe Φ hΦ hΦ0 hadd hshift
  set W : Set R.flow.regularPart :=
    {z | ((z : R.flow.SpaceTime).time : ℝ) ∈ Ioo (-3 / 4 : ℝ) (-1 / 2)}
  set x₀ := windowCentrePoint c₀ q₀ hc₀d hc₀t
  have hwin : Ioo (-3 / 4 : ℝ) (-1 / 2) ⊆ c₀.times := window_subset_Ioo.trans hc₀t
  have hx₀G : ((x₀ : SliceManifold R.flow (-5 / 8) 4) : R.flow.regularPart) ∈
      windowSurvivorSet x₀ :=
    ⟨c₀, q₀, ⟨-5 / 8, hwin ⟨by norm_num, by norm_num⟩⟩, hwin ⟨by norm_num, by norm_num⟩,
      ⟨x₀, windowCentrePoint_mem c₀ q₀ hc₀d hc₀t⟩, hwin, rfl, rfl⟩
  have hx₀W : ((x₀ : SliceManifold R.flow (-5 / 8) 4) : R.flow.regularPart) ∈ W := by
    change ((((x₀ : SliceManifold R.flow (-5 / 8) 4) : R.flow.regularPart) :
      R.flow.SpaceTime).time : ℝ) ∈ Ioo (-3 / 4 : ℝ) (-1 / 2)
    rw [SliceManifold.time_val]
    exact ⟨by norm_num, by norm_num⟩
  have hsub : connectedComponentIn W ((x₀ : SliceManifold R.flow (-5 / 8) 4) :
      R.flow.regularPart) ⊆ windowSurvivorSet x₀ :=
    isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
      (isOpen_windowSurvivorSet x₀) ⟨_, mem_connectedComponentIn hx₀W, hx₀G⟩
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

end RicciFlow.Bamler.Structure
