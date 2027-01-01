/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitWindowLevelChartChildren
import RicciFlow.Bamler.MetricFlow.RegularPartIntrinsicBall

/-! # Children of (κ4a-i): the window component is a constant flow, and point survival

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, line 7131 (the splitting
`ℛ_{(-∞,-1/2)} ≅ ℛ' × ℝ²`, `eq_RR_RR_star_R_n_2`) and lines 7140–7144 ("the component of
`ℛ_{(-3/2,-1)}` that intersects the worldline of `x∞` corresponds to a constant flow"). The frozen
(κ4a-i) `CentredLimitWindowLevelNbhdSurvivalStatement` (`CentredLimitWindowLevelChartChildren.lean`)
is closed by `centredLimitWindowLevelNbhdSurvival_of_children` over:

* (A) `CentredLimitWindowComponentSurvivalStatement` (open, the constant-flow content): every
  point `z` of the connected component, through `x₀ = c₀(q₀, -5/8)`, of the regular points with
  times in `(-3/4, -1/2)` lies on a regular chart over `[t, t(z)]` for every window time `t`.
* (B) point survival, generic and proved here: `exists_regularChart_of_open_survival` (the
  flow-box chart over an open set of `c` whose points survive an open interval) and
  `exists_regularChart_uIcc_of_chart_survival` (a point `c(q₁, s₀)` whose earlier point
  `c(q₁, s)` lies on a chart over `[t'', s]` lies on one chart over `[t, s₀]`, `t > t''`).

The assembly: `-1/2` is an interior time of `c`; for `s` slightly below `-1/2`, the slice
`c(comp(q), s)` and the worldline segment `c₀(q₀, [-5/8, s])` are preconnected sets of regular
window points meeting at `c(q, s) = c₀(q₀, s)` (uniqueness of worldlines from `c(q, -1/2) =
c₀(q₀, -1/2)`), so every `c(q₁, s)`, `q₁ ∈ comp(q)`, lies in the component of (A); (B) then
moves the chart of (A) to time `-1/2`. Times `t ≥ s` are covered by `c` itself.

## Refutation of (A) (`Checks/ClaudeC/NbhdSurvivalToyRefute001.lean`, compiled)

A static toy with one singular point `(0, 0, t + 3/4, 0)` per time satisfies the analogue of
`hsurv` (level points survive) but not (κ4a-i) nor (A): non-level points near `q' = 0` in the
window component die before `-3/4`. The toy is not `ℝ²`-invariant, and with `ℝ²`-invariance
(the splitting) level survival gives survival of every point (`nbhdSurvival_of_invariant`). So
(A) is false without the product structure and its proof must go through line 7131. In the true
limit (A) holds: the component is the constant flow `ℛ'⁰ × ℝ²` of lines 7140–7143 (`Σ⁰`
complete by `hfib`, surviving by `hsurv`, its `ℝ²`-saturation the whole component).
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

/-! ## (B): point survival, generic and proved -/

section PointSurvival

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- A closed interval of chart times whose endpoints are relatively open chart times lies in the
relative interior of the chart interval. -/
private theorem wns_Icc_subset_openTimes (χ : F.RegularChart) {a b : ℝ}
    (hsub : Icc a b ⊆ χ.times) (ha : a ∈ χ.openTimes) (hb : b ∈ χ.openTimes) :
    Icc a b ⊆ χ.openTimes := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h1 | h1
  · exact h1 ▸ ha
  rcases eq_or_lt_of_le ht.2 with h2 | h2
  · exact h2 ▸ hb
  exact ⟨hsub ht, mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset (Icc_mem_nhds h1 h2) hsub)⟩

/-- An open time interval inside the chart interval consists of relatively open chart times. -/
private theorem wns_Ioo_subset_openTimes (χ : F.RegularChart) {a b : ℝ}
    (hsub : Ioo a b ⊆ χ.times) : Ioo a b ⊆ χ.openTimes := fun _ ht =>
  ⟨hsub ht, mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) hsub)⟩

/-- **(B1) The flow-box chart over an open set of a chart** (Bamler II Lemma 9.23). If every
point `c(q₂, s₀)`, `q₂ ∈ U`, of an open set `U` of a regular chart `c` survives until every time
of `(α, β) ∋ s₀`, then `c(q', s₀)`, `q' ∈ U`, lies on one regular chart over `(α, β)`. -/
theorem exists_regularChart_of_open_survival (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hTI : F.TransitionsTimeIndependent) (c : F.RegularChart) {s₀ α β : ℝ}
    (hs₀ : s₀ ∈ c.openTimes) (hαβ : s₀ ∈ Ioo α β) (U : Set c.Carrier) (hU : IsOpen U)
    {q' : c.Carrier} (hq'U : q' ∈ U)
    (hsurv : ∀ q₂ ∈ U, Ioo α β ⊆ (F.regularPartSpacetime hI hIn
      (RegularChart.compatible_toRegularPartChart_of_transitionsTimeIndependent hTI)).survivalTimes
        ((c.toSliceManifold hs₀ rfl q₂ : SliceManifold F s₀ c.dim) : F.regularPart)) :
    ∃ (c'' : F.RegularChart) (b'' : c''.Carrier) (h₁ : s₀ ∈ c''.times),
      Ioo α β ⊆ c''.times ∧ c''.toSpaceTime (b'', ⟨s₀, h₁⟩) = c.toSpaceTime (q', ⟨s₀, hs₀.1⟩) := by
  set hcompat := RegularChart.compatible_toRegularPartChart_of_transitionsTimeIndependent hTI
  have hJI : Ioo α β ⊆ I := fun t ht =>
    (F.regularPartSpacetime hI hIn hcompat).survivalTimes_subset _ (hsurv q' hq'U ht)
  have hJ : ∀ r ∈ Ioo α β, Ioo α β ∈ 𝓝[I] r := fun r hr =>
    mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hr)
  let S : Opens (SliceManifold F s₀ c.dim) :=
    ⟨c.toSliceManifold hs₀ rfl '' U, (c.isOpenEmbedding_toSliceManifold hs₀ rfl).isOpenMap U hU⟩
  have hsurvS : ∀ y ∈ S, Ioo α β ⊆
      (F.regularPartSpacetime hI hIn hcompat).survivalTimes (y : F.regularPart) := by
    rintro _ ⟨q₂, hq₂, rfl⟩
    exact hsurv q₂ hq₂
  refine ⟨RegularChart.flowBox hI hIn hcompat S ordConnected_Ioo hJI hJ hsurvS,
    ⟨c.toSliceManifold hs₀ rfl q', q', hq'U, rfl⟩, hαβ, subset_rfl, ?_⟩
  exact RegularChart.toSpaceTime_flowBox_self hI hIn hcompat S ordConnected_Ioo hJI hJ hsurvS hαβ _

/-- **(B2) Point survival through an earlier chart.** Let `s < s₀` be interior times of a
regular chart `c`, and let `c(q₁, s) = c'(b', s)` for a regular chart `c'` over `[t'', s]`. Then
for every `t ∈ (t'', s₀)` the point `c(q₁, s₀)` lies on one regular chart over `[t, s₀]`: the
points of `c` near `q₁` survive back through `c'` and forward through `c`, and (B1) applies. -/
theorem exists_regularChart_uIcc_of_chart_survival (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hTI : F.TransitionsTimeIndependent) (c : F.RegularChart) {s s₀ t'' : ℝ} (hss₀ : s < s₀)
    (hs : s ∈ interior c.times) (hs₀ : s₀ ∈ interior c.times) (q₁ : c.Carrier)
    (c' : F.RegularChart) (b' : c'.Carrier) (h₁ : s ∈ c'.times) (ht''s : t'' < s)
    (hsub : uIcc t'' s ⊆ c'.times)
    (heq : c'.toSpaceTime (b', ⟨s, h₁⟩) = c.toSpaceTime (q₁, ⟨s, interior_subset hs⟩))
    {t : ℝ} (ht : t ∈ Ioo t'' s₀) :
    ∃ (c'' : F.RegularChart) (b'' : c''.Carrier) (h₂ : s₀ ∈ c''.times),
      uIcc t s₀ ⊆ c''.times ∧
        c''.toSpaceTime (b'', ⟨s₀, h₂⟩) = c.toSpaceTime (q₁, ⟨s₀, interior_subset hs₀⟩) := by
  set hcompat := RegularChart.compatible_toRegularPartChart_of_transitionsTimeIndependent hTI
  set 𝓢 := F.regularPartSpacetime hI hIn hcompat
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hs₀)
  rw [Real.ball_eq_Ioo] at hball
  have hsO : s ∈ c.openTimes :=
    ⟨interior_subset hs, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hs)⟩
  have hs₀O : s₀ ∈ c.openTimes :=
    ⟨interior_subset hs₀, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hs₀)⟩
  have hIccO : Icc s s₀ ⊆ c.openTimes :=
    wns_Icc_subset_openTimes c (c.ordConnected_times.out hsO.1 hs₀O.1) hsO hs₀O
  have hIooO : Ioo (s₀ - ε) (s₀ + ε) ⊆ c.openTimes := wns_Ioo_subset_openTimes c hball
  have hs'O : s ∈ c'.openTimes :=
    RegularChart.mem_openTimes_of_isRegularPoint c' (b', ⟨s, h₁⟩)
      (heq ▸ c.isRegularPoint (q₁, ⟨s, interior_subset hs⟩) hsO.2)
  have hc'O : Ioc t'' s ⊆ c'.openTimes := by
    intro r hr
    rcases eq_or_lt_of_le hr.2 with h | h
    · exact h ▸ hs'O
    · refine wns_Ioo_subset_openTimes c' (fun r' hr' => hsub ?_) ⟨hr.1, h⟩
      rw [uIcc_of_le ht''s.le]
      exact Ioo_subset_Icc_self hr'
  -- the open set `U` of points of `c` whose time-`s` points lie on `c'`
  have hf : Continuous fun q₂ : c.Carrier => c.toSpaceTime (q₂, ⟨s, hsO.1⟩) :=
    c.isOpenEmbedding_toSpaceTime.continuous.comp (continuous_id.prodMk continuous_const)
  set U := (fun q₂ : c.Carrier => c.toSpaceTime (q₂, ⟨s, hsO.1⟩)) ⁻¹' range c'.toSpacetimeChart
  have hU : IsOpen U := c'.toSpacetimeChart.isOpen_range.preimage hf
  have hq₁U : q₁ ∈ U := ⟨(b', ⟨s, hs'O⟩), heq⟩
  have hsurv : ∀ q₂ ∈ U, Ioo t'' (s₀ + ε) ⊆ 𝓢.survivalTimes
      ((c.toSliceManifold hs₀O rfl q₂ : SliceManifold F s₀ c.dim) : F.regularPart) := by
    intro q₂ hq₂
    set y : F.regularPart := SliceManifold.val (c.toSliceManifold hs₀O rfl q₂)
    have hpt : 𝓢.survivalPoint y s₀ = c.toRegularPartChart (q₂, ⟨s₀, hs₀O⟩) := by
      have h := 𝓢.survivalPoint_time y
      have hys : 𝓢.time y = s₀ := rfl
      rw [hys] at h
      exact h.trans rfl
    have hcS : c.openTimes ⊆ 𝓢.survivalTimes y :=
      𝓢.times_subset_survivalTimes (φ := c.toRegularPartChart)
        (show c.toRegularPartChart ∈ 𝓢.atlas from ⟨c, rfl⟩) (c := q₂) hs₀O hpt
    have hps : 𝓢.survivalPoint y s = c.toRegularPartChart (q₂, ⟨s, hsO⟩) :=
      𝓢.survivalPoint_eq_chart_of_mem_times (φ := c.toRegularPartChart)
        (show c.toRegularPartChart ∈ 𝓢.atlas from ⟨c, rfl⟩) hs₀O hpt hsO
    obtain ⟨⟨b₂, τ⟩, hτ⟩ := hq₂
    have hτs : (τ : ℝ) = s := congrArg (fun z : F.SpaceTime => (z.time : ℝ)) hτ
    obtain rfl : τ = ⟨s, hs'O⟩ := Subtype.ext hτs
    have hps' : 𝓢.survivalPoint y s = c'.toRegularPartChart (b₂, ⟨s, hs'O⟩) :=
      hps.trans (Subtype.ext hτ.symm)
    have hc'S : c'.openTimes ⊆ 𝓢.survivalTimes y :=
      𝓢.times_subset_survivalTimes (φ := c'.toRegularPartChart)
        (show c'.toRegularPartChart ∈ 𝓢.atlas from ⟨c', rfl⟩) (c := b₂) hs'O hps'
    intro r hr
    by_cases hrs : r ≤ s
    · exact hc'S (hc'O ⟨hr.1, hrs⟩)
    by_cases hrs₀ : r ≤ s₀
    · exact hcS (hIccO ⟨(not_le.1 hrs).le, hrs₀⟩)
    · exact hcS (hIooO ⟨by linarith [not_le.1 hrs₀], hr.2⟩)
  obtain ⟨c'', b'', h₂, hJ, heq''⟩ := exists_regularChart_of_open_survival hI hIn hTI c hs₀O
    ⟨by linarith [ht.1], by linarith⟩ U hU hq₁U hsurv
  refine ⟨c'', b'', h₂, fun r hr => hJ ?_, heq''⟩
  rw [uIcc_of_le ht.2.le] at hr
  exact ⟨by linarith [ht.1, hr.1], by linarith [hr.2]⟩

end PointSurvival

/-! ## (A): the window component is a constant flow, open -/

/-- **Child (A): every point of the window component survives the window** (Bamler III lines
7131, 7140–7144: the component of `ℛ_{(-3/2,-1)}` meeting the worldline of `x∞` is a constant
flow). The binders of (α3a′). Every regular point `z` in the connected component, through
`x₀ = c₀(q₀, -5/8)`, of the regular points with times in `(-3/4, -1/2)` lies, for every window
time `t`, on a regular chart over `[t, t(z)]`.

*Truth check.* By line 7131, `ℛ_{(-∞,-1/2)} ≅ ℛ' × ℝ²` (`Thm_limit_from_strong_splitting`,
`Prop_eps_reg_codim_2`), with `y∞` the `ℝ²`-coordinate. The level component `Σ⁰` of `q` is
complete (`hfib`) and survives the window (`hsurv`); its time-flows `Σ⁰(t) ≅ ℛ'⁰_t × {0}` are
complete, so `ℛ'⁰ = ⋃ₜ ℛ'⁰_t` is a component of `ℛ'_{window}` and a constant flow, and
`ℛ'⁰ × ℝ²` is the component of the window region through the worldline of `x∞` (that worldline
is `c₀(q₀, ·)`, and `c(q, -1/2) = c₀(q₀, -1/2)` is the limit `x∞` of `hconv`). Every point of a
constant flow survives the whole window. False without the product structure:
`Checks/ClaudeC/NbhdSurvivalToyRefute001.lean`. Must not use
`CodimTwoWorldlineEndpointRadiusFloor*` or `SurvivalFloorExit*`. Not vacuous (flat `ℝ⁴`).
Size: over 400; split along the splitting (the `ℝ²`-saturation of `Σ⁰` is open and closed in
the window region, and survival is `ℝ²`-invariant). -/
def CentredLimitWindowComponentSurvivalStatement (E : Type uE) [NormedAddCommGroup E]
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
    ∀ z ∈ connectedComponentIn {z : R.flow.regularPart |
        ((z : R.flow.SpaceTime).time : ℝ) ∈ Ioo (-3 / 4 : ℝ) (-1 / 2)}
        ((windowCentrePoint c₀ q₀ hc₀d hc₀t : SliceManifold R.flow (-5 / 8) 4) :
          R.flow.regularPart),
      ∀ t ∈ Ioo (-3 / 4 : ℝ) (-1 / 2),
        ∃ (c' : R.flow.RegularChart) (b' : c'.Carrier)
          (h₁ : ((z : R.flow.SpaceTime).time : ℝ) ∈ c'.times),
          uIcc t ((z : R.flow.SpaceTime).time : ℝ) ⊆ c'.times ∧
            c'.toSpaceTime (b', ⟨_, h₁⟩) = z

/-! ## The assembly -/

/-- **(κ4a-i) over (A)**, with the point survival (B) proved. -/
theorem centredLimitWindowLevelNbhdSurvival_of_children
    (hA : CentredLimitWindowComponentSurvivalStatement.{u} E) :
    CentredLimitWindowLevelNbhdSurvivalStatement.{u} E := by
  intro _ hP161 hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr
    hhe Φ hΦ hΦ0 hadd hshift q' hq' _ _
  have hcomp := hA hP161 hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀
    hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ
    yS hcl hgr hhe Φ hΦ hΦ0 hadd hshift
  have hTI : R.flow.TransitionsTimeIndependent :=
    (hlim.2.2.2.1 (Iic 0) Subset.rfl).concentrated.transitionsTimeIndependent
  have hI : R.times.OrdConnected := by
    rw [hlim.2.1]
    exact ordConnected_Iic
  have hIn : R.times.Nontrivial := by
    rw [hlim.2.1]
    exact ⟨-1, by norm_num, 0, by norm_num, by norm_num⟩
  -- an interior time `s` of `c` slightly before `-1/2`
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hint)
  rw [Real.ball_eq_Ioo] at hball
  set s : ℝ := -1 / 2 - min (ε / 2) (1 / 16) with hsdef
  have hm1 : min (ε / 2) (1 / 16) ≤ ε / 2 := min_le_left _ _
  have hm2 : min (ε / 2) (1 / 16) ≤ 1 / 16 := min_le_right _ _
  have hm0 : 0 < min (ε / 2) (1 / 16) := lt_min (by linarith) (by norm_num)
  have hsc : Ioo (-1 / 2 - ε) (-1 / 2 + ε) ⊆ c.times := hball
  have hsI : s ∈ interior c.times :=
    interior_maximal hsc isOpen_Ioo ⟨by linarith, by linarith⟩
  have hsO : s ∈ c.openTimes :=
    ⟨interior_subset hsI, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hsI)⟩
  refine ⟨connectedComponent q, ?_, hq', fun q₁ hq₁ t ht => ?_⟩
  · have : LocallyConnectedSpace c.Carrier :=
      ChartedSpace.locallyConnectedSpace (H := EuclideanSpace ℝ (Fin c.dim)) (M := c.Carrier)
    exact isOpen_connectedComponent
  by_cases hts : s ≤ t
  · refine ⟨c, q₁, hq, fun r hr => hsc ?_, rfl⟩
    rw [uIcc_of_le ht.2.le] at hr
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hts' : t < s := not_le.1 hts
  -- the time-`s` slice of the component of `q` lies in the window component
  set W : Set R.flow.regularPart :=
    {z | ((z : R.flow.SpaceTime).time : ℝ) ∈ Ioo (-3 / 4 : ℝ) (-1 / 2)}
  let g : c.Carrier → R.flow.regularPart := fun q₂ =>
    ⟨c.toSpaceTime (q₂, ⟨s, hsO.1⟩), c.isRegularPoint (q₂, ⟨s, hsO.1⟩) hsO.2⟩
  have hg : Continuous g :=
    (c.isOpenEmbedding_toSpaceTime.continuous.comp
      (continuous_id.prodMk continuous_const)).subtype_mk _
  have hc₀I : ∀ τ ∈ Icc (-5 / 8 : ℝ) s, τ ∈ c₀.openTimes := fun τ hτ =>
    wns_Ioo_subset_openTimes c₀ hc₀t ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  let g₀ : Icc (-5 / 8 : ℝ) s → R.flow.regularPart := fun τ =>
    ⟨c₀.toSpaceTime (q₀, ⟨τ, (hc₀I τ τ.2).1⟩), c₀.isRegularPoint _ (hc₀I τ τ.2).2⟩
  have hg₀ : Continuous g₀ :=
    (c₀.isOpenEmbedding_toSpaceTime.continuous.comp
      (continuous_const.prodMk (continuous_subtype_val.subtype_mk _))).subtype_mk _
  have hs58 : (-5 / 8 : ℝ) ≤ s := by linarith
  have hK₀ : IsPreconnected (range g₀) := by
    have : PreconnectedSpace (Icc (-5 / 8 : ℝ) s) := Subtype.preconnectedSpace isPreconnected_Icc
    exact isPreconnected_range hg₀
  have hK : IsPreconnected (g '' connectedComponent q) :=
    isPreconnected_connectedComponent.image _ hg.continuousOn
  -- `c(q, s) = c₀(q₀, s)`, by uniqueness of worldlines
  have hcIcc : Icc s (-1 / 2) ⊆ c.openTimes :=
    fun τ hτ => wns_Ioo_subset_openTimes c hsc ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hc₀Icc : Icc s (-1 / 2) ⊆ c₀.openTimes :=
    fun τ hτ => wns_Ioo_subset_openTimes c₀ hc₀t ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hqs : c.toSpaceTime (q, ⟨s, hsO.1⟩) = c₀.toSpaceTime (q₀, ⟨s, (hc₀Icc ⟨le_rfl,
      by linarith⟩).1⟩) :=
    RegularChart.toSpaceTime_eq_of_transitionsTimeIndependent hTI c c₀ hcIcc hc₀Icc
      ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩ hx
  have hcommon : g q = g₀ ⟨s, hs58, le_rfl⟩ := Subtype.ext hqs
  have hpre : IsPreconnected (g '' connectedComponent q ∪ range g₀) :=
    hK.union (g q) ⟨q, mem_connectedComponent, rfl⟩ (hcommon ▸ ⟨⟨s, hs58, le_rfl⟩, rfl⟩) hK₀
  have hW : g '' connectedComponent q ∪ range g₀ ⊆ W := by
    rintro _ (⟨q₂, -, rfl⟩ | ⟨τ, rfl⟩)
    · change s ∈ Ioo (-3 / 4 : ℝ) (-1 / 2)
      exact ⟨by linarith, by linarith⟩
    · change (τ : ℝ) ∈ Ioo (-3 / 4 : ℝ) (-1 / 2)
      exact ⟨by linarith [τ.2.1], by linarith [τ.2.2]⟩
  have hx₀ : ((windowCentrePoint c₀ q₀ hc₀d hc₀t : SliceManifold R.flow (-5 / 8) 4) :
      R.flow.regularPart) = g₀ ⟨-5 / 8, le_rfl, hs58⟩ := rfl
  have hz₁ : g q₁ ∈ connectedComponentIn W
      ((windowCentrePoint c₀ q₀ hc₀d hc₀t : SliceManifold R.flow (-5 / 8) 4) :
        R.flow.regularPart) := by
    rw [hx₀]
    exact hpre.subset_connectedComponentIn (Or.inr ⟨_, rfl⟩) hW (Or.inl ⟨q₁, hq₁, rfl⟩)
  -- the chart of (A) at an earlier time, moved to `-1/2` by (B)
  obtain ⟨c', b', h₁, hsub, heq⟩ := hcomp (g q₁) hz₁ ((t + -3 / 4) / 2)
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact exists_regularChart_uIcc_of_chart_survival hI hIn hTI c (by linarith) hsI hint q₁ c' b'
    h₁ (by linarith [ht.1]) hsub heq ⟨by linarith [ht.1], ht.2⟩

end RicciFlow.Bamler.Structure
