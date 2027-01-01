/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredWindowLevelFlowOutMeetGenSplit

/-! # Child (LC-Gen) of (M-Gen): split over the projected hit set

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7137–7143 (`Σ⁰_∞(t) ↔ ℛ'⁰_t × {0}`, `ℛ'⁰_t` a component). Target: the open (LC-Gen)
`CentredWindowLevelCarrierComponentStatementGen` (`CentredWindowLevelFlowOutMeetGenSplit.lean`,
J377), job J391. Lean times are the paper's halved.

## Which connectedness is used

The level part `comp(q) ∩ {yinf = 0}` of the carrier component may a priori be disconnected,
so the clopen argument does NOT run in it. It runs in `comp(q)` ITSELF (connected): fix a window
time `t₁` with `[t₁, -1/2]` inside the open times of `c` (`hint`), and project every carrier point
to the level slice, `P(x) = Ψ_{-u'(z)}(z)` with `z = c(x, t₁)` (`windowLevelProjGen`). The hit set
`G = {x | P(x) lies on the worldline over [t₁, -1/2] of some σ ∈ Σ⁰}`
(`windowLevelCarrierHitGen`) is

* (LC-o-Gen) open in the carrier, and
* (LC-c-Gen) closed inside `comp(q)`;

it contains `q`, so `comp(q) ⊆ G`. A level point `q' ∈ comp(q)` has `u'(c(q', t₁)) = yinf(q') = 0`
(time link SR-3), so `P(q') = c(q', t₁)`, and worldline uniqueness on `[t₁, -1/2]` gives
`c(σ, -1/2) = c(q', -1/2)`. This glue, `centredWindowLevelCarrierComponentGen_of_children`, is
PROVED over SR-3 + (LC-o-Gen) + (LC-c-Gen).

Both (LC-o-Gen) and (LC-c-Gen) are PROVED here over ONE local child (LC-l-Gen)
`CentredWindowLevelCarrierLocalStatementGen` (local level transport near a hit point), the latter
also over the (i)-branch (AC-L-i-Gen) `CentredWindowLevelFlowOutClosedStatementGen` (closed over
SB-A by `centredWindowLevelFlowOutClosedGen_of_bounded`). Final:
`centredWindowLevelCarrierComponentGen_of_local`: (LC-Gen) ⇐ SR-3 + SB-A + (LC-l-Gen).

Not used: (A-Gen), (AC-L-Gen), (AC-L-ii-Gen), (ii-b-Gen), (M-Gen), (κ4-Gen), `hLim`,
`CanonicalSplittingRegularity`, curvature decay, `hstar`, B1, `NashRowOriginalRadius*`.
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

/-! ## The projection and the hit set -/

section Hit

variable {I : Set ℝ} {F : MetricFlow.{u} I} {k : ℕ}

/-- **The level projection at time `t₁`**: `P(x) = Ψ_{-u'(z)}(z)` with `z = c(x, t₁)`. -/
def windowLevelProjGen (c : F.RegularChart) (u' : Fin k → F.SpaceTime → ℝ)
    (Ψ : ∀ t : I, EuclideanSpace ℝ (Fin k) → F.Slice t → F.Slice t) {t₁ : ℝ}
    (ht₁ : t₁ ∈ c.times) (x : c.Carrier) : F.SpaceTime :=
  pastSliceActionPointGen Ψ (-windowVecGen u' (c.toSpaceTime (x, ⟨t₁, ht₁⟩)))
    (c.toSpaceTime (x, ⟨t₁, ht₁⟩))

/-- **The hit set `G(t₁)`**: carrier points `x` whose projection `P(x)` is the time-`t₁` point of a
regular chart worldline over `[t₁, -1/2]` ending at `c(σ, -1/2)` for some `σ ∈ Σ⁰`. -/
def windowLevelCarrierHitGen (c : F.RegularChart) (hq : (-1 / 2 : ℝ) ∈ c.times) (q : c.Carrier)
    (yinf : Fin k → c.Carrier → ℝ) (u' : Fin k → F.SpaceTime → ℝ)
    (Ψ : ∀ t : I, EuclideanSpace ℝ (Fin k) → F.Slice t → F.Slice t) {t₁ : ℝ}
    (ht₁ : t₁ ∈ c.times) : Set c.Carrier :=
  {x | ∃ σ ∈ windowLevelComponentGen c q yinf, ∃ (c'' : F.RegularChart) (b : c''.Carrier)
    (ht : t₁ ∈ c''.times) (h₁ : (-1 / 2 : ℝ) ∈ c''.times), Icc t₁ (-1 / 2) ⊆ c''.times ∧
    c''.toSpaceTime (b, ⟨-1 / 2, h₁⟩) = c.toSpaceTime (σ, ⟨-1 / 2, hq⟩) ∧
    c''.toSpaceTime (b, ⟨t₁, ht⟩) = windowLevelProjGen c u' Ψ ht₁ x}

/-- A chart point at an open time before `-1/2` lies in `ℛ_{<-1/2}`. -/
theorem regularChart_mem_pastRegularPart (c : F.RegularChart) {t₁ : ℝ} (ht₁ : t₁ ∈ c.times)
    (ho : t₁ ∈ c.openTimes) (hlt : t₁ < -1 / 2) (x : c.Carrier) :
    c.toSpaceTime (x, ⟨t₁, ht₁⟩) ∈ pastRegularPart F :=
  ⟨c.isRegularPoint _ ho.2, hlt⟩

/-- The projection is continuous when `t₁` is an open time before `-1/2`. -/
theorem continuous_windowLevelProjGen (c : F.RegularChart) {u' : Fin k → F.SpaceTime → ℝ}
    {Ψ : ∀ t : I, EuclideanSpace ℝ (Fin k) → F.Slice t → F.Slice t}
    (hS : IsPastSpacetimeSplittingGen F u' Ψ) {t₁ : ℝ} (ht₁ : t₁ ∈ c.times)
    (ho : t₁ ∈ c.openTimes) (hlt : t₁ < -1 / 2) :
    Continuous (windowLevelProjGen c u' Ψ ht₁) := by
  have hvc : ContinuousOn (windowVecGen u') (pastRegularPart F) :=
    (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin k => ℝ)).comp_continuousOn
      (continuousOn_pi.2 fun a => hS.continuousOn_coord a)
  have hgc : ContinuousOn (fun x => pastSliceActionPointGen Ψ (-windowVecGen u' x) x)
      (pastRegularPart F) :=
    hS.continuousOn.comp (hvc.neg.prodMk continuousOn_id) fun x hx => ⟨mem_univ _, hx⟩
  have hz : Continuous fun x : c.Carrier => c.toSpaceTime (x, ⟨t₁, ht₁⟩) :=
    c.isOpenEmbedding_toSpaceTime.continuous.comp (by fun_prop)
  exact hgc.comp_continuous hz (regularChart_mem_pastRegularPart c ht₁ ho hlt)

/-- The projection fixes a point with `u' = 0`. -/
theorem windowLevelProjGen_eq_self (c : F.RegularChart) {u' : Fin k → F.SpaceTime → ℝ}
    {Ψ : ∀ t : I, EuclideanSpace ℝ (Fin k) → F.Slice t → F.Slice t}
    (hS : IsPastSpacetimeSplittingGen F u' Ψ) {t₁ : ℝ} (ht₁ : t₁ ∈ c.times)
    (ho : t₁ ∈ c.openTimes) (hlt : t₁ < -1 / 2) (x : c.Carrier)
    (hu : ∀ a, u' a (c.toSpaceTime (x, ⟨t₁, ht₁⟩)) = 0) :
    windowLevelProjGen c u' Ψ ht₁ x = c.toSpaceTime (x, ⟨t₁, ht₁⟩) := by
  have h0 : windowVecGen u' (c.toSpaceTime (x, ⟨t₁, ht₁⟩)) = 0 := by
    ext a
    simp [windowVecGen, hu a]
  unfold windowLevelProjGen
  rw [h0, neg_zero]
  change (⟨(c.toSpaceTime (x, ⟨t₁, ht₁⟩)).time, Ψ (c.toSpaceTime (x, ⟨t₁, ht₁⟩)).time 0
    (c.toSpaceTime (x, ⟨t₁, ht₁⟩)).point⟩ : F.SpaceTime) = _
  rw [hS.zero _ (regularChart_mem_pastRegularPart c ht₁ ho hlt x)]

/-- A window time `t₁` with `[t₁, -1/2]` inside the open times of `c`. -/
theorem exists_windowTime_Icc_openTimes (c : F.RegularChart)
    (hint : (-1 / 2 : ℝ) ∈ interior c.times) :
    ∃ t₁ ∈ Ioo (-3 / 4 : ℝ) (-1 / 2), Icc t₁ (-1 / 2) ⊆ c.openTimes := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  have hm : 0 < min (ε / 2) (1 / 8) := lt_min (half_pos hε) (by norm_num)
  have hm₁ : min (ε / 2) (1 / 8) ≤ ε / 2 := min_le_left _ _
  have hm₂ : min (ε / 2) (1 / 8) ≤ 1 / 8 := min_le_right _ _
  refine ⟨-1 / 2 - min (ε / 2) (1 / 8), ⟨by linarith, by linarith⟩, fun t ht => ?_⟩
  have htb : t ∈ Metric.ball (-1 / 2 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  exact ⟨hball htb, mem_nhdsWithin_of_mem_nhds
    (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds htb) hball)⟩

end Hit

/-! ## The children -/

/-- **Child (LC-o-Gen): the hit set is open** (Bamler III lines 7142–7143). Under the binders of
(LC-Gen), for a window time `t₁` with `[t₁, -1/2]` inside the open times of `c`, the hit set
`G(t₁)` is open in the carrier.

*TeX.* `Σ⁰_∞(t) ↔ ℛ'⁰_t × {0}` is a local correspondence (line 7142).
*Why true.* Proved below over (LC-l-Gen) (`centredWindowLevelCarrierHitOpenGen_of_local`): the
local level transport near `x ∈ G` gives a preconnected level set `L ∋ σ`, so `L ⊆ Σ⁰`.
*Size.* Proved, 20 lines. -/
def CentredWindowLevelCarrierHitOpenStatementGen (E : Type uE) [NormedAddCommGroup E]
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
    ∀ (t₁ : ℝ) (ht₁ : t₁ ∈ c.times), t₁ ∈ Ioo (-3 / 4 : ℝ) (-1 / 2) →
      Icc t₁ (-1 / 2) ⊆ c.openTimes →
      IsOpen (windowLevelCarrierHitGen c hq q yinf u' Ψ ht₁)

/-- **Child (LC-c-Gen): the hit set is closed in `comp(q)`** (Bamler III lines 7137–7143,
`Σ⁰_∞` complete). Under the binders of (LC-Gen), for a window time `t₁` as in (LC-o-Gen), a point
of `comp(q)` in the closure of `G(t₁)` lies in `G(t₁)`.

*TeX.* "`Σ⁰_∞` is complete" (line 7141).
*Why true.* Proved below over (AC-L-i-Gen) and (LC-l-Gen)
(`centredWindowLevelCarrierHitClosedGen_of_local`): `P(x)` is a limit of flow-out points, hence
in the flow-out from some level `q'' ∈ comp(q)` (AC-L-i-Gen); the local level transport at `x`
along the chart of `q''` gives a preconnected level set `L ∋ q''` meeting `Σ⁰` (at a nearby
`x' ∈ G`, worldline uniqueness and injectivity of `c`), so `q'' ∈ Σ⁰`. *Size.* Proved, 60 lines. -/
def CentredWindowLevelCarrierHitClosedStatementGen (E : Type uE) [NormedAddCommGroup E]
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
    ∀ (t₁ : ℝ) (ht₁ : t₁ ∈ c.times), t₁ ∈ Ioo (-3 / 4 : ℝ) (-1 / 2) →
      Icc t₁ (-1 / 2) ⊆ c.openTimes →
      closure (windowLevelCarrierHitGen c hq q yinf u' Ψ ht₁) ∩ connectedComponent q ⊆
        windowLevelCarrierHitGen c hq q yinf u' Ψ ht₁

/-- **Child (LC-l-Gen): local level transport** (Bamler III line 7142, `Σ⁰_∞(t) ↔ ℛ'⁰_t × {0}`
locally). Under the binders of (LC-Gen), for a window time `t₁` as in (LC-o-Gen): if `P(x)` is
`c'(b, t₁)` for a regular chart `c'` over `[t₁, -1/2]` with `c'(b, -1/2) = c(σ₀, -1/2)`, then
some neighbourhood `V` of `x` and some preconnected set `L ∋ σ₀` of level points of `c` are such
that every `x'' ∈ V` has `P(x'') = c'(b'', t₁)` and `c'(b'', -1/2) = c(σ'', -1/2)` with `σ'' ∈ L`.

*TeX.* Line 7142: the backward worldlines identify `Σ⁰_∞(t)` with `ℛ'⁰_t × {0}` locally.
*Why true.* `P` is continuous (`continuous_windowLevelProjGen`); the images of `c'` and of
`c(·, -1/2)` are open (`isOpenEmbedding_toSpaceTime`), so on a connected open `V ∋ x`
(the carrier is locally connected) `P(x'') = c'(β(x''), t₁)` and `c'(β(x''), -1/2) =
c(f(x''), -1/2)` with `β`, `f` continuous (inverses of open embeddings, time component `t₁`
resp. `-1/2`), `f(x) = σ₀` (injectivity of `c'` and `c`). Take `L = f(V)`, preconnected; the time
link SR-3 along `c'` gives `yinf(f(x'')) = u'(P(x'')) = 0` (`shift`). No `hfib`, no (A-Gen).
*Size.* 100–150. -/
def CentredWindowLevelCarrierLocalStatementGen (E : Type uE) [NormedAddCommGroup E]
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
    ∀ (t₁ : ℝ) (ht₁ : t₁ ∈ c.times), t₁ ∈ Ioo (-3 / 4 : ℝ) (-1 / 2) →
      Icc t₁ (-1 / 2) ⊆ c.openTimes →
    ∀ (x : c.Carrier) (c' : R.flow.RegularChart) (b : c'.Carrier) (ht : t₁ ∈ c'.times)
      (h₁ : (-1 / 2 : ℝ) ∈ c'.times) (σ₀ : c.Carrier), Icc t₁ (-1 / 2) ⊆ c'.times →
      c'.toSpaceTime (b, ⟨-1 / 2, h₁⟩) = c.toSpaceTime (σ₀, ⟨-1 / 2, hq⟩) →
      c'.toSpaceTime (b, ⟨t₁, ht⟩) = windowLevelProjGen c u' Ψ ht₁ x →
      ∃ V ∈ 𝓝 x, ∃ L : Set c.Carrier, IsPreconnected L ∧ σ₀ ∈ L ∧
        L ⊆ {q' | ∀ a, yinf a q' = 0} ∧ ∀ x'' ∈ V, ∃ σ ∈ L, ∃ b'' : c'.Carrier,
          c'.toSpaceTime (b'', ⟨-1 / 2, h₁⟩) = c.toSpaceTime (σ, ⟨-1 / 2, hq⟩) ∧
          c'.toSpaceTime (b'', ⟨t₁, ht⟩) = windowLevelProjGen c u' Ψ ht₁ x''

/-! ## The glues, proved -/

/-- A preconnected level set through a point of `Σ⁰` lies in `Σ⁰`. -/
theorem subset_windowLevelComponentGen {I : Set ℝ} {F : MetricFlow.{u} I} {k : ℕ}
    (c : F.RegularChart) (q : c.Carrier) (yinf : Fin k → c.Carrier → ℝ) {L : Set c.Carrier}
    {σ : c.Carrier} (hL : IsPreconnected L) (hσL : σ ∈ L)
    (hL0 : L ⊆ {q' | ∀ a, yinf a q' = 0}) (hσ : σ ∈ windowLevelComponentGen c q yinf) :
    L ⊆ windowLevelComponentGen c q yinf := by
  have hσ' : σ ∈ connectedComponentIn {q' : c.Carrier | ∀ a, yinf a q' = 0} q := hσ
  unfold windowLevelComponentGen
  rw [connectedComponentIn_eq hσ']
  exact hL.subset_connectedComponentIn hσL hL0

/-- **(LC-Gen) over the time link (SR-3-Gen), (LC-o-Gen) and (LC-c-Gen).** `G(t₁)` is open,
closed in the connected `comp(q)` and contains `q`, so `comp(q) ⊆ G(t₁)`; a level `q'` is its own
projection (time link), and worldline uniqueness on `[t₁, -1/2]` ends the hit worldline at
`c(q', -1/2)`. -/
theorem centredWindowLevelCarrierComponentGen_of_children {n : ℕ}
    (hTL : CentredWindowTimeLinkStatementGen.{u} E n)
    (hO : CentredWindowLevelCarrierHitOpenStatementGen.{u} E n)
    (hC : CentredWindowLevelCarrierHitClosedStatementGen.{u} E n) :
    CentredWindowLevelCarrierComponentStatementGen.{u} E n := by
  intro _ hP161 hdim h2n _ A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr
    hhe ξ hξ u' Ψ htie' hS q' hq'c hq'0
  have hTI : R.flow.TransitionsTimeIndependent :=
    (hlim.2.2.2.1 (Iic 0) Subset.rfl).concentrated.transitionsTimeIndependent
  obtain ⟨t₁, ht₁w, hIo⟩ := exists_windowTime_Icc_openTimes c hint
  have hIc : Icc t₁ (-1 / 2) ⊆ c.times := fun t ht => (hIo ht).1
  have ht₁ : t₁ ∈ c.times := hIc ⟨le_rfl, ht₁w.2.le⟩
  have ho₁ : t₁ ∈ c.openTimes := hIo ⟨le_rfl, ht₁w.2.le⟩
  have ho₂ : (-1 / 2 : ℝ) ∈ c.openTimes := hIo ⟨ht₁w.2.le, le_rfl⟩
  have hfix : ∀ x : c.Carrier, (∀ a, yinf a x = 0) →
      windowLevelProjGen c u' Ψ ht₁ x = c.toSpaceTime (x, ⟨t₁, ht₁⟩) := fun x hx0 =>
    windowLevelProjGen_eq_self c hS ht₁ ho₁ ht₁w.2 x fun a => by
      rw [hTL hP161 hdim h2n A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
        hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl
        hgr hhe ξ hξ u' Ψ htie' hS x c x t₁ ht₁ hq ht₁w hIc rfl a]
      exact hx0 a
  have hqG : q ∈ windowLevelCarrierHitGen c hq q yinf u' Ψ ht₁ :=
    ⟨q, mem_connectedComponentIn hzero, c, q, ht₁, hq, hIc, rfl, (hfix q hzero).symm⟩
  have hGo := hO hP161 hdim h2n A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr
    hhe ξ hξ u' Ψ htie' hS t₁ ht₁ ht₁w hIo
  have hGc := hC hP161 hdim h2n A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr
    hhe ξ hξ u' Ψ htie' hS t₁ ht₁ ht₁w hIo
  have hsub : connectedComponent q ⊆ windowLevelCarrierHitGen c hq q yinf u' Ψ ht₁ := by
    refine isPreconnected_connectedComponent.subset_left_of_subset_union hGo
      isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure)
      (fun x hx => ?_) ⟨q, mem_connectedComponent, hqG⟩
    by_cases hxc : x ∈ closure (windowLevelCarrierHitGen c hq q yinf u' Ψ ht₁)
    · exact Or.inl (hGc ⟨hxc, hx⟩)
    · exact Or.inr hxc
  obtain ⟨σ, hσ, c'', b, ht, h₁, hI'', hb1, hbt⟩ := hsub hq'c
  rw [hfix q' hq'0] at hbt
  have hreg₁ : R.flow.IsRegularPoint (c''.toSpaceTime (b, ⟨t₁, ht⟩)) := by
    rw [hbt]
    exact c.isRegularPoint _ ho₁.2
  have hreg₂ : R.flow.IsRegularPoint (c''.toSpaceTime (b, ⟨-1 / 2, h₁⟩)) := by
    rw [hb1]
    exact c.isRegularPoint _ ho₂.2
  have e := regularChart_worldline_eq_of_eq hTI c'' c (a := t₁) (b := -1 / 2) hI'' hIc
    (RegularChart.mem_openTimes_of_isRegularPoint c'' (b, ⟨t₁, ht⟩) hreg₁)
    (RegularChart.mem_openTimes_of_isRegularPoint c'' (b, ⟨-1 / 2, h₁⟩) hreg₂) ho₁ ho₂
    (p := b) (q := q') (s₀ := t₁) (s₁ := -1 / 2) ⟨le_rfl, ht₁w.2.le⟩ ⟨ht₁w.2.le, le_rfl⟩ hbt
  exact ⟨σ, hσ, hb1.symm.trans e⟩

/-- **(LC-o-Gen) over (LC-l-Gen).** Near `x ∈ G(t₁)` (hit from `σ ∈ Σ⁰` along `c''`), the local
transport gives `V ∋ x` and a preconnected level `L ∋ σ`, so `L ⊆ Σ⁰` and `V ⊆ G(t₁)`. -/
theorem centredWindowLevelCarrierHitOpenGen_of_local {n : ℕ}
    (hL : CentredWindowLevelCarrierLocalStatementGen.{u} E n) :
    CentredWindowLevelCarrierHitOpenStatementGen.{u} E n := by
  intro _ hP161 hdim h2n _ A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr
    hhe ξ hξ u' Ψ htie' hS t₁ ht₁ ht₁w hIo
  refine isOpen_iff_mem_nhds.2 fun x hxG => ?_
  obtain ⟨σ, hσ, c'', b, ht, h₁, hI'', hb1, hbt⟩ := hxG
  obtain ⟨V, hV, L, hLc, hσL, hL0, hVL⟩ := hL hP161 hdim h2n A X y s p B δ D h Y hent φ R C hlim
    hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv
    Lc hreach ψ hψ yS hcl hgr hhe ξ hξ u' Ψ htie' hS t₁ ht₁ ht₁w hIo x c'' b ht h₁ σ hI'' hb1 hbt
  have hLsub := subset_windowLevelComponentGen c q yinf hLc hσL hL0 hσ
  refine Filter.mem_of_superset hV fun x'' hx'' => ?_
  obtain ⟨σ'', hσ''L, b'', e₁, e₂⟩ := hVL x'' hx''
  exact ⟨σ'', hLsub hσ''L, c'', b'', ht, h₁, hI'', e₁, e₂⟩

/-- **(LC-c-Gen) over (AC-L-i-Gen) and (LC-l-Gen).** For `x ∈ comp(q) ∩ closure G(t₁)`, `P(x)` is in
the closure of the flow-out, hence in the flow-out from a level `q'' ∈ comp(q)` along a chart
`c'` (AC-L-i-Gen). The local transport at `x` along `c'` gives `V ∋ x` and a preconnected level
`L ∋ q''`; a point `x' ∈ V ∩ G(t₁)` hit from `σ' ∈ Σ⁰` is also transported from some `σ'' ∈ L`,
and worldline uniqueness with injectivity of `c` gives `σ' = σ''`, so `L ⊆ Σ⁰` and `q'' ∈ Σ⁰`. -/
theorem centredWindowLevelCarrierHitClosedGen_of_local {n : ℕ}
    (hAC : CentredWindowLevelFlowOutClosedStatementGen.{u} E n)
    (hL : CentredWindowLevelCarrierLocalStatementGen.{u} E n) :
    CentredWindowLevelCarrierHitClosedStatementGen.{u} E n := by
  intro _ hP161 hdim h2n _ A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr
    hhe ξ hξ u' Ψ htie' hS t₁ ht₁ ht₁w hIo x hxG
  obtain ⟨hxcl, -⟩ := hxG
  have hTI : R.flow.TransitionsTimeIndependent :=
    (hlim.2.2.2.1 (Iic 0) Subset.rfl).concentrated.transitionsTimeIndependent
  have ho₁ : t₁ ∈ c.openTimes := hIo ⟨le_rfl, ht₁w.2.le⟩
  have ho₂ : (-1 / 2 : ℝ) ∈ c.openTimes := hIo ⟨ht₁w.2.le, le_rfl⟩
  have hPc := continuous_windowLevelProjGen c hS ht₁ ho₁ ht₁w.2
  have hPreg : ∀ x', windowLevelProjGen c u' Ψ ht₁ x' ∈ R.flow.regularPart := fun x' =>
    hS.regular _ (regularChart_mem_pastRegularPart c ht₁ ho₁ ht₁w.2 x') _
  have hPt : ∀ x', ((windowLevelProjGen c u' Ψ ht₁ x').time : ℝ) = t₁ := fun _ => rfl
  -- `P(G)` lies in the flow-out
  have hPG : windowLevelProjGen c u' Ψ ht₁ '' windowLevelCarrierHitGen c hq q yinf u' Ψ ht₁ ⊆
      Subtype.val '' windowLevelFlowOutGen c hq q yinf := by
    rintro _ ⟨x', ⟨σ, hσ, c'', b, ht, h₁, hI'', hb1, hbt⟩, rfl⟩
    obtain ⟨hσc, hσ0⟩ := windowLevelComponentGen_subset c q yinf hσ
    refine ⟨⟨_, hPreg x'⟩, ⟨ht₁w, c'', b, ⟨t₁, ht⟩, h₁, σ, ?_, hbt, hb1, hσc,
      hσ0⟩, rfl⟩
    rwa [uIcc_of_le ht₁w.2.le]
  have hPx : windowLevelProjGen c u' Ψ ht₁ x ∈
      closure (Subtype.val '' windowLevelFlowOutGen c hq q yinf) :=
    closure_mono hPG (mem_closure_image hPc.continuousAt hxcl)
  obtain ⟨-, c', b', τ, h₁', q'', hU, hb'τ, hb'1, -, hq''0⟩ := hAC hP161 hdim h2n A X y s p B δ
    D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm
    hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr hhe ξ hξ u' Ψ htie' hS ⟨_, hPreg x⟩
    ht₁w hPx
  have hb'τ' : c'.toSpaceTime (b', τ) = windowLevelProjGen c u' Ψ ht₁ x := hb'τ
  have hτ : (τ : ℝ) = t₁ := (congrArg (fun z : R.flow.SpaceTime => (z.time : ℝ)) hb'τ').trans
    (hPt x)
  have ht' : t₁ ∈ c'.times := hτ ▸ τ.2
  have hIc' : Icc t₁ (-1 / 2) ⊆ c'.times := by
    rw [← uIcc_of_le ht₁w.2.le, ← hτ]
    exact hU
  have hb'τ'' : c'.toSpaceTime (b', ⟨t₁, ht'⟩) = windowLevelProjGen c u' Ψ ht₁ x := by
    rw [show (⟨t₁, ht'⟩ : c'.times) = τ from Subtype.ext hτ.symm]
    exact hb'τ'
  obtain ⟨V, hV, L, hLc, hq''L, hL0, hVL⟩ := hL hP161 hdim h2n A X y s p B δ D h Y hent φ R C
    hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie
    hfib hsurv Lc hreach ψ hψ yS hcl hgr hhe ξ hξ u' Ψ htie' hS t₁ ht₁ ht₁w hIo x c' b' ht' h₁'
    q'' hIc' hb'1 hb'τ''
  obtain ⟨x', hx'V, σ', hσ', c'', b, ht, h₁, hI'', hb1, hbt⟩ := mem_closure_iff_nhds.mp hxcl V hV
  obtain ⟨σ'', hσ''L, b'', e₁, e₂⟩ := hVL x' hx'V
  have hreg : ∀ (χ : R.flow.RegularChart) (bχ : χ.Carrier) (hχ : (-1 / 2 : ℝ) ∈ χ.times)
      (σχ : c.Carrier), χ.toSpaceTime (bχ, ⟨-1 / 2, hχ⟩) = c.toSpaceTime (σχ, ⟨-1 / 2, hq⟩) →
      (-1 / 2 : ℝ) ∈ χ.openTimes := fun χ bχ hχ σχ he =>
    RegularChart.mem_openTimes_of_isRegularPoint χ (bχ, ⟨-1 / 2, hχ⟩)
      (by rw [he]; exact c.isRegularPoint _ ho₂.2)
  have e := regularChart_worldline_eq_of_eq hTI c'' c' (a := t₁) (b := -1 / 2) hI'' hIc'
    (RegularChart.mem_openTimes_of_isRegularPoint c'' (b, ⟨t₁, ht⟩) (by rw [hbt]; exact hPreg x'))
    (hreg c'' b h₁ σ' hb1)
    (RegularChart.mem_openTimes_of_isRegularPoint c' (b'', ⟨t₁, ht'⟩)
      (by rw [e₂]; exact hPreg x'))
    (hreg c' b'' h₁' σ'' e₁) (p := b) (q := b'') (s₀ := t₁) (s₁ := -1 / 2) ⟨le_rfl, ht₁w.2.le⟩
    ⟨ht₁w.2.le, le_rfl⟩ (hbt.trans e₂.symm)
  have hσσ : σ' = σ'' :=
    congrArg Prod.fst (c.isOpenEmbedding_toSpaceTime.injective ((hb1.symm.trans e).trans e₁))
  have hLsub := subset_windowLevelComponentGen c q yinf hLc hσ''L hL0 (hσσ ▸ hσ')
  exact ⟨q'', hLsub hq''L, c', b', ht', h₁', hIc', hb'1, hb'τ''⟩

/-- **(LC-Gen) over SR-3, SB-A and (LC-l-Gen)**: (AC-L-i-Gen) is closed over SB-A by
`centredWindowLevelFlowOutClosedGen_of_bounded`. -/
theorem centredWindowLevelCarrierComponentGen_of_local {n : ℕ}
    (hTL : CentredWindowTimeLinkStatementGen.{u} E n)
    (hA : CentredWindowLevelFlowOutSliceBoundedStatementGen.{u} E n)
    (hL : CentredWindowLevelCarrierLocalStatementGen.{u} E n) :
    CentredWindowLevelCarrierComponentStatementGen.{u} E n :=
  centredWindowLevelCarrierComponentGen_of_children hTL
    (centredWindowLevelCarrierHitOpenGen_of_local hL)
    (centredWindowLevelCarrierHitClosedGen_of_local
      (centredWindowLevelFlowOutClosedGen_of_bounded hA) hL)

end RicciFlow.Bamler.Structure
