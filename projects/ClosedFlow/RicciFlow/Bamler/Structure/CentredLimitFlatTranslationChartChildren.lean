/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitFlatProductComponentChildren
import RicciFlow.Bamler.MetricFlow.ChartRealizationProof

/-! # Children of child 7b-1, the translation chart

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, line 7131
and lines 7140–7144. Units and pointing as in `CentredLimitFlatComponentChildren.lean` (shifted
time `σ` is paper time divided by two, so the paper's window `(-3/2, -1)` is `(-3/4, -1/2)` and
the slice `-5/8` lies inside it).

The frozen `CentredLimitFlatTranslationChartStatement` (child 7b-1,
`CentredLimitFlatProductComponentChildren.lean`) is closed by
`centredLimitFlatTranslationChart_of_children` over two named children:

* (α) `CentredLimitFlatTranslationSliceStatement` (lines 7131, 7140–7144, open): an open set `S`
  of the `4`-dimensional slice manifold `SliceManifold R.flow (-5/8) 4` (the slice at `-5/8` of
  the component `ℛ'⁰ × ℝ²` through the worldline of `x∞`), containing `c₀(q₀, -5/8)`, each of
  whose points lies on a regular chart over `(-3/4, -1/2)`, with the product coordinate
  `ȳ : S → ℝ²` and the continuous `ℝ²`-translations `Φ` for the restricted slice metric;
* (β) `FlowOutTranslationChartStatement` (lines 7140–7144, generic, no rows): for an
  `H`-concentrated metric flow, such slice data flow out to a regular chart over
  `(-3/4, -1/2)` (`RegularChart.flowBox`), whose metric at the base time `-5/8` is the restricted
  slice metric (`flowBoxMetric_self`). Proved in `CentredLimitFlatTranslationChartBetaProof.lean`.

The docstring of 7b-1 (lines 79–80 of its file) says that (β) needs a smooth structure on the
slices of `ℛ` that is missing. That remark is stale: the slices carry the proved structure
`SliceManifold` (`MetricFlow/SliceManifold.lean`) with the slice metric `SliceManifold.metric`,
and the flow-box chart `RegularChart.flowBox` (`MetricFlow/ChartRealizationProof.lean`) is
built on it. No new slice structure is built here.

The survival input of (β) (each point of `S` on a chart over `(-3/4, -1/2)`) is part of (α)'s
output, so (β) depends on nothing outside (α) and proved producers. The flatness binder of 7b-1
is passed only to (α), which uses it only at slices `< -1/2`. No child takes
`CentredPastRadiusFloorStatement`, `CentredPastWindowCurvatureBoundStatement`,
`CentredPastEnlarged*`, `CentredPastCurvatureDecayStatement`, a radius floor, a Nash transfer,
`ℛ = ℛ*`, `Unif`, or an all-`φ`/all-`Δ` hypothesis.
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

/-- **Child 7b-1(α): the translations on the slice `-5/8`** (Bamler III line 7131 and lines
7140–7144). With all binders of child 7b-1, there are an open set `S` of the `4`-dimensional
slice manifold `SliceManifold R.flow (-5/8) 4`, a point `s₀ ∈ S` over `c₀(q₀, -5/8)`, a map
`ȳ : S → ℝ²` and a continuous `Φ : S × ℝ² → S` such that every point of `S` lies at time `-5/8`
on a regular chart whose times contain `(-3/4, -1/2)`, and, for the restricted slice metric
`g = g_{-5/8}|_S`: `Φ(·, -ȳ)` moves every point into `{ȳ = 0}` and `Φ(·, ȳ)` moves it back,
`d_g(x, Φ(x, v)) ≤ |v|`, `ȳ` is `1`-Lipschitz, and `{ȳ = 0}` meets every closed `g`-ball of `S`
in a compact set.

*Hand truth check.* Not vacuous: for flat `ℝ⁴` rows with `y` linear, the limit is static
`ℝ⁴`, `S` is the whole slice `ℝ⁴ × {-5/8}`, every point lies on the product chart over
`(-∞, 0)`, `ȳ` is the last two coordinates and `Φ` their translations; all clauses hold with
equality in the distance clauses, and `{ȳ = 0} ∩ B̄(q', r)` is a closed disc. In general the
paper's object satisfies every clause: `S = ℛ'⁰_{-5/8} × ℝ²` is the slice of the component of
`ℛ_{(-3/4,-1/2)}` through the worldline of `x∞`, open in the slice. Its points lie on the
product region `ℛ'⁰ × ℝ²` over all of `(-3/4, -1/2)`, a constant flow, so each lies on a
regular chart over that interval. The intrinsic distance of `S` with `g|_S` is the product
distance of the complete flat `ℛ'⁰_{-5/8} × ℝ²`, so the translations move by exactly `|v|`, the
projection is `1`-Lipschitz, and `{ȳ = 0} = ℛ'⁰_{-5/8} × {0}` is complete and closed in `S`,
so it meets closed balls in compact sets (Hopf–Rinow). Junk: the slice metric is the genuine
chart metric at `-5/8 ∈ openTimes` of a chart (membership in `SliceManifold` forces it); the
distance is intrinsic to `S`, which is the whole component, so no shortcut leaves it. The
flatness binder is read only on `(-3/4, -1/2)`, all `< -1/2`. Quantifier order: `S`, `ȳ`, `Φ`
depend on the limit and on 7a's data, not on `i`. This is the slice-level content of 7b-1, with
7b-1's chart replaced by the slice data from which (β) builds it; it is no stronger than the
paper's argument for 7b-1.

*Route.* (1) `LimitFromStrongSplittingStatement` (`LimitFromStrongSplitting.lean`, the accepted
`Thm_limit_from_strong_splitting` family, via its own children, not
`codimTwoLimitRegularFlatGen_of_limitFromStrongSplitting`) and Prop 16.1 (the binder, or the
proved `epsRegCodimTwoDomain`) applied along the subsequence `κ ∘ κ'`: `y∞` extends from 7a's
chart to a smooth map on `ℛ_{(-∞,-1/2)}` with orthonormal parallel gradients (line 7131), the
extension matching 7a's `yinf` through the tie. `Lem_conv_P_star` gives the local smooth
convergence on `ℛ` (P*-neighbourhoods). (2) The gradient flows of `y∞` are complete: Prop 16.1
bounds `r_Rm` from below along the strongly split rows, so the translates stay regular
(line 7131, eq. `RR_RR_star_R_n_2`). (3) Flatness at slices `< -1/2` with 7b-2 makes the metric
constant on `(-3/4, -1/2)`; 7a's fiber completeness and survival on `(-3/4, -1/4)` carry
`Σ⁰∞` to `ℛ'⁰_{-5/8} × {0}` (lines 7140–7143). (4) `S` is the union of the translates of
`ℛ'⁰_{-5/8} × {0}`; `Φ` is the translation map and `ȳ = y∞|_S`. *Size:* well beyond 400 lines;
(1) alone consumes the strong-splitting limit theory in the present limit setting, which is a
next-level split of its own (estimated 600–1200 lines over the accepted family, plus the
splitting identification of (2), 300–600 lines). Next split: (α1) extension of `y∞` over
`ℛ_{(-∞,-1/2)}` (steps 1), (α2) completeness of the translations (step 2), (α3) the slice
component and its translation structure (steps 3–4). -/
def CentredLimitFlatTranslationSliceStatement (E : Type uE) [NormedAddCommGroup E]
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
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times), c₀.dim = 4 → Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times →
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
    ∃ (S : Opens (SliceManifold R.flow (-5 / 8) 4)) (s₀ : S) (hq' : (-5 / 8 : ℝ) ∈ c₀.times)
      (yb : S → EuclideanSpace ℝ (Fin 2)) (Φ : S × EuclideanSpace ℝ (Fin 2) → S),
      (((s₀ : SliceManifold R.flow (-5 / 8) 4) : R.flow.regularPart) : R.flow.SpaceTime) =
        c₀.toSpaceTime (q₀, ⟨-5 / 8, hq'⟩) ∧
      (∀ x ∈ S, ∃ (c' : R.flow.RegularChart) (b : c'.Carrier) (h₁ : (-5 / 8 : ℝ) ∈ c'.times),
        Ioo (-3 / 4 : ℝ) (-1 / 2) ⊆ c'.times ∧
        c'.toSpaceTime (b, ⟨-5 / 8, h₁⟩) = ((x : R.flow.regularPart) : R.flow.SpaceTime)) ∧
      Continuous Φ ∧ (∀ x, yb (Φ (x, -yb x)) = 0) ∧ (∀ x, Φ (Φ (x, -yb x), yb x) = x) ∧
      (∀ x v, riemannianEDistOf ((SliceManifold.metric R.flow (-5 / 8) 4).restrictOpen S) x
        (Φ (x, v)) ≤ ENNReal.ofReal ‖v‖) ∧
      (∀ x x', edist (yb x) (yb x') ≤
        riemannianEDistOf ((SliceManifold.metric R.flow (-5 / 8) 4).restrictOpen S) x x') ∧
      ∀ (q' : S) (r : ℝ), IsCompact ({x | yb x = 0} ∩
        closure (riemannianBallOf ((SliceManifold.metric R.flow (-5 / 8) 4).restrictOpen S)
          q' r))

/-- **Child 7b-1(β): the flow-out chart** (Bamler III lines 7140–7144; Bamler II Theorem 9.12,
the flow-box chart). Let `F` be an `H`-concentrated metric flow over an interval `I` with at
least two points, `(-3/4, -1/2) ⊆ I`, and `S` an open set of `SliceManifold F (-5/8) 4` each of
whose points lies at time `-5/8` on a regular chart whose times contain `(-3/4, -1/2)`. Then
data `s₀`, `ȳ`, `Φ` on `S` with the properties of child (α) for the restricted slice metric are
carried by a regular chart `c₁` of dimension `4` over `(-3/4, -1/2)` through `s₀` at `-5/8`,
with the same properties for `c₁.metric (-5/8)`.

*Hand truth check.* `c₁ = RegularChart.flowBox` with carrier `S` and times `J = (-3/4, -1/2)`:
`J` is an open interval inside `I`, so it is relatively open in `I`; every point of `S` survives
until every time of `J`, along its chart (`survivesTo_chart_of_mem_times`; the times of `J` are
interior chart times); charts are compatible because `F` is `H`-concentrated
(`transitionsTimeIndependent_of_isHConcentrated`). At the base time the chart is the inclusion
(`toSpaceTime_flowBox_self`) and its metric is the restricted slice metric
(`flowBoxMetric_self`), so `ȳ`, `Φ` are reused unchanged. Not vacuous (the static flat flow).
*Route.* As stated; size ~80 lines. Proved in `CentredLimitFlatTranslationChartBetaProof.lean`
(`flowOutTranslationChart`). -/
def FlowOutTranslationChartStatement : Prop :=
  ∀ {I : Set ℝ} (F : MetricFlow.{u} I) {H : ℝ≥0}, F.IsHConcentrated H → I.OrdConnected →
    I.Nontrivial → Ioo (-3 / 4 : ℝ) (-1 / 2) ⊆ I →
    ∀ (S : Opens (SliceManifold F (-5 / 8) 4)) (s₀ : S)
      (yb : S → EuclideanSpace ℝ (Fin 2)) (Φ : S × EuclideanSpace ℝ (Fin 2) → S),
    (∀ x ∈ S, ∃ (c' : F.RegularChart) (b : c'.Carrier) (h₁ : (-5 / 8 : ℝ) ∈ c'.times),
      Ioo (-3 / 4 : ℝ) (-1 / 2) ⊆ c'.times ∧
      c'.toSpaceTime (b, ⟨-5 / 8, h₁⟩) = ((x : F.regularPart) : F.SpaceTime)) →
    Continuous Φ → (∀ x, yb (Φ (x, -yb x)) = 0) → (∀ x, Φ (Φ (x, -yb x), yb x) = x) →
    (∀ x v, riemannianEDistOf ((SliceManifold.metric F (-5 / 8) 4).restrictOpen S) x
      (Φ (x, v)) ≤ ENNReal.ofReal ‖v‖) →
    (∀ x x', edist (yb x) (yb x') ≤
      riemannianEDistOf ((SliceManifold.metric F (-5 / 8) 4).restrictOpen S) x x') →
    (∀ (q' : S) (r : ℝ), IsCompact ({x | yb x = 0} ∩
      closure (riemannianBallOf ((SliceManifold.metric F (-5 / 8) 4).restrictOpen S) q' r))) →
    ∃ (c₁ : F.RegularChart) (q₁ : c₁.Carrier) (hq₁ : (-5 / 8 : ℝ) ∈ c₁.times)
      (yb' : c₁.Carrier → EuclideanSpace ℝ (Fin 2))
      (Φ' : c₁.Carrier × EuclideanSpace ℝ (Fin 2) → c₁.Carrier),
      c₁.dim = 4 ∧ Ioo (-3 / 4 : ℝ) (-1 / 2) ⊆ c₁.times ∧
      c₁.toSpaceTime (q₁, ⟨-5 / 8, hq₁⟩) =
        (((s₀ : SliceManifold F (-5 / 8) 4) : F.regularPart) : F.SpaceTime) ∧
      Continuous Φ' ∧ (∀ x, yb' (Φ' (x, -yb' x)) = 0) ∧ (∀ x, Φ' (Φ' (x, -yb' x), yb' x) = x) ∧
      (∀ x v, riemannianEDistOf (c₁.metric (-5 / 8)) x (Φ' (x, v)) ≤ ENNReal.ofReal ‖v‖) ∧
      (∀ x x', edist (yb' x) (yb' x') ≤ riemannianEDistOf (c₁.metric (-5 / 8)) x x') ∧
      ∀ (q' : c₁.Carrier) (r : ℝ), IsCompact ({x | yb' x = 0} ∩
        closure (riemannianBallOf (c₁.metric (-5 / 8)) q' r))

/-! ## The assembly -/

/-- The times `Iic 0` of the limit form an interval with at least two points, containing
`(-3/4, -1/2)`. -/
theorem iic_zero_window_facts {T : Set ℝ} (hT : T = Iic 0) :
    T.OrdConnected ∧ T.Nontrivial ∧ Ioo (-3 / 4 : ℝ) (-1 / 2) ⊆ T := by
  subst hT
  refine ⟨ordConnected_Iic,
    ⟨-1, show (-1 : ℝ) ≤ 0 by norm_num, 0, show (0 : ℝ) ≤ 0 from le_rfl, by norm_num⟩,
    fun r hr => ?_⟩
  exact show r ≤ 0 by linarith [hr.2]

/-- **`CentredLimitFlatTranslationChartStatement` (child 7b-1) over its children (α), (β).**
Child (α)'s slice data are obtained once and passed to child (β) for the limit flow `R.flow`,
whose `H`-concentration is a field of the limit (`IsLimitRowSlabLimit`). The base point is
chained through (β)'s base-time identity and (α)'s point identity. -/
theorem centredLimitFlatTranslationChart_of_children
    (hα : CentredLimitFlatTranslationSliceStatement.{u} E)
    (hβ : FlowOutTranslationChartStatement.{u}) :
    CentredLimitFlatTranslationChartStatement.{u} E := by
  intro _ hP161 hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv
  obtain ⟨S, s₀, hq', yb, Φ, hs₀, hS, hΦ, h0, hback, hmove, hlip, hyfib⟩ :=
    hα hP161 hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d
      hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv
  obtain ⟨hI, hIn, hJ⟩ := iic_zero_window_facts hlim.2.1
  obtain ⟨c₁, q₁, hq₁, yb', Φ', hd, hti, hpt, hΦ', h0', hback', hmove', hlip', hyfib'⟩ :=
    hβ R.flow (hlim.2.2.2.1 (Iic 0) subset_rfl).concentrated hI hIn hJ S s₀ yb Φ hS hΦ h0
      hback hmove hlip hyfib
  exact ⟨c₁, q₁, hq₁, hq', yb', Φ', hd, hti, hpt.trans hs₀, hΦ', h0', hback', hmove', hlip',
    hyfib'⟩

end RicciFlow.Bamler.Structure
