/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitCentreClaimProof
import RicciFlow.Bamler.MetricFlow.ChartRealizationProof
import RicciFlow.Bamler.MetricFlow.RegularChartTimeLift
import RicciFlow.Bamler.MetricFlow.SliceBallDimension
import RicciFlow.Bamler.MetricFlow.MeasureConvergenceWithin
import RicciFlow.Bamler.MetricFlow.Concentration
import RicciFlow.Bamler.Spacetime.TimeIndependenceHConcentrated
import RicciFlow.Bamler.Spacetime.SliceTransition
import RicciFlow.Analysis.Heat.InitialRegularityDischarge

/-! # The chart child of the Claim of `Lem_improve_rrm_10`, split at the open window

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, the Claim,
second part (TeX lines 7112 and 7120); Bamler II `SYNConvParabNbhd` (Theorem 9.58), Definition
9.30 and Theorem 9.31(a). Units and pointing as in `CentredLimitCentreClaimProof.lean`: the centre
`(pᵢ, zᵢ)` sits at shifted time `-1/2`, the pole slice is shifted time `0`.

`centredLimitCentreChart_of_children` proves the frozen `CentredLimitCentreChartStatement` from two
children, following the split recorded in its docstring:

1. `CentredLimitCentreUnscathedStatement` (survival): in the open time restriction
   `R|J`, `J = (-3/2, 0)`, the limit `x∞` of the centres is a regular point whose parabolic
   neighbourhood `P(x∞; A', -10, 10)` is unscathed for some `A' > 0` (its window meets `J` in
   all of `J`);
2. `CentredLimitCentreDimStatement` (dimension): `x∞` is the point at time `-1/2` of some regular
   chart of `R` of dimension `4`.

The generic step needs no rows and is proved here: `exists_regularChart_of_isUnscathed_restrict`
realizes an unscathed neighbourhood of the restriction by `unscathedChartRealizationK` and lifts
the chart to `R` by `RegularChart.liftTimeRestrictionOfLeftAccumulation`; the chart's times
contain all of `J`. The compatibility of regular charts of `R|J` is proved
(`restrict_regularCharts_compatible`) from the `H`-concentration of `R`, a field of
`IsLimitRowSlabLimit`. The time of `x∞` is `-1/2` (`centredLimitPointsConverge_time`), and the
dimension of the lifted chart is that of child 2's chart (`dim_eq_of_toSpaceTime_eq_of_mem`).

Neither child takes `hCharts`, Prop 17.3, a Cor 17.2 frontier, `Unif`, `hOther`, `hBoot`, a Nash
transfer, `NoncollapsedRFLimit*`, `ℛ = ℛ*`, `Box210NullEvery`, fixed-time nullity,
`prop161_frontier`, `cor162_canonical_frontier`, an all-`φ`/all-`Δ` hypothesis,
`CentredPastRadiusFloorStatement`, `CentredPastWindowCurvatureBoundStatement`,
`CentredPastEnlarged*` or `CentredPastCurvatureDecayStatement`. Their binders are those of the
frozen statement, plus (child 1) the inclusion `J ⊆ R.times` and the compatibility of the
regular charts of `R|J`, both discharged in the assembly.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Proved generic steps -/

/-- The open window `J = (-3/2, 0)` has two points. -/
theorem centreWindow_nontrivial : (Ioo (-3 / 2 : ℝ) 0).Nontrivial :=
  ⟨-1, ⟨by norm_num, by norm_num⟩, -1 / 2, ⟨by norm_num, by norm_num⟩, by norm_num⟩

/-- **The regular charts of a time restriction of an `H`-concentrated flow are compatible**
(Claim 9.12.1 through `transitionsTimeIndependent_of_isHConcentrated`, with the proved
`localInitialRegularity`). -/
theorem restrict_regularCharts_compatible {I J : Set ℝ} (F : MetricFlow.{u} I) {H : ℝ≥0}
    (hF : F.IsHConcentrated H) (hJI : J ⊆ I) :
    ∀ c d : (F.restrict hJI).RegularChart,
      c.toRegularPartChart.Compatible d.toRegularPartChart :=
  MetricFlow.RegularChart.compatible_toRegularPartChart_of_transitionsTimeIndependent
    (MetricFlow.transitionsTimeIndependent_of_isHConcentrated
      RicciFlow.Analysis.Heat.localInitialRegularity (MetricFlow.IsHConcentrated.restrict F hF hJI))

/-- **The generic open-window chart** (no rows). If the restriction `F|J` of a metric flow to
`J = (-3/2, 0)` has an unscathed `P(x; A, -10, 10)` at a regular point `x` (`A > 0`), then some
regular chart of `F` passes through `x` at the time of `x`, and its times contain all of `J`:
`unscathedChartRealizationK` in `F|J` (window `(t - 10, t + 10) ∩ J = J`), lifted to `F` by
`RegularChart.liftTimeRestrictionOfLeftAccumulation` (`J` is open and left-accumulating). -/
theorem exists_regularChart_of_isUnscathed_restrict {I : Set ℝ} (F : MetricFlow.{u} I)
    (hJ : Ioo (-3 / 2 : ℝ) 0 ⊆ I)
    (hcompat : ∀ c d : (F.restrict hJ).RegularChart,
      c.toRegularPartChart.Compatible d.toRegularPartChart)
    (x : (F.restrict hJ).regularPart) {A : ℝ} (hA : 0 < A)
    (hU : ((F.restrict hJ).regularPartSpacetime ordConnected_Ioo centreWindow_nontrivial
      hcompat).IsUnscathed x A 10 10) :
    ∃ (c : F.RegularChart) (y : c.Carrier)
      (ht : (((x : (F.restrict hJ).SpaceTime).time : ℝ)) ∈ c.times),
      Ioo (-3 / 2 : ℝ) 0 ⊆ c.times ∧
        c.toSpaceTime (y, ⟨_, ht⟩) =
          (F.restrictSpaceTimeEquiv hJ (x : (F.restrict hJ).SpaceTime)).val := by
  obtain ⟨ψ, y, hψ⟩ := MetricFlow.unscathedChartRealizationK (F.restrict hJ) ordConnected_Ioo
    centreWindow_nontrivial hcompat x A 10 10 hA hU
  have hopen : IsOpen (Subtype.val ⁻¹' Ioo (-3 / 2 : ℝ) 0 : Set I) :=
    isOpen_Ioo.preimage continuous_subtype_val
  have hleft : ∀ t : Ioo (-3 / 2 : ℝ) 0,
      MetricFlow.IsLeftAccumulationTime (Ioo (-3 / 2 : ℝ) 0) t := by
    intro t
    have h1 : (-3 / 2 : ℝ) < t := t.2.1
    have h2 : (t : ℝ) < 0 := t.2.2
    refine MetricFlow.isLeftAccumulationTime_of_ordConnected ordConnected_Ioo t
      ⟨⟨((-3 / 2 : ℝ) + t) / 2, ⟨by linarith, by linarith⟩⟩, ?_⟩
    exact show ((-3 / 2 : ℝ) + t) / 2 < (t : ℝ) by linarith
  refine ⟨ψ.liftTimeRestrictionOfLeftAccumulation hopen hleft, y, hψ.time_mem, ?_, ?_⟩
  · intro s hs
    have hx1 : (-3 / 2 : ℝ) < ((x : (F.restrict hJ).SpaceTime).time : ℝ) :=
      (x : (F.restrict hJ).SpaceTime).time.2.1
    have hx2 : (((x : (F.restrict hJ).SpaceTime).time : ℝ)) < 0 :=
      (x : (F.restrict hJ).SpaceTime).time.2.2
    exact hψ.window ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, hs⟩
  · exact congrArg (fun w => (F.restrictSpaceTimeEquiv hJ w).val) hψ.apply_eq

/-- **Within-`C` limits of the centres have the time of the centres** (the times converge within
`C`; the argument of `LimitRowPointsConvergeWithin.time_eq`). -/
theorem centredLimitPointsConverge_time [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {κ : ℕ → ℕ} {s : ℝ} {x : ∀ n, (Z (φ (κ n))).M} {q : R.flow.SpaceTime}
    (hq : CentredLimitPointsConverge C κ (fun _ => s) x q) : (q.time : ℝ) = s := by
  obtain ⟨xs, hxs, hc⟩ := hq
  have h := ((MetricFlow.Correspondence.pointConvergesWithin_iff _ _ _ _).1 hc).1
  exact tendsto_nhds_unique h (tendsto_const_nhds.congr fun n => (hxs n).1.symm)

/-! ## The children -/

/-- **Child 1: survival of a ball about `x∞` on the open window** (Bamler III lines 7112, 7120;
Bamler II `SYNConvParabNbhd`, Theorem 9.58, with Definition 9.30 and Theorem 9.31(a)). Along every
`𝔽`-limit `(φ, R, C)` of the centred limit rows, every subsequence `κ` and every within-`C` limit
`x∞` of the centres `(pᵢ, zᵢ)` along `φ ∘ κ`: in the time restriction `R|J`, `J = (-3/2, 0)`,
the point `x∞` is regular and `P(x∞; A', -10, 10)` is unscathed for some `A' > 0`, i.e. the
`d_{g_t}`-ball `B(x∞, A')` has compact closure in its slice and each of its points survives in
the regular part to every time of `J`.

*Why true (route; corrected 2026-11-30).* `r_Rm(pᵢ, zᵢ) ≥ 1` (`CentredPastRows.radius`,
two-sided) gives `|Rm| ≤ 1` on `P(pᵢ; 1, -1, 1)` inside the regular slab of each row. Theorem
9.58 (`SYNConvParabNbhd`) with this bound ALONE only gives "survive or die" forward in time: a
neck may pinch out of the limit (Bamler II, Example at `synthflow31-arxiv-2.tex`
l.6213–6225). Backward half (`(-3/2, -1/2]`): Lane C's `CentredLimitSmoothNbhdStatement`
(`CentredLimitForwardSurvivalStatement.lean`) at `r = 1`, `t₀ = -1/2`. Forward half
(`[-1/2, 0)`): the H-centre step of Bamler III l.7112–7118 (a Gaussian lower bound for the pole
kernel near `pᵢ(t)` keeps the centre's worldline in the limit, then Theorem 9.58(b)). This is
Lane C's centre corollary of `CentredLimitForwardSurvivalDistStatement` (P1, `xs = p`, distance
bound `K = 0`) at `r = 1`, `t₀ = -1/2`, `b = 0`. Then shrink `A'` below both radii and use
`isRegularPoint_restrict_iff`. The proved `LimitRowImageWorldline*` are backward-only and do
NOT give the forward half. Size: 150–300 over C's two statements.

*Refute verdict (adversarial).* Not vacuous: the binders are those of the frozen
`CentredLimitCentreChartStatement` and its hypotheses are satisfiable when the Claim's are
(child 1 of the Claim); `hJ` and `hcompat` are true there (`hlim.2.1`, and
`restrict_regularCharts_compatible` from the `H`-concentration in `hlim`), so quantifying over
them weakens nothing. Quantifiers: universal in `κ` and `x∞`, as the assembly cannot choose them;
true since the curvature bound holds along the whole sequence. `A'` is existential (any positive
radius suffices for a chart). Junk values: the window is the open `J`, so neither the pole slice
`0` (a point, where `IsUnscathed` in `R` itself would fail) nor shifted time `-3/2` (paper `-2`)
is asked; `Icc (t - 10) (t + 10) ∩ J = J` asks exactly survival on `J`. The time of `x∞` is
`-1/2` by the convergence, inside `J`. -/
def CentredLimitCentreUnscathedStatement (E : Type uE) [NormedAddCommGroup E]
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
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ xinf : R.flow.SpaceTime,
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun n => p (φ (κ n))) xinf →
    ∀ (hJ : Ioo (-3 / 2 : ℝ) 0 ⊆ R.times)
      (hcompat : ∀ c d : (R.flow.restrict hJ).RegularChart,
        c.toRegularPartChart.Compatible d.toRegularPartChart),
    ∃ (x : (R.flow.restrict hJ).regularPart) (A' : ℝ), 0 < A' ∧
      (R.flow.restrictSpaceTimeEquiv hJ (x : (R.flow.restrict hJ).SpaceTime)).val = xinf ∧
      ((R.flow.restrict hJ).regularPartSpacetime ordConnected_Ioo centreWindow_nontrivial
        hcompat).IsUnscathed x A' 10 10

/-- **Child 2: `x∞` lies on a regular chart of dimension `4`** (Bamler III line 7112; Bamler II
Definition 9.30, Theorem 9.31(a), Lemma 9.23). Along every `𝔽`-limit `(φ, R, C)` of the centred
limit rows, every subsequence `κ` and every within-`C` limit `x∞` of the centres along `φ ∘ κ`,
some regular chart `c` of `R` with `-1/2 ∈ c.times` and `dim c = 4` has `c(a, -1/2) = x∞`.

*Why true (route).* Equivalently (`SliceManifold.mem_range_coe_iff`, with the weaker `times` in
place of `openTimes`) `x∞ ∈ range (sliceManifoldInclusion R.flow (-1/2) (dim E))`, the conclusion
of the proved `limitRowRegularScaleLimitSlice` at `a = 1/2`; its hypothesis, the
`RegularScaleFloor` at `a = 1/2` of the centres, is `r_Rm(pᵢ, zᵢ) ≥ 1` (`CentredPastRows.radius`)
together with the kernel-potential floor at `(pᵢ, zᵢ)` from Bamler I Proposition 9.5
(`kernel_worldline_wasserstein_le`) and the pole entropy floor. Alternative route avoiding the
potential floor: the regularity of `x∞` (child 1, `isRegularPoint_restrict_iff`), `ℛ ⊆ ℛ*` on the
window `(-3/2, 0)` (`limitRowRegularStar`, an inclusion only) along the window family of the
convergent centres (`limitRowAlongWindowFamily`), and `limitRowStarDim`. Size: 150–250.

*Refute verdict (adversarial).* Not vacuous: binders exactly those of the frozen statement.
Quantifiers: universal in `κ` and `x∞` (the assembly cannot choose them); the chart is
existential. Dimension `4 = dim E` by the frozen hypothesis `finrank ℝ E = 4`. Junk values: the
chart time is `-1/2 < 0`, away from the singleton pole slice; no window is asked. -/
def CentredLimitCentreDimStatement (E : Type uE) [NormedAddCommGroup E]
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
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ xinf : R.flow.SpaceTime,
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun n => p (φ (κ n))) xinf →
    ∃ (c : R.flow.RegularChart) (a : c.Carrier) (ht : (-1 / 2 : ℝ) ∈ c.times),
      c.dim = 4 ∧ c.toSpaceTime (a, ⟨-1 / 2, ht⟩) = xinf

/-! ## The assembly -/

/-- **The chart child of the Claim, over its two children** (Bamler III lines 7112, 7120): child 1
gives the unscathed neighbourhood of `x∞` in `R|(-3/2, 0)`, realized and lifted to a chart `c₀`
of `R` whose times contain `(-3/2, 0)` (`exists_regularChart_of_isUnscathed_restrict`); child 2
gives a `4`-dimensional chart through `x∞`, so `dim c₀ = 4`. -/
theorem centredLimitCentreChart_of_children
    (hU : CentredLimitCentreUnscathedStatement.{u} E)
    (hD : CentredLimitCentreDimStatement.{u} E) :
    CentredLimitCentreChartStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ xinf hx
  have hR : R.times = Iic 0 := hlim.2.1
  have hJ : Ioo (-3 / 2 : ℝ) 0 ⊆ R.times := by
    rw [hR]
    exact fun r hr => le_of_lt hr.2
  have hcompat := restrict_regularCharts_compatible R.flow
    (hlim.2.2.2.1 (Iic 0) subset_rfl).concentrated hJ
  obtain ⟨x, A', hA', hxeq, hxU⟩ :=
    hU hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ xinf hx hJ hcompat
  obtain ⟨c₀, q₀, ht, hwin, heq⟩ :=
    exists_regularChart_of_isUnscathed_restrict R.flow hJ hcompat x hA' hxU
  obtain ⟨c₁, a₁, ht₁, hd₁, heq₁⟩ :=
    hD hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ xinf hx
  have heq' : c₀.toSpaceTime (q₀, ⟨_, ht⟩) = xinf := heq.trans hxeq
  have htime : (((x : (R.flow.restrict hJ).SpaceTime).time : ℝ)) = -1 / 2 := by
    have h1 : ((c₀.toSpaceTime (q₀, ⟨_, ht⟩)).time : ℝ) = (xinf.time : ℝ) :=
      congrArg (fun w : R.flow.SpaceTime => (w.time : ℝ)) heq'
    exact h1.trans (centredLimitPointsConverge_time hx)
  have hq₀ : (-1 / 2 : ℝ) ∈ c₀.times := by
    rw [← htime]
    exact ht
  refine ⟨c₀, q₀, hq₀, ?_, hwin, ?_⟩
  · exact (MetricFlow.RegularChart.dim_eq_of_toSpaceTime_eq_of_mem c₀ c₁ ht ht₁
      (heq'.trans heq₁.symm)).trans hd₁
  · refine Eq.trans ?_ heq'
    exact congrArg (fun s' => c₀.toSpaceTime (q₀, s')) (Subtype.ext htime.symm)

end RicciFlow.Bamler.Structure
