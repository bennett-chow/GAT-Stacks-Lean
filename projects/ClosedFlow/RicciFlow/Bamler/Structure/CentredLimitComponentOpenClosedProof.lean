/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitComponentForwardSurvival
import RicciFlow.Bamler.MetricFlow.RegularPartIntrinsicK
import RicciFlow.Bamler.MetricFlow.RegularChartTimeRestriction

/-! # The open-closed child of P2, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7139–7142; Bamler II (`synthflow31-arxiv-2.tex`) `Thm_conv_parab_nbhd` = Theorem 9.58.

`centredLimitComponentOpenClosed` proves `CentredLimitComponentOpenClosedStatement`
(`CentredLimitComponentForwardSurvival.lean`). The argument is symmetric in the two points:

1. `isOpenUnscathed_full_of_survival`: if the regular point `x'` of `R|J` carries the 9.58
   heights of 7a-5a and survives on `[-1/2, -1/4)`, then every height is full,
   `P°(x'; r', -r'², r'²)` is unscathed for every `r' < 1/2` (the glue argument of
   `halfRadiusChart_of_heights_of_survival`);
2. `mem_sliceBall_of_chart_lt`: **chart slice distance versus slice balls.** Restrict the
   regular chart `c` of `R` to `J` (`RegularChart.restrictFlowTime`); its restricted chart lies
   in the atlas of the regular part of `R|J`, so the slice distance at time `-1/2` is at most the
   chart distance `d_{g'_{-1/2}}` (`sliceEDist_le`);
3. `halfForwardSurvives_of_chart_lt`: if `q_a` is a floor limit that survives and
   `d_{g'_{-1/2}}(q_a, q_b) < 1/4`, then `q_b` survives: at `s ∈ [-1/2, -1/4)` take
   `r' = √((s + 1/2 + 1/4)/2) ∈ (1/4, 1/2)`, so `x_b' ∈ B(x_a', r')` and `s < -1/2 + r'²`;
4. the neighbourhood `U = {q : d_{g'_{-1/2}}(q₁, q) < 1/4}` of `q₁`
   (`RegularChart.eventually_riemannianEDistOf_metric_lt`), and step 3 in both directions.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open RicciFlow.Geometry.RicciFlowSpacetime
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Full heights from survival -/

/-- **Full 9.58 heights from survival** (the first step of
`halfRadiusChart_of_heights_of_survival`): if `x'` has time `-1/2`, carries the heights of
7a-5a, and survives on `[-1/2, -1/4)`, then `P°(x'; r', -r'², r'²)` is unscathed for every
`r' ∈ (0, 1/2)`. -/
theorem isOpenUnscathed_full_of_survival (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (hJ : Ioo (-3 / 4 : ℝ) (-1 / 4) ⊆ R.times)
    (hcompat : ∀ c d : (R.flow.restrict hJ).RegularChart,
      c.toRegularPartChart.Compatible d.toRegularPartChart)
    (x' : (R.flow.restrict hJ).regularPart)
    (htime : (((x' : (R.flow.restrict hJ).SpaceTime).time : ℝ)) = -1 / 2)
    (hfin : ∀ r' : ℝ, 0 < r' → r' < 1 / 2 → ∃ T' : ℝ, 0 < T' ∧ T' ≤ r' ^ 2 ∧
        ((R.flow.restrict hJ).regularPartSpacetime ordConnected_Ioo halfRadiusWindow_nontrivial
          hcompat).IsOpenUnscathed x' r' (r' ^ 2) T' ∧
        (T' < r' ^ 2 → ((((x' : (R.flow.restrict hJ).SpaceTime).time : ℝ)) + T') ∉
          ((R.flow.restrict hJ).regularPartSpacetime ordConnected_Ioo halfRadiusWindow_nontrivial
            hcompat).survivalTimes x'))
    (hsurv : ∀ s : ℝ, -1 / 2 ≤ s → s < -1 / 4 →
      s ∈ ((R.flow.restrict hJ).regularPartSpacetime ordConnected_Ioo
        halfRadiusWindow_nontrivial hcompat).survivalTimes x')
    (r' : ℝ) (hr' : 0 < r') (hr'2 : r' < 1 / 2) :
    ((R.flow.restrict hJ).regularPartSpacetime ordConnected_Ioo halfRadiusWindow_nontrivial
      hcompat).IsOpenUnscathed x' r' (r' ^ 2) (r' ^ 2) := by
  obtain ⟨T', hT', hTr, hU, hd⟩ := hfin r' hr' hr'2
  rcases hTr.lt_or_eq with hlt | heq
  · exfalso
    have hr2 : r' ^ 2 < 1 / 4 := by nlinarith
    exact hd hlt (hsurv _ (by rw [htime]; linarith) (by rw [htime]; linarith))
  · exact heq ▸ hU

/-! ## Chart slice distance versus slice balls -/

/-- **Chart slice distance bounds the slice distance of `R|J`.** For a regular chart `c` of `R`
with `-1/2` an interior chart time, and regular points `x_a', x_b'` of `R|J` over
`c(q_a, -1/2)`, `c(q_b, -1/2)`: if `d_{g'_{-1/2}}(q_a, q_b) < D` then `x_b' ∈ B(x_a', D)` in the
regular part of `R|J`. -/
theorem mem_sliceBall_of_chart_lt (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (hJ : Ioo (-3 / 4 : ℝ) (-1 / 4) ⊆ R.times)
    (hcompat : ∀ c d : (R.flow.restrict hJ).RegularChart,
      c.toRegularPartChart.Compatible d.toRegularPartChart)
    (c : R.flow.RegularChart) (hc : (-1 / 2 : ℝ) ∈ c.times) (hint : (-1 / 2 : ℝ) ∈ interior c.times)
    (qa qb : c.Carrier) {D : ℝ}
    (hd : riemannianEDistOf (I := 𝓡 c.dim) (c.metric (-1 / 2)) qa qb < ENNReal.ofReal D)
    (xa' xb' : (R.flow.restrict hJ).regularPart)
    (hxa : (R.flow.restrictSpaceTimeEquiv hJ (xa' : (R.flow.restrict hJ).SpaceTime)).val =
      c.toSpaceTime (qa, ⟨-1 / 2, hc⟩))
    (hxb : (R.flow.restrictSpaceTimeEquiv hJ (xb' : (R.flow.restrict hJ).SpaceTime)).val =
      c.toSpaceTime (qb, ⟨-1 / 2, hc⟩)) :
    xb' ∈ ((R.flow.restrict hJ).regularPartSpacetime ordConnected_Ioo halfRadiusWindow_nontrivial
      hcompat).sliceBall xa' D := by
  set SJ := (R.flow.restrict hJ).regularPartSpacetime ordConnected_Ioo
    halfRadiusWindow_nontrivial hcompat with hSJ
  have hopenJ : IsOpen (Subtype.val ⁻¹' Ioo (-3 / 4 : ℝ) (-1 / 4) : Set R.times) :=
    isOpen_Ioo.preimage continuous_subtype_val
  have hleftJ : ∀ t : Ioo (-3 / 4 : ℝ) (-1 / 4),
      IsLeftAccumulationTime (Ioo (-3 / 4 : ℝ) (-1 / 4)) t := by
    intro t
    have h1 : (-3 / 4 : ℝ) < t := t.2.1
    have h2 : (t : ℝ) < -1 / 4 := t.2.2
    refine isLeftAccumulationTime_of_ordConnected ordConnected_Ioo t
      ⟨⟨((-3 / 4 : ℝ) + t) / 2, ⟨by linarith, by linarith⟩⟩, ?_⟩
    exact show ((-3 / 4 : ℝ) + t) / 2 < (t : ℝ) by linarith
  let cJ := c.restrictFlowTime hJ ordConnected_Ioo hopenJ hleftJ
  let ψ := cJ.toRegularPartChart
  have hmemJ : (-1 / 2 : ℝ) ∈ Ioo (-3 / 4 : ℝ) (-1 / 4) := by norm_num
  have hnhds : c.times ∩ Ioo (-3 / 4 : ℝ) (-1 / 4) ∈ 𝓝 (-1 / 2 : ℝ) :=
    inter_mem (mem_interior_iff_mem_nhds.1 hint) (Ioo_mem_nhds (by norm_num) (by norm_num))
  have hs₀ : (-1 / 2 : ℝ) ∈ cJ.openTimes :=
    ⟨⟨hc, hmemJ⟩, mem_nhdsWithin_of_mem_nhds hnhds⟩
  let s₀ : ψ.times := ⟨-1 / 2, hs₀⟩
  have hψ : ∀ (q : c.Carrier) (x' : (R.flow.restrict hJ).regularPart),
      (R.flow.restrictSpaceTimeEquiv hJ (x' : (R.flow.restrict hJ).SpaceTime)).val =
        c.toSpaceTime (q, ⟨-1 / 2, hc⟩) → ψ (q, s₀) = x' := by
    intro q x' hx
    apply Subtype.ext
    apply (R.flow.restrictSpaceTimeEquiv hJ).injective
    apply Subtype.ext
    rw [hx]
    rfl
  rw [← hψ qa xa' hxa, ← hψ qb xb' hxb]
  have htime : SJ.time (ψ (qa, s₀)) = -1 / 2 := time_chart_apply SJ ψ (qa, s₀)
  refine ⟨(time_chart_apply SJ ψ (qb, s₀)).trans htime.symm, ?_⟩
  rw [htime]
  exact (SJ.sliceEDist_le (φ := ψ) ⟨cJ, rfl⟩ qa qb s₀ rfl).trans_lt hd

/-! ## Transfer of survival between chart-close floor limits -/

/-- **Survival passes to chart-close points.** If `c(q_a, -1/2)` is a within-`C` limit of row
points with `r_Rm ≥ 1/2` and survives on `[-1/2, -1/4)`, and `d_{g'_{-1/2}}(q_a, q_b) < 1/4`,
then `c(q_b, -1/2)` survives on `[-1/2, -1/4)`. -/
theorem halfForwardSurvives_of_chart_lt [NeZero (Module.finrank ℝ E)]
    (hdim : Module.finrank ℝ E = 4) (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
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
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ)))
    (hlim : IsLimitRowSlabLimit (h.limitRow Y hent) φ R C)
    (c : R.flow.RegularChart) (hc : (-1 / 2 : ℝ) ∈ c.times) (hint : (-1 / 2 : ℝ) ∈ interior c.times)
    (qa qb : c.Carrier)
    (hfl : ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ xs : ∀ n, (X (φ (σ n))).data.M,
      (∀ n, ENNReal.ofReal (1 / 2) ≤
        curvatureRadius (X (φ (σ n))).data.S (xs n) (z (φ (σ n))).time) ∧
      CentredLimitPointsConverge C σ (fun _ => -1 / 2) xs (c.toSpaceTime (qa, ⟨-1 / 2, hc⟩)))
    (hd : riemannianEDistOf (I := 𝓡 c.dim) (c.metric (-1 / 2)) qa qb < ENNReal.ofReal (1 / 4))
    (ha : CentredLimitHalfForwardSurvives R (c.toSpaceTime (qa, ⟨-1 / 2, hc⟩))) :
    CentredLimitHalfForwardSurvives R (c.toSpaceTime (qb, ⟨-1 / 2, hc⟩)) := by
  intro hJ hcompat xb' hxb s hs1 hs2
  obtain ⟨σ, hσ, xs, hrad, hxs⟩ := hfl
  obtain ⟨xa', hxa, hfin⟩ := centredLimitHalfRadiusSmoothNbhd hdim A X e y w T₀ L z p B δ D h Y
    hent φ R C hlim σ hσ xs hrad _ hxs hJ hcompat
  have htime : (((xa' : (R.flow.restrict hJ).SpaceTime).time : ℝ)) = -1 / 2 := by
    have h1 : (((R.flow.restrictSpaceTimeEquiv hJ
        (xa' : (R.flow.restrict hJ).SpaceTime)).val.time : ℝ)) =
        ((c.toSpaceTime (qa, ⟨-1 / 2, hc⟩)).time : ℝ) :=
      congrArg (fun v : R.flow.SpaceTime => (v.time : ℝ)) hxa
    exact h1.trans (centredLimitPointsConverge_time hxs)
  set ρ : ℝ := (s + 1 / 2 + 1 / 4) / 2 with hρ
  have hρ0 : 0 ≤ ρ := by rw [hρ]; linarith
  have hsq : Real.sqrt ρ ^ 2 = ρ := Real.sq_sqrt hρ0
  have hr4 : 1 / 4 < Real.sqrt ρ := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  have hr2 : Real.sqrt ρ < 1 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  have hH := isOpenUnscathed_full_of_survival R hJ hcompat xa' htime hfin
    (ha hJ hcompat xa' hxa) (Real.sqrt ρ) (by linarith) hr2
  have hmem := mem_sliceBall_of_chart_lt R hJ hcompat c hc hint qa qb
    (hd.trans_le (ENNReal.ofReal_le_ofReal hr4.le)) xa' xb' hxa hxb
  have hsJ : s ∈ Ioo (-3 / 4 : ℝ) (-1 / 4) := ⟨by linarith, hs2⟩
  refine hH.2 xb' hmem ⟨?_, hsJ⟩
  change s ∈ Ioo ((((xa' : (R.flow.restrict hJ).SpaceTime).time : ℝ)) - Real.sqrt ρ ^ 2)
    ((((xa' : (R.flow.restrict hJ).SpaceTime).time : ℝ)) + Real.sqrt ρ ^ 2)
  rw [hsq, htime]
  constructor <;> linarith

/-! ## The child -/

/-- **The open-closed child of P2, proved** (`CentredLimitComponentOpenClosedStatement`). -/
theorem centredLimitComponentOpenClosed : CentredLimitComponentOpenClosedStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim c hc hint _ K hK q₁ hq₁
  have hU : {q : c.Carrier | riemannianEDistOf (I := 𝓡 c.dim) (c.metric (-1 / 2)) q₁ q <
      ENNReal.ofReal (1 / 4)} ∈ 𝓝 q₁ := by
    have h := (c.eventually_riemannianEDistOf_metric_lt hc q₁
      (ENNReal.ofReal_pos.2 (show (0 : ℝ) < 1 / 4 by norm_num))).curry
    exact h.self_of_nhdsWithin ⟨mem_Iic.2 le_rfl, hc⟩
  refine ⟨_, hU, fun q₂ hq₂ => ⟨fun h₁ => ?_, fun h₂ => ?_⟩⟩
  · exact halfForwardSurvives_of_chart_lt hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim c
      hc hint q₁ q₂ (hK q₁ hq₁) hq₂.1 h₁
  · exact halfForwardSurvives_of_chart_lt hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim c
      hc hint q₂ q₁ (hK q₂ hq₂.2)
      ((riemannianEDistOf_comm _ _ _).trans_lt hq₂.1) h₂

end RicciFlow.Bamler.Structure
