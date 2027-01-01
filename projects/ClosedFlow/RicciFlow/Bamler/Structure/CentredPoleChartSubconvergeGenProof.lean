/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredBaseKernelLimitConvergenceGenProof
import RicciFlow.Bamler.Structure.CentredLimitCentreForwardSurvivalGenProof

/-! # (α-Gen) The centres subconverge to a regular chart point, along every subsequence

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, the Claim
(TeX lines 7110–7121). Target: `CentredPoleChartSubconvergeStatementGen E n`
(`CentredBaseKernelFloorGenSplit.lean:91`, job J133).

* `centredLimitCentreChartGen`: every within-`C` limit of the centres along a subsequence `κ`
  is `c₀(q₀, -1/2)` for a regular chart `c₀` of dimension `n` with `(-3/2, 0) ⊆ c₀.times`.
  Port of `centredLimitCentreChart` (`n = 4`); the body is the chart part of J137's
  `centredLimitCentreClaimGen_of_children` (`CentredLimitCentreClaimGenProof.lean:320`) with the
  proved (U1) `centredLimitCentreSmoothNbhdGen` and (U2) `centredLimitCentreForwardSurvivalGen`,
  both universal over `κ`.
* `centredPoleChartSubconvergeGen`: line-for-line port of `centredPoleChartSubconverge_of_chart`
  (`CentredBaseKernelFloorLimit.lean:121`): the Harnack floor `pastLimitRow_centre_floor` and
  `limitRowRegularScaleSubconverge'` along `κ` give `κ'` and `x∞`; the chart lemma places `x∞`.
* Corollaries: (D-Gen) and (α1′-Gen) over the two open (β-Gen) children.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Bamler.Entropy
open Bamler Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The centre chart in dimension `n`, along any subsequence.** Every within-`C` limit `x∞` of
the centres along `κ` is `c₀(q₀, -1/2)` for a regular chart `c₀` of `R` of dimension `n` with
`(-3/2, 0) ⊆ c₀.times` (Bamler III lines 7112–7121). -/
theorem centredLimitCentreChartGen {n : ℕ} [NeZero (Module.finrank ℝ E)]
    (hdim : Module.finrank ℝ E = n) (hn : 2 ≤ n) {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ} {s : ℕ → ℝ} {p : ∀ i, (X i).data.M}
    {B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ} {δ D : ℕ → ℝ}
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) {Y : ℝ}
    (hent : h.PastPoleEntropy Y) {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))}
    (hlim : IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C) {κ : ℕ → ℕ}
    (hκ : StrictMono κ) {xinf : R.flow.SpaceTime}
    (hx : CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun j => p (φ (κ j))) xinf) :
    ∃ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier) (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times),
      c₀.dim = n ∧ Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times ∧ c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩) = xinf := by
  have hR : R.times = Iic 0 := hlim.2.1
  have hJ : Ioo (-3 / 2 : ℝ) 0 ⊆ R.times := by
    rw [hR]
    exact fun r hr => le_of_lt hr.2
  have hcompat := restrict_regularCharts_compatible R.flow
    (hlim.2.2.2.1 (Iic 0) subset_rfl).concentrated hJ
  obtain ⟨x', hx'eq, hfin⟩ := centredLimitCentreSmoothNbhdGen hdim hn A X y s p B δ D h Y hent
    φ R C hlim κ hκ xinf hx hJ hcompat
  have hsurv := centredLimitCentreForwardSurvivalGen hdim hn A X y s p B δ D h Y hent φ R C hlim
    κ hκ xinf hx hJ hcompat x' hx'eq
  have htime := centredLimitCentre_restrict_time hx hJ hx'eq
  have hfull := centreFullHeights _ hfin hsurv htime
  have hxU := isUnscathed_of_centreFullHeights _ subset_rfl hfull htime
  obtain ⟨c₀, q₀, ht, hwin, heq⟩ :=
    exists_regularChart_of_isUnscathed_restrict R.flow hJ hcompat x' (A := 3 / 4)
      (by norm_num) hxU
  obtain ⟨c₁, a₁, ht₁, hd₁, heq₁⟩ := centredLimitCentreDimGen hdim h hent hlim hκ hx
  have heq' : c₀.toSpaceTime (q₀, ⟨_, ht⟩) = xinf := heq.trans hx'eq
  have hq₀ : (-1 / 2 : ℝ) ∈ c₀.times := by
    rw [← htime]
    exact ht
  refine ⟨c₀, q₀, hq₀, ?_, hwin, ?_⟩
  · exact (MetricFlow.RegularChart.dim_eq_of_toSpaceTime_eq_of_mem c₀ c₁ ht ht₁
      (heq'.trans heq₁.symm)).trans hd₁
  · refine Eq.trans ?_ heq'
    exact congrArg (fun s' => c₀.toSpaceTime (q₀, s')) (Subtype.ext htime.symm)

/-- **(α-Gen), proved.** Line-for-line port of `centredPoleChartSubconverge_of_chart`
(`CentredBaseKernelFloorLimit.lean:121`) over `centredLimitCentreChartGen`. -/
theorem centredPoleChartSubconvergeGen {n : ℕ} :
    CentredPoleChartSubconvergeStatementGen.{u} E n := by
  intro _ hdim hn A X y s p B δ D h Y hent φ R C hlim κ hκ
  obtain ⟨ρ, hρ, hfl⟩ := h.pastLimitRow_centre_floor Y hent
  obtain ⟨κ', hκ', xinf, xs, hxs, hc⟩ := limitRowRegularScaleSubconverge' (E := E) Y
    (h.pastLimitRow Y hent) (h.pastLimitRow_tolerance_tendsto Y hent) φ R C hlim (1 / 2)
    (by norm_num) ρ hρ κ hκ (fun _ => 1 / 2) tendsto_const_nhds
    (fun k => p (φ (κ k))) (fun k => hfl (φ (κ k)))
  have hx : CentredLimitPointsConverge C (κ ∘ κ') (fun _ => -1 / 2)
      (fun j => p (φ (κ (κ' j)))) xinf :=
    ⟨xs, fun j => ⟨(hxs j).1.trans (by norm_num), (hxs j).2⟩, hc⟩
  obtain ⟨c₀, q₀, hq₀, hd, ht, heq⟩ :=
    centredLimitCentreChartGen hdim hn h hent hlim (hκ.comp hκ') hx
  exact ⟨κ', hκ', c₀, q₀, hq₀, hd, ht, heq ▸ hx⟩

/-- **(D-Gen), the base-kernel floor, over the two open (β-Gen) children** (slice
identification and time shift); (α-Gen), (BP-Gen) and (γ-Gen) being proved. -/
theorem centredBaseKernelFloorGen_of_identification {n : ℕ}
    (ha : CentredBaseKernelChartSliceIdentificationStatementGen.{u} E n)
    (hb : CentredBaseKernelChartTimeShiftStatementGen.{u} E n) :
    CentredBaseKernelFloorStatementGen.{u} E n :=
  centredBaseKernelFloorGen_of_open centredPoleChartSubconvergeGen
    centredRepointedKernelPointLimitGen (centredBaseKernelLimitConvergenceGen_of_open ha hb)

/-- **(α1′-Gen) over the two open (β-Gen) children**, (α-Gen) being proved. -/
theorem centredLimitWindowCoordinateGen'_of_sliceTimeShift {n : ℕ}
    (ha : CentredBaseKernelChartSliceIdentificationStatementGen.{u} E n)
    (hb : CentredBaseKernelChartTimeShiftStatementGen.{u} E n) :
    CentredLimitWindowCoordinateStatementGen'.{u} E n :=
  centredLimitWindowCoordinateGen'_of_identification centredPoleChartSubconvergeGen ha hb

end RicciFlow.Bamler.Structure
