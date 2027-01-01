/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastCurvatureDecayGenSplit
import RicciFlow.Bamler.Structure.CentredLimitCentreDimProof
import RicciFlow.Bamler.Structure.CentredLimitCentreUnscathedProof
import RicciFlow.Bamler.Structure.CentredLimitPastRicciFlatGenProof

/-! # Decay child (2), the Claim of `Lem_improve_rrm_10`, in dimension `n`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, the Claim
(TeX lines 7110–7121); Bamler II `SYNConvParabNbhd` (Theorem 9.58), Definition 9.30,
Theorem 9.31(a). Target: `CentredLimitCentreClaimStatementGen E n`
(`CentredPastCurvatureDecayGenSplit.lean:225`, job J52).

The `n = 4` Claim is proved (`centredLimitCentreClaim_of_children`,
`CentredLimitCentreClaimProof.lean:149`) over subconvergence (`centredLimitCentreSubconverge`)
and the chart (`centredLimitCentreChart`, over `centredLimitCentreUnscathed_of_survival
centredLimitSmoothNbhd centredLimitCentreForwardSurvival` and `centredLimitCentreDim`). Every
node is stated over `CentredPastRows` (`e : E ≃L ℝ⁴`, `Fin 2`, two-scalar fiber), so none
applies to `CentredSplitRowsGen n` for `n ≠ 4`; the proofs read only the row fields
`centre_radius`, the slab, and the limit row. This file ports them:

* **Proved here, for every `n`:** the centre floors (`pastCentre_scalar_le`,
  `pastLimitRow_centre_radius`, `pastLimitRow_centre_potential`, `pastLimitRow_centre_floor`;
  port of `CentredLimitCentreSubconvergeProof.lean:93–184`), subconvergence
  (`centredLimitCentreSubconvergeGen`), the dimension (`centredLimitCentreDimGen`), the
  unscathed ball over two children (`centredLimitCentreUnscathedGen_of_children`, generic steps
  `centreFullHeights`, `isUnscathed_of_centreFullHeights` reused), the chart
  (`centredLimitCentreChartGen_of_children`), the Claim
  (`centredLimitCentreClaimGen_of_children`) and decay child (4)
  (`centredLimitPastRicciFlatGen_of_centreChildren`, via `centredLimitPastRicciFlatGen_of_claim`).
* **Children** (Gen ports of proved `n = 4` nodes at the centre window `J = (-3/2, 0)`):
  (U1) `CentredLimitCentreSmoothNbhdStatementGen`, (U2)
  `CentredLimitCentreForwardSurvivalStatementGen`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Bamler.Entropy RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The parabolic bound radius can only grow when the time domain shrinks. -/
private theorem parabolicBoundRadius_anti_domain_ccg {Q : Type*} {d : ℝ → Q → Q → ℝ≥0∞}
    {F : ℝ → Q → ℝ} {I J : Set ℝ} (hJI : J ⊆ I) (x : Q) (t : ℝ) :
    parabolicBoundRadius d F I x t ≤ parabolicBoundRadius d F J x t :=
  iSup₂_le fun r hr => le_iSup₂_of_le
    (f := fun r (_ : IsParabolicBoundRadius d F J x t r) => ENNReal.ofReal r) r
    ⟨hr.1, fun s hs => hr.2 s (hJI hs)⟩ le_rfl

/-- The Perelman potential of a positive density, as `-log u - (n/2) log(4πτ)`. -/
private theorem perelmanPotential_eq_ccg {Q : Type*} (n : ℕ) {τ : ℝ} (hτ : 0 < τ)
    (u : Q → ℝ) (x : Q) (hu : 0 < u x) :
    perelmanPotential n τ u x = -Real.log (u x) - (n : ℝ) / 2 * Real.log (4 * Real.pi * τ) := by
  have hpi := Real.pi_pos
  have hp := prefactor_pos n hτ
  unfold perelmanPotential
  rw [Real.log_div hu.ne' hp.ne']
  unfold perelmanDensityPrefactor
  rw [Real.rpow_eq_pow, Real.log_rpow (by positivity)]
  ring

/-! ## The centre floors (port of `CentredLimitCentreSubconvergeProof.lean:93–184`) -/

namespace CentredSplitRowsGen

variable {n : ℕ} {Φ : FiberFloorPack.{u} E (n - 2)} {A : ℝ}
  {X : ℕ → ClosedUnitRicciSource.{u} E} {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ}
  {s : ℕ → ℝ} {p : ∀ i, (X i).data.M} {B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ}
  {δ D : ℕ → ℝ}

/-- **Scalar curvature on the centre worldline.** For `r ∈ (0, 1/2]`, `R(pᵢ, sᵢ + 1/2 - r)` is
at most `n² (4/3)²`, from `r_Rm(pᵢ, sᵢ) ≥ 1`. -/
theorem pastCentre_scalar_le (h : CentredSplitRowsGen n Φ A X y s p B δ D) (i : ℕ) :
    ∀ r ∈ Ioc (0 : ℝ) (1 / 2),
      (X i).data.S.scalar (s i + 1 / 2 - r) (p i) ≤ centreScalarConstant E := by
  intro r hr
  have haz := h.pastStartAdd i
  have h916 : (3 / 4 : ℝ) ^ 2 = 9 / 16 := by norm_num
  have hs : s i + 1 / 2 - r ∈ (X i).domain.carrier :=
    (X i).domain.regular_subset (h.pastSlab i ⟨by linarith [hr.2], by linarith [hr.1]⟩)
  have hRm := RicciFlow.Bamler.Regularity.riemann_norm_le_of_curvatureRadius_lower_bound
    (X i).data.S one_pos (h.centre_radius i) (ρ := 3 / 4) ⟨by norm_num, by norm_num⟩ hs
    ⟨by linarith [hr.2, h916], by linarith [hr.1, h916]⟩ (y := p i)
    (by
      change riemannianEDistOf _ (p i) (p i) < _
      rw [riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.mpr (by norm_num))
  have hsc := scalar_abs_le_rm ((X i).data.S.base.metric (s i + 1 / 2 - r)) (p i)
  change |metricScalarAt ((X i).data.S.base.metric (s i + 1 / 2 - r)) (p i)| ≤
    (Module.finrank ℝ E : ℝ) ^ 2 * _ at hsc
  change metricScalarAt ((X i).data.S.base.metric (s i + 1 / 2 - r)) (p i) ≤ _
  unfold centreScalarConstant
  calc _ ≤ |metricScalarAt ((X i).data.S.base.metric (s i + 1 / 2 - r)) (p i)| :=
        le_abs_self _
    _ ≤ _ := hsc
    _ ≤ _ := mul_le_mul_of_nonneg_left hRm (by positivity)

variable [NeZero (Module.finrank ℝ E)]

/-- **Radius floor at the centre.** The row's curvature radius at `(pᵢ, sᵢ)` (shifted age `1/2`)
is at least `1`: the row is the original flow on a smaller time domain. -/
theorem pastLimitRow_centre_radius (h : CentredSplitRowsGen n Φ A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (i : ℕ) :
    ENNReal.ofReal 1 ≤ curvatureRadius (h.pastLimitRow Y hent i).S (p i)
      ((h.pastLimitRow Y hent i).T - 1 / 2) := by
  have hT : (h.pastLimitRow Y hent i).T - 1 / 2 = s i := add_sub_cancel_right _ _
  rw [hT]
  refine (h.centre_radius i).trans ?_
  unfold curvatureRadius
  refine parabolicBoundRadius_anti_domain_ccg ?_ _ _
  intro t ht
  exact (X i).domain.regular_subset (h.pastSlab i ht)

/-- **Potential floor at the centre.** The kernel potential of the pole `(pᵢ, sᵢ + 1/2)` at
`(pᵢ, sᵢ)` is at most `n² (4/3)² / 6` (diagonal Harnack bound for the regular-slab kernel). -/
theorem pastLimitRow_centre_potential (h : CentredSplitRowsGen n Φ A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (i : ℕ) :
    kernelPotential (h.pastLimitRow Y hent i).S.base.metric (h.pastLimitRow Y hent i).K
      ((h.pastLimitRow Y hent i).T - 1 / 2) (h.pastLimitRow Y hent i).T
      (h.pastLimitRow Y hent i).p (p i) ≤ centreScalarConstant E * (1 / 2) / 3 := by
  have hS : IsSolutionOn (X i).data.S := (X i).data.isSolution
  have hg : MetricFamilyLocallySmoothOn (X i).data.S.base.metric
      (splittingStart (s i) (δ i) 1) (s i + 1 / 2) :=
    hS.smoothMetric.locallySmoothOn_of_subset_regular (h.pastSlab i)
  have hK : IsEvolvingHeatKernel (X i).data.S.base.metric
      (splittingStart (s i) (δ i) 1) (s i + 1 / 2) (h.pastPoleSource i).kernel :=
    (h.pastPoleSource i).isKernel
  have hflow : Ioo (splittingStart (s i) (δ i) 1) (s i + 1 / 2) ⊆ (X i).domain.regular :=
    Ioo_subset_Icc_self.trans (h.pastSlab i)
  have hEnt := hK.weightedTerminalEntropyLaw hg
  have hdiag := hK.diagonalBoundaryLaw hg
  have haz := h.pastStartAdd i
  have hT : s i + 1 / 2 ∈ Ioc (splittingStart (s i) (δ i) 1) (s i + 1 / 2) :=
    ⟨h.pastStartLt i, le_rfl⟩
  have hτ : (1 / 2 : ℝ) ∈ Ioc 0 (s i + 1 / 2 - splittingStart (s i) (δ i) 1) :=
    ⟨by norm_num, by linarith⟩
  have hdg := (terminalDensity_diagonal_lower (X i).data.S hS hflow hg hK hEnt hdiag hT hτ
    (p i) (centreScalarConstant E) (h.pastCentre_scalar_le i)).1
  have hpos := terminalDensity_pos hK le_rfl hτ (p i) (p i)
  unfold terminalPotential at hdg
  rw [perelmanPotential_eq_ccg (τ := 1 / 2) _ (by norm_num) _ _ hpos] at hdg
  unfold kernelPotential
  rw [sub_sub_cancel]
  exact hdg

/-- **The floors at age `1/2`.** One `ρ > 0` gives `r_Rm ≥ ρ` and `f ≤ ρ⁻¹` at every centre. -/
theorem pastLimitRow_centre_floor (h : CentredSplitRowsGen n Φ A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ i, (h.pastLimitRow Y hent i).RegularScaleFloor' (1 / 2) ρ (p i) := by
  have hC := centreScalarConstant_nonneg (E := E)
  refine ⟨(centreScalarConstant E + 1)⁻¹, inv_pos.mpr (by linarith), fun i => ⟨?_, ?_⟩⟩
  · have hρ1 : (centreScalarConstant E + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    exact (ENNReal.ofReal_le_ofReal hρ1).trans (h.pastLimitRow_centre_radius Y hent i)
  · refine (h.pastLimitRow_centre_potential Y hent i).trans ?_
    rw [inv_inv]
    linarith

end CentredSplitRowsGen

/-! ## Subconvergence and dimension (ports of `centredLimitCentreSubconverge`,
`centredLimitCentreDim`) -/

section Proved

variable {n : ℕ} {Φ : FiberFloorPack.{u} E (n - 2)} {A : ℝ}
  {X : ℕ → ClosedUnitRicciSource.{u} E} {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ}
  {s : ℕ → ℝ} {p : ∀ i, (X i).data.M} {B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ}
  {δ D : ℕ → ℝ} [NeZero (Module.finrank ℝ E)]

/-- **The centres subconverge** (Bamler III lines 7111, 7115–7119), in dimension `n`. -/
theorem centredLimitCentreSubconvergeGen (h : CentredSplitRowsGen n Φ A X y s p B δ D) {Y : ℝ}
    (hent : h.PastPoleEntropy Y) {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))}
    (hlim : IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ xinf : R.flow.SpaceTime,
      CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun j => p (φ (κ j))) xinf := by
  obtain ⟨ρ, hρ, hfl⟩ := h.pastLimitRow_centre_floor Y hent
  obtain ⟨κ, hκ, xinf, xs, hxs, hc⟩ := limitRowRegularScaleSubconverge' (E := E) Y
    (h.pastLimitRow Y hent) (h.pastLimitRow_tolerance_tendsto Y hent) φ R C hlim (1 / 2)
    (by norm_num) ρ hρ id strictMono_id (fun _ => 1 / 2) tendsto_const_nhds
    (fun k => p (φ k)) (fun k => hfl (φ k))
  exact ⟨κ, hκ, xinf, xs, fun j => ⟨(hxs j).1.trans (by norm_num), (hxs j).2⟩, hc⟩

/-- **Every limit of the centres lies on a regular chart of dimension `n`** (Bamler III line
7112; Bamler II Definition 9.30, Theorem 9.31(a)). -/
theorem centredLimitCentreDimGen (hdim : Module.finrank ℝ E = n)
    (h : CentredSplitRowsGen n Φ A X y s p B δ D) {Y : ℝ}
    (hent : h.PastPoleEntropy Y) {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))}
    (hlim : IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C) {κ : ℕ → ℕ}
    (hκ : StrictMono κ) {xinf : R.flow.SpaceTime}
    (hx : CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun j => p (φ (κ j))) xinf) :
    ∃ (c : R.flow.RegularChart) (a : c.Carrier) (ht : (-1 / 2 : ℝ) ∈ c.times),
      c.dim = n ∧ c.toSpaceTime (a, ⟨-1 / 2, ht⟩) = xinf := by
  obtain ⟨ρ, hρ, hfl⟩ := h.pastLimitRow_centre_floor Y hent
  obtain ⟨xs, hxs, hc⟩ := hx
  have hmem := limitRowRegularScaleLimitSlice' (E := E) Y (h.pastLimitRow Y hent)
    (h.pastLimitRow_tolerance_tendsto Y hent) φ R C hlim (1 / 2) (by norm_num) ρ hρ κ hκ
    (fun _ => 1 / 2) tendsto_const_nhds (fun k => p (φ (κ k))) (fun k => hfl (φ (κ k))) xinf
    ⟨xs, fun j => ⟨(hxs j).1.trans (by norm_num), (hxs j).2⟩, hc⟩
  obtain ⟨c, ⟨hop, hd⟩, a, hca⟩ := MetricFlow.SliceManifold.mem_range_coe_iff.1 hmem
  have hneg : (-(1 / 2) : ℝ) = -1 / 2 := by norm_num
  have ht : (-1 / 2 : ℝ) ∈ c.times := hneg ▸ hop.1
  refine ⟨c, a, ht, hd.trans hdim, Eq.trans ?_ hca⟩
  exact congrArg (fun s' => c.toSpaceTime (a, s')) (Subtype.ext hneg.symm)

end Proved

/-! ## The children -/

/-- **(U1) Theorem 9.58 at the centre on the open window `J = (-3/2, 0)`**, in dimension `n`
(Bamler III lines 7112, 7142; Bamler II `SYNConvParabNbhd`, Theorem 9.58). Along every
`𝔽`-limit of the rows, every subsequence `κ` and every within-`C` limit `x∞` of the centres
`(pᵢ, sᵢ)` (shifted time `-1/2`): `x∞` is a regular point `x'` of `R|J`, and for every
`r' ∈ (0, 1)` some `T' ∈ (0, r'²]` with `-1/2 + T' ≤ 0` has `P°(x'; r', -r'², T')` unscathed in
`R|J`, with death of `x'` at `-1/2 + T'` if `T' < r'²` and `-1/2 + T' < 0`.

*`n = 4` counterpart: PROVED.* The conclusion of `centredLimitCentre_smoothNbhd_window`
(`CentredLimitCentreUnscathedProof.lean:93`, ~65 lines) over `centredLimitSmoothNbhd`
(`CentredLimitSmoothNbhdProof.lean:186`, 414-line file; general `r, t₀, b`, here `r = 1`,
`t₀ = -1/2`, `b = 0`). The proof reads the rows only through `h.limitRow`, its tolerance and
`h.slab` (`curvatureRadius_le_limitRow_shift`), with the generic `limitRowAlongWindowFamilyAt`
and the window `NashSupportRow'`; port: `CentredPastRows ↦ CentredSplitRowsGen`,
`(zᵢ).time ↦ sᵢ`, `limitRow ↦ pastLimitRow`, `slab ↦ pastSlab`, `radius ↦ centre_radius`.

*Why true.* `r_Rm(pᵢ, sᵢ) ≥ 1` (two-sided) bounds `|Rm|` on `P(pᵢ; 1, -1, 1)`; the row radius
dominates it (smaller time domain); Theorem 9.58 applies at every `r' < 1` to the window family
of the centres. Nothing reads `n` or the splitting maps (`n = 2, 3`: unchanged). -/
def CentredLimitCentreSmoothNbhdStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ xinf : R.flow.SpaceTime,
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun j => p (φ (κ j))) xinf →
    ∀ (hJ : Ioo (-3 / 2 : ℝ) 0 ⊆ R.times)
      (hcompat : ∀ c d : (R.flow.restrict hJ).RegularChart,
        c.toRegularPartChart.Compatible d.toRegularPartChart),
    ∃ x' : (R.flow.restrict hJ).regularPart,
      (R.flow.restrictSpaceTimeEquiv hJ (x' : (R.flow.restrict hJ).SpaceTime)).val = xinf ∧
      ∀ r' : ℝ, 0 < r' → r' < 1 → ∃ T' : ℝ, 0 < T' ∧ T' ≤ r' ^ 2 ∧ -1 / 2 + T' ≤ 0 ∧
        ((R.flow.restrict hJ).regularPartSpacetime ordConnected_Ioo centreWindow_nontrivial
          hcompat).IsOpenUnscathed x' r' (r' ^ 2) T' ∧
        (T' < r' ^ 2 → -1 / 2 + T' < 0 →
          ((((x' : (R.flow.restrict hJ).SpaceTime).time : ℝ)) + T') ∉
            ((R.flow.restrict hJ).regularPartSpacetime ordConnected_Ioo centreWindow_nontrivial
              hcompat).survivalTimes x')

/-- **(U2) Forward survival of the limit of the centres on `[-1/2, 0)`**, in dimension `n`
(Bamler III lines 7112–7118, 7139–7142). On the window `J = (-3/2, 0)`, every regular point
`x'` of `R|J` over a within-`C` limit `x∞` of the centres survives in the regular part of `R|J`
to every `t ∈ [-1/2, 0)`.

*`n = 4` counterpart: PROVED.* `centredLimitCentreForwardSurvival_centreWindow
centredLimitCentreForwardSurvival` (`CentredLimitCentreForwardSurvival.lean:112`;
`CentredLimitCentreForwardSurvivalClosed.lean:31`) = `..._of_children
centredLimitForwardDeathDensity limitRowSurvivorTransport`
(`CentredLimitCentreForwardSurvivalChildren.lean:117`, 35 lines). `limitRowSurvivorTransport`
and `limitRowRegularDensityLowerPass` are dimension-free (reuse); to port:
`CentredPastRows.limitRow_centre_kernel_floor` and `centredLimitForwardDeathDensity`
(`CentredLimitForwardDeathDensityProof.lean`, 301-line file, over the half-radius smooth
neighbourhood). Split first (~500 lines).

*Why true.* Row floor: the pole kernel `K(pᵢ, sᵢ + 1/2; pᵢ, t) ≥ c > 0` on the forward window
(on-diagonal lower bound under `r_Rm(pᵢ, sᵢ) ≥ 1`); the floor passes to the limit density along
the worldline of `x'`; Theorem 9.58(b) makes that density small before a death time,
contradiction. Nothing reads `n` or the splitting maps (`n = 2, 3`: unchanged). -/
def CentredLimitCentreForwardSurvivalStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ xinf : R.flow.SpaceTime,
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun j => p (φ (κ j))) xinf →
    ∀ (hJ : Ioo (-3 / 2 : ℝ) 0 ⊆ R.times)
      (hcompat : ∀ c d : (R.flow.restrict hJ).RegularChart,
        c.toRegularPartChart.Compatible d.toRegularPartChart)
      (x' : (R.flow.restrict hJ).regularPart),
      (R.flow.restrictSpaceTimeEquiv hJ (x' : (R.flow.restrict hJ).SpaceTime)).val = xinf →
      ∀ t : ℝ, -1 / 2 ≤ t → t < 0 →
        t ∈ ((R.flow.restrict hJ).regularPartSpacetime ordConnected_Ioo centreWindow_nontrivial
          hcompat).survivalTimes x'

/-! ## The assembly -/

/-- **The Claim in dimension `n`, over (U1) and (U2)** (Bamler III lines 7110–7121): the
subconvergence gives `κ` and `x∞`; (U1), (U2) and the generic full-heights steps make
`P(x'; 3/4, -10, 10)` unscathed in `R|(-3/2, 0)`; the open-window realization lifts it to a chart
`c₀` of `R` with `(-3/2, 0) ⊆ c₀.times`, of dimension `n` by `centredLimitCentreDimGen`. -/
theorem centredLimitCentreClaimGen_of_children {n : ℕ}
    (hU1 : CentredLimitCentreSmoothNbhdStatementGen.{u} E n)
    (hU2 : CentredLimitCentreForwardSurvivalStatementGen.{u} E n) :
    CentredLimitCentreClaimStatementGen.{u} E n := by
  intro _ hdim hn A X y s p B δ D h Y hent φ R C hlim
  obtain ⟨κ, hκ, xinf, hx⟩ := centredLimitCentreSubconvergeGen h hent hlim
  have hR : R.times = Iic 0 := hlim.2.1
  have hJ : Ioo (-3 / 2 : ℝ) 0 ⊆ R.times := by
    rw [hR]
    exact fun r hr => le_of_lt hr.2
  have hcompat := restrict_regularCharts_compatible R.flow
    (hlim.2.2.2.1 (Iic 0) subset_rfl).concentrated hJ
  obtain ⟨x', hx'eq, hfin⟩ :=
    hU1 hdim hn A X y s p B δ D h Y hent φ R C hlim κ hκ xinf hx hJ hcompat
  have hsurv := hU2 hdim hn A X y s p B δ D h Y hent φ R C hlim κ hκ xinf hx hJ hcompat x' hx'eq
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
  have heq'' : c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩) = xinf := by
    refine Eq.trans ?_ heq'
    exact congrArg (fun s' => c₀.toSpaceTime (q₀, s')) (Subtype.ext htime.symm)
  refine ⟨κ, hκ, c₀, q₀, hq₀, ?_, hwin, heq'' ▸ hx⟩
  exact (MetricFlow.RegularChart.dim_eq_of_toSpaceTime_eq_of_mem c₀ c₁ ht ht₁
    (heq'.trans heq₁.symm)).trans hd₁

/-- **Decay child (4), `Ric ≡ 0` on `ℛ_{(-∞,-1)}`, over (U1) and (U2)**
(`centredLimitPastRicciFlatGen_of_claim`, J84). -/
theorem centredLimitPastRicciFlatGen_of_centreChildren {n : ℕ}
    (hU1 : CentredLimitCentreSmoothNbhdStatementGen.{u} E n)
    (hU2 : CentredLimitCentreForwardSurvivalStatementGen.{u} E n) :
    CentredLimitPastRicciFlatStatementGen.{u} E n :=
  centredLimitPastRicciFlatGen_of_claim (centredLimitCentreClaimGen_of_children hU1 hU2)

end RicciFlow.Bamler.Structure
