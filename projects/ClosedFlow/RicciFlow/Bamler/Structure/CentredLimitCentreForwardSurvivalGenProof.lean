/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitCentreSmoothNbhdGenProof
import RicciFlow.Bamler.Structure.CentredLimitCentreForwardSurvivalClosed

/-! # (U2) Forward survival of the limit of the centres in dimension `n`, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 7112–7118, 7139–7142; Bamler II
Theorem 9.58(b). Line-for-line ports from `CentredPastRows` to `CentredSplitRowsGen n Φ`
(`(zᵢ).time ↦ sᵢ`, `limitRow ↦ pastLimitRow`, `slab ↦ pastSlab`, `radius ↦ centre_radius`):

* `pastLimitRow_centre_kernel_floor` (of `limitRow_centre_kernel_floor`,
  `CentredLimitCentreForwardSurvivalRowFloor.lean:56`);
* `centredLimitForwardDeathDensityGen` (of `centredLimitForwardDeathDensity`,
  `CentredLimitForwardDeathDensityProof.lean:116`);
* `centredLimitCentreForwardSurvivalGen'` (of `centredLimitCentreForwardSurvival_of_children`,
  `CentredLimitCentreForwardSurvivalChildren.lean:117`, with the dimension-free
  `limitRowSurvivorTransport` and `limitRowRegularDensityLowerPass`);
* `centredLimitCentreForwardSurvivalGen`: child (U2) (`r = 1`, `b = 0`).

With (U1) (`centredLimitCentreSmoothNbhdGen`) this proves the Claim
(`centredLimitCentreClaimGen`) and decay child (4) (`centredLimitPastRicciFlatGen`) for every
`n`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Manifold.Coarea
open RicciFlow.Geometry RicciFlow.Geometry.RicciFlowSpacetime
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace CentredSplitRowsGen

variable {n : ℕ} {Φ : FiberFloorPack.{u} E (n - 2)} {A : ℝ}
  {X : ℕ → ClosedUnitRicciSource.{u} E} {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ}
  {s : ℕ → ℝ} {p : ∀ i, (X i).data.M} {B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ}
  {δ D : ℕ → ℝ} [NeZero (Module.finrank ℝ E)]

/-- **The row radius dominates the source radius** at every time. -/
theorem pastCurvatureRadius_le_limitRow_at (h : CentredSplitRowsGen n Φ A X y s p B δ D)
    (Y : ℝ) (hent : h.PastPoleEntropy Y) (i : ℕ) (q : (X i).data.M) (t : ℝ) :
    curvatureRadius (X i).data.S q t ≤ curvatureRadius (h.pastLimitRow Y hent i).S q t := by
  unfold curvatureRadius
  refine parabolicBoundRadius_anti_domain_hr ?_ _ _
  intro t' ht'
  exact (X i).domain.regular_subset (h.pastSlab i ht')

/-- **The row diagonal floor on the forward window**: one `c > 0` with
`K(pᵢ, sᵢ + 1/2; pᵢ, sᵢ + 1/2 + t) ≥ c` for every row and every `t ∈ [-1/2, 0)`. -/
theorem pastLimitRow_centre_kernel_floor (h : CentredSplitRowsGen n Φ A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) :
    ∃ c : ℝ, 0 < c ∧ ∀ i, ∀ t ∈ Ico (-1 / 2 : ℝ) 0,
      c ≤ (h.pastLimitRow Y hent i).K (h.pastLimitRow Y hent i).p (h.pastLimitRow Y hent i).T
        (p i) ((h.pastLimitRow Y hent i).T + t) := by
  set nr : ℝ := (Module.finrank ℝ E : ℝ) with hnr
  set Cs : ℝ := centreScalarConstant E with hCs
  have hC0 : 0 ≤ Cs := centreScalarConstant_nonneg
  refine ⟨(2 * Real.pi) ^ (-nr / 2) * Real.exp (-Cs / 6), by positivity, ?_⟩
  intro i t ht
  have hS : IsSolutionOn (X i).data.S := (X i).data.isSolution
  have hg : MetricFamilyLocallySmoothOn (X i).data.S.base.metric
      (splittingStart (s i) (δ i) 1) ((s i) + 1 / 2) :=
    hS.smoothMetric.locallySmoothOn_of_subset_regular (h.pastSlab i)
  have hK : IsEvolvingHeatKernel (X i).data.S.base.metric
      (splittingStart (s i) (δ i) 1) ((s i) + 1 / 2) (h.pastPoleSource i).kernel :=
    (h.pastPoleSource i).isKernel
  have hflow : Ioo (splittingStart (s i) (δ i) 1) ((s i) + 1 / 2) ⊆
      (X i).domain.regular := Ioo_subset_Icc_self.trans (h.pastSlab i)
  have hEnt := hK.weightedTerminalEntropyLaw hg
  have hdiag := hK.diagonalBoundaryLaw hg
  have haz := h.pastStartAdd i
  have hT : (s i) + 1 / 2 ∈ Ioc (splittingStart (s i) (δ i) 1) ((s i) + 1 / 2) :=
    ⟨h.pastStartLt i, le_rfl⟩
  have hτ0 : 0 < -t := by linarith [ht.2]
  have hτ1 : -t ≤ 1 / 2 := by linarith [ht.1]
  have hτ : -t ∈ Ioc 0 ((s i) + 1 / 2 - splittingStart (s i) (δ i) 1) :=
    ⟨hτ0, by linarith⟩
  have hdg := (terminalDensity_diagonal_lower (X i).data.S hS hflow hg hK hEnt hdiag hT hτ
    (p i) Cs (fun ρ hρ => h.pastCentre_scalar_le i ρ ⟨hρ.1, hρ.2.trans hτ1⟩)).2
  have hval : terminalDensity (h.pastPoleSource i).kernel (p i) ((s i) + 1 / 2) (-t) (p i) =
      (h.pastLimitRow Y hent i).K (h.pastLimitRow Y hent i).p (h.pastLimitRow Y hent i).T (p i)
        ((h.pastLimitRow Y hent i).T + t) := by
    unfold terminalDensity
    congr 1
    ring
  rw [← hval]
  refine le_trans ?_ hdg
  have h1 : (2 * Real.pi) ^ (-nr / 2) ≤ (4 * Real.pi * -t) ^ (-nr / 2) := by
    apply Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [Real.pi_pos])
    have : (0 : ℝ) ≤ nr := by positivity
    linarith
  have h2 : Real.exp (-Cs / 6) ≤ Real.exp (-Cs * -t / 3) :=
    Real.exp_le_exp.mpr (by nlinarith)
  exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)

end CentredSplitRowsGen

/-- **Death density in dimension `n`** (port of `CentredLimitForwardDeathDensityStatement`,
child (ii) of P1): if a regular point `x'` of `R|J` over the limit of row points with
`r_Rm ≥ r` dies at `s ∈ [t₀, b)`, the limit density along its worldline drops below every
`ε > 0` before `s`. -/
def CentredLimitForwardDeathDensityStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (r t₀ b : ℝ) (hr : 0 < r) (htb : t₀ < b), b ≤ t₀ + r ^ 2 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    ∀ hlim : IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C,
    ∀ σ : ℕ → ℕ, StrictMono σ → ∀ xs : ∀ j, (X (φ (σ j))).data.M,
    (∀ j, ENNReal.ofReal r ≤
      curvatureRadius (X (φ (σ j))).data.S (xs j) (s (φ (σ j)) + 1 / 2 + t₀)) →
    ∀ x : R.flow.SpaceTime, CentredLimitPointsConverge C σ (fun _ => t₀) xs x →
    ∀ (hJ : Ioo (t₀ - r ^ 2) b ⊆ R.times)
      (hcompat : ∀ c d : (R.flow.restrict hJ).RegularChart,
        c.toRegularPartChart.Compatible d.toRegularPartChart)
      (x' : (R.flow.restrict hJ).regularPart),
      (R.flow.restrictSpaceTimeEquiv hJ (x' : (R.flow.restrict hJ).SpaceTime)).val = x →
      ∀ s' : ℝ, t₀ ≤ s' → s' < b →
        s' ∉ ((R.flow.restrict hJ).regularPartSpacetime ordConnected_Ioo
          (Ioo_nontrivial_of_lt (forwardWindow_lt hr htb)) hcompat).survivalTimes x' →
        ∀ ε : ℝ, 0 < ε → ∃ t ∈ Ico t₀ s', ∃ zz : (R.flow.restrict hJ).regularPart,
          ((R.flow.restrict hJ).regularPartSpacetime ordConnected_Ioo
            (Ioo_nontrivial_of_lt (forwardWindow_lt hr htb)) hcompat).SurvivesTo x' t zz ∧
          limitRowStarDensity R hlim.2.1
            (R.flow.restrictSpaceTimeEquiv hJ (zz : (R.flow.restrict hJ).SpaceTime)).val < ε

/-- **Death density in dimension `n`, proved** (port of `centredLimitForwardDeathDensity`). -/
theorem centredLimitForwardDeathDensityGen {n : ℕ} :
    CentredLimitForwardDeathDensityStatementGen.{u} E n := by
  intro _ _ _ r t₀ b hr htb hb A X y sr p B δ D h Y hent φ R C hlim σ hσ xs hrad x hx hJ
    hcompat x' hx' s hs hsb hns ε hε
  have htol := h.pastLimitRow_tolerance_tendsto Y hent
  have hxt : (x.time : ℝ) = t₀ := centredLimitPointsConverge_time hx
  have hR : R.times = Iic 0 := hlim.2.1
  have hmem : ∀ s' : ℝ, s' ≤ 0 → s' ∈ R.times := fun s' h' => by rw [hR]; exact h'
  -- the death time is negative
  have hs0 : s < 0 := by
    have hm : (s + b) / 2 ∈ R.times := hJ ⟨by nlinarith [pow_pos hr 2], by linarith⟩
    rw [hR] at hm
    have hm' : (s + b) / 2 ≤ 0 := hm
    linarith
  have hp0 : (x.time : ℝ) < 0 := by rw [hxt]; linarith
  have hp : LimitRowAlongPointsConverge C σ (fun _ => t₀) xs x := hx
  obtain ⟨M, -, hSw, Xw, hX0, hXc, hXk⟩ := limitRowAlongWindowFamily' Y (h.pastLimitRow Y hent)
    htol φ R C hlim σ hσ (fun _ => t₀) xs x hp0 hp
  have hXt : ((Xw none).time : ℝ) = t₀ :=
    (congrArg (fun v : R.flow.SpaceTime => (v.time : ℝ)) hX0).trans hxt
  have hInw : ∀ o,
      (limitRowWindow (h.pastLimitRow Y hent) (φ ∘ σ) R M ((x.time : ℝ) - 1) o).times.Nontrivial :=
    fun o => hSw.nontrivial_times o ⟨(Xw o).time, (Xw o).time.2⟩
  -- the radius `r'` and the height `Tp`
  set r' : ℝ := Real.sqrt (((s - t₀) + r ^ 2) / 2) with hr'def
  have hr2 : s - t₀ < r ^ 2 := by linarith
  have hst : 0 ≤ s - t₀ := by linarith
  have hr'sq : r' ^ 2 = ((s - t₀) + r ^ 2) / 2 := Real.sq_sqrt (by nlinarith [pow_pos hr 2])
  have hr'0 : 0 < r' := Real.sqrt_pos.2 (by nlinarith [pow_pos hr 2])
  have hr'r : r' < r := by
    rw [hr'def, Real.sqrt_lt' hr]
    linarith
  set Tp : ℝ := min (r' ^ 2) (s / 2 - t₀)
  have hTpr : Tp ≤ r' ^ 2 := min_le_left _ _
  have hTps : Tp ≤ s / 2 - t₀ := min_le_right _ _
  have hTpgt : s - t₀ < Tp := lt_min (by rw [hr'sq]; linarith) (by linarith)
  have hTp0 : 0 < Tp := by linarith
  -- the row radius along the window family
  have hev : ∀ᶠ k in atTop, ENNReal.ofReal r' <
      (limitRowWindowNashSupportRow' (h.pastLimitRow Y hent) (φ ∘ σ) R M ((x.time : ℝ) - 1)
        k).radius
        (Xw (some k)) := by
    refine Eventually.of_forall fun k => ?_
    have h1 := (hrad (k + M)).trans
      (h.pastCurvatureRadius_le_limitRow_at Y hent _ (xs (k + M)) _)
    have h2 := h1.trans ((h.pastLimitRow Y hent (φ (σ (k + M)))).curvatureRadius_le_pstarSolution
      (xs (k + M)) t₀)
    have e1 : ((Xw (some k)).time : ℝ) = t₀ := (hXk k).1
    have e2 : ((Xw (some k)).point.val : (h.pastLimitRow Y hent (φ (σ (k + M)))).M) = xs (k + M) :=
      (hXk k).2
    refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hr).2 hr'r) ?_
    change ENNReal.ofReal r ≤ curvatureRadius
      (h.pastLimitRow Y hent (φ (σ (k + M)))).pstarSolution (Xw (some k)).point.val
      ((Xw (some k)).time : ℝ)
    exact le_of_le_of_eq h2 (congrArg₂ (fun (q : (h.pastLimitRow Y hent (φ (σ (k + M)))).M)
      (t : ℝ) => curvatureRadius (h.pastLimitRow Y hent (φ (σ (k + M)))).pstarSolution q t)
      e2 e1).symm
  -- the window as an open time restriction of `R`
  have hI : R.times.OrdConnected := by rw [hR]; exact ordConnected_Iic
  have hIn : R.times.Nontrivial := by
    rw [hR]
    exact ⟨-1, by norm_num [mem_Iic], 0, by norm_num [mem_Iic], by norm_num⟩
  have hc : ∀ c d : R.flow.RegularChart, c.toRegularPartChart.Compatible d.toRegularPartChart :=
    RegularChart.compatible_toRegularPartChart_of_transitionsTimeIndependent
      (transitionsTimeIndependent_of_isHConcentrated
        RicciFlow.Analysis.Heat.localInitialRegularity
        (hlim.2.2.2.1 (Iic 0) subset_rfl).concentrated)
  have hJw : ((Iic (0 : ℝ) ∩ Ioo ((x.time : ℝ) - 1) 0) ∩ R.times).OrdConnected :=
    (ordConnected_Iic.inter ordConnected_Ioo).inter hI
  have hJmem : ∀ s' : ℝ, ((x.time : ℝ) - 1) < s' → s' < 0 →
      s' ∈ (Iic (0 : ℝ) ∩ Ioo ((x.time : ℝ) - 1) 0) ∩ R.times :=
    fun s' h1 h2 => ⟨⟨h2.le, h1, h2⟩, hmem s' h2.le⟩
  have hopen : IsOpen (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo ((x.time : ℝ) - 1) 0) ∩ R.times) :
      Set R.times) := by
    have he : (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo ((x.time : ℝ) - 1) 0) ∩ R.times) :
        Set R.times) =
        {t : R.times | ((x.time : ℝ) - 1) < (t : ℝ)} ∩ {t : R.times | (t : ℝ) < 0} := by
      ext t
      exact ⟨fun h => ⟨h.1.2.1, h.1.2.2⟩,
        fun h => ⟨⟨(show (t : ℝ) < 0 from h.2).le, h.1, h.2⟩, t.2⟩⟩
    rw [he]
    exact (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  have hleft : ∀ t : ((Iic (0 : ℝ) ∩ Ioo ((x.time : ℝ) - 1) 0) ∩ R.times : Set ℝ),
      IsLeftAccumulationTime ((Iic (0 : ℝ) ∩ Ioo ((x.time : ℝ) - 1) 0) ∩ R.times) t := by
    intro t
    have h1 : ((x.time : ℝ) - 1) < (t : ℝ) := t.2.1.2.1
    have h2 : (t : ℝ) < 0 := t.2.1.2.2
    exact isLeftAccumulationTime_of_ordConnected hJw t
      ⟨⟨(((x.time : ℝ) - 1) + t) / 2, hJmem _ (by linarith) (by linarith)⟩,
        show (((x.time : ℝ) - 1) + t) / 2 < (t : ℝ) by linarith⟩
  have hcJw := hSw.regularPartsCompatible' none
  -- the window `J = (t₀ - r², b)` as an open time restriction of `R`
  have hopenJ : IsOpen (Subtype.val ⁻¹' Ioo (t₀ - r ^ 2) b : Set R.times) :=
    isOpen_Ioo.preimage continuous_subtype_val
  have hleftJ : ∀ t : Ioo (t₀ - r ^ 2) b, IsLeftAccumulationTime (Ioo (t₀ - r ^ 2) b) t := by
    intro t
    have h1 : t₀ - r ^ 2 < t := t.2.1
    have h2 : (t : ℝ) < b := t.2.2
    refine isLeftAccumulationTime_of_ordConnected ordConnected_Ioo t
      ⟨⟨((t₀ - r ^ 2) + t) / 2, ⟨by linarith, by linarith⟩⟩, ?_⟩
    exact show ((t₀ - r ^ 2) + t) / 2 < (t : ℝ) by linarith
  have hJn : (Ioo (t₀ - r ^ 2) b).Nontrivial := Ioo_nontrivial_of_lt (forwardWindow_lt hr htb)
  -- Theorem 9.24 with clause (b) at radius `r'` and height `Tp`
  have hsTp : ∃ s' ∈ Iic (0 : ℝ) ∩ Ioo ((x.time : ℝ) - 1) 0, ((Xw none).time : ℝ) + Tp < s' :=
    ⟨s / 4, (hJmem _ (by rw [hxt]; linarith) (by linarith)).1, by rw [hXt]; linarith⟩
  obtain ⟨hreg, T', hT', hU, hdens⟩ := lem1516g_finite_density hSw hInw one_pos
    (limitRowWindowNashSupportRow' (h.pastLimitRow Y hent) (φ ∘ σ) R M ((x.time : ℝ) - 1))
    ⟨0, fun _ => le_rfl⟩ Xw hXc hr'0 hTp0 hTpr hsTp hev
  let xr : (R.flow.restrict (inter_subset_right :
    (Iic (0 : ℝ) ∩ Ioo ((x.time : ℝ) - 1) 0) ∩ R.times ⊆ R.times)).regularPart := ⟨Xw none, hreg⟩
  have hxrt : ((xr.1.time : ℝ)) = t₀ := hXt
  set SW := (R.flow.restrict (inter_subset_right :
    (Iic (0 : ℝ) ∩ Ioo ((x.time : ℝ) - 1) 0) ∩ R.times ⊆ R.times)).regularPartSpacetime hJw
      (hInw none) hcJw
  set SJ := (R.flow.restrict hJ).regularPartSpacetime ordConnected_Ioo hJn hcompat
  set eW := restrictRegularPartHomeomorph (F := R.flow) inter_subset_right hJw hopen hleft
  set eJ := restrictRegularPartHomeomorph (F := R.flow) hJ ordConnected_Ioo hopenJ hleftJ
  have hxe : (eJ x').val = (eW xr).val := by
    apply Subtype.ext
    rw [restrictRegularPartHomeomorph_apply, restrictRegularPartHomeomorph_apply]
    exact hx'.trans hX0.symm
  -- survivors in the window are survivors in `R|J`
  have htrans : ∀ (t : ℝ) (zW : (R.flow.restrict (inter_subset_right :
      (Iic (0 : ℝ) ∩ Ioo ((x.time : ℝ) - 1) 0) ∩ R.times ⊆ R.times)).regularPart),
      t₀ ≤ t → t < b → SW.SurvivesTo xr t zW →
      ∃ zJ : (R.flow.restrict hJ).regularPart, SJ.SurvivesTo x' t zJ ∧
        (R.flow.restrictSpaceTimeEquiv hJ (zJ : (R.flow.restrict hJ).SpaceTime)).val =
          (R.flow.restrictSpaceTimeEquiv inter_subset_right
            (zW : (R.flow.restrict (inter_subset_right :
              (Iic (0 : ℝ) ∩ Ioo ((x.time : ℝ) - 1) 0) ∩ R.times ⊆ R.times)).SpaceTime)).val := by
    intro t zW ht1 ht2 hsW
    have hSR := (survivesTo_restrictRegularPart_iff inter_subset_right hJw hopen hleft hI hIn
      (hInw none) hc hcJw xr zW t).mp hsW
    have htz : ((((eW zW).val : R.flow.regularPart) : R.flow.SpaceTime).time : ℝ) = t :=
      hSR.time_eq
    have htJ : ((((eW zW).val : R.flow.regularPart) : R.flow.SpaceTime).time : ℝ) ∈
        Ioo (t₀ - r ^ 2) b := by
      rw [htz]
      exact ⟨by nlinarith [pow_pos hr 2], ht2⟩
    let zJ : (R.flow.restrict hJ).regularPart := eJ.symm ⟨(eW zW).val, htJ⟩
    have hez : (eJ zJ).val = (eW zW).val := congrArg Subtype.val (eJ.apply_symm_apply _)
    refine ⟨zJ, ?_, ?_⟩
    · refine (survivesTo_restrictRegularPart_iff hJ ordConnected_Ioo hopenJ hleftJ hI hIn hJn hc
        hcompat x' zJ t).mpr ?_
      change (R.flow.regularPartSpacetime hI hIn hc).SurvivesTo (eJ x').val t (eJ zJ).val
      rw [hxe, hez]
      exact hSR
    · exact congrArg Subtype.val hez
  -- survival in the window below `t₀ + T'`
  have hsurvW : ∀ t : ℝ, t₀ ≤ t → t < t₀ + T' → t < 0 → t ∈ SW.survivalTimes xr := by
    intro t ht1 ht2 ht3
    refine hU.2 xr (mem_sliceBall_self _ hr'0) ⟨⟨?_, ?_⟩, hJmem t (by rw [hxt]; linarith) ht3⟩
    · change ((xr.1.time : ℝ)) - r' ^ 2 < t
      rw [hxrt]
      nlinarith [pow_pos hr'0 2]
    · change t < ((xr.1.time : ℝ)) + T'
      rw [hxrt]
      exact ht2
  -- the death time is at least `t₀ + T'`
  have hTs : t₀ + T' ≤ s := by
    by_contra hlt
    push Not at hlt
    have hsW := hsurvW s hs hlt hs0
    obtain ⟨zJ, hzJ, -⟩ := htrans s _ hs hsb (survivesTo_survivalPoint hsW)
    exact hns hzJ.mem_survivalTimes
  have hlt : T' < Tp := by linarith
  have hguard : ∃ s' ∈ Iic (0 : ℝ) ∩ Ioo ((x.time : ℝ) - 1) 0, ((Xw none).time : ℝ) + T' < s' :=
    ⟨s / 4, (hJmem _ (by rw [hxt]; linarith) (by linarith)).1, by rw [hXt]; linarith⟩
  have hsup := hdens hlt hguard _
    (limitRowWindowLimitDensity (E := E) Y (h.pastLimitRow Y hent) (φ ∘ σ) R hR M
      ((x.time : ℝ) - 1) (((Xw none).time : ℝ) + T'))
  obtain ⟨δ', hδ', hd⟩ := hsup ε hε
  -- a survivor just below `t₀ + T'`
  set t : ℝ := max t₀ (t₀ + T' - δ' / 2)
  have ht1 : t₀ ≤ t := le_max_left _ _
  have ht2 : t₀ + T' - δ' / 2 ≤ t := le_max_right _ _
  have ht3 : t < t₀ + T' := max_lt (by linarith [hT'.1]) (by linarith)
  have hsW := hsurvW t ht1 ht3 (by linarith)
  have hzW := survivesTo_survivalPoint hsW
  have hval := hd t (by rw [hXt]; exact ⟨by linarith, ht3⟩) xr
    (mem_sliceBall_self _ (by linarith)) _ hzW
  obtain ⟨zJ, hzJ, hzeq⟩ := htrans t _ ht1 (by linarith) hzW
  refine ⟨t, ⟨ht1, by linarith⟩, zJ, hzJ, ?_⟩
  rw [hzeq]
  exact hval

/-- **Forward survival of the limit of the centres in dimension `n`, general `r ≤ 1`, `b`**
(port of `centredLimitCentreForwardSurvival_of_children`). -/
theorem centredLimitCentreForwardSurvivalGen' {n : ℕ} [NeZero (Module.finrank ℝ E)]
    (hdim : Module.finrank ℝ E = n) (hn : 2 ≤ n) (r b : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (htb : (-1 / 2 : ℝ) < b) (hb : b ≤ -1 / 2 + r ^ 2) {A : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ}
    {sr : ℕ → ℝ} {p : ∀ i, (X i).data.M} {B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ}
    {δ D : ℕ → ℝ} (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y sr p B δ D) {Y : ℝ}
    (hent : h.PastPoleEntropy Y) {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))}
    (hlim : IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C) {κ : ℕ → ℕ} (hκ : StrictMono κ)
    {x : R.flow.SpaceTime}
    (hx : CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun j => p (φ (κ j))) x)
    (hJ : Ioo (-1 / 2 - r ^ 2) b ⊆ R.times)
    (hcompat : ∀ c d : (R.flow.restrict hJ).RegularChart,
      c.toRegularPartChart.Compatible d.toRegularPartChart)
    (x' : (R.flow.restrict hJ).regularPart)
    (hx' : (R.flow.restrictSpaceTimeEquiv hJ (x' : (R.flow.restrict hJ).SpaceTime)).val = x)
    (s : ℝ) (hs : -1 / 2 ≤ s) (hsb : s < b) :
    s ∈ ((R.flow.restrict hJ).regularPartSpacetime ordConnected_Ioo
      (Ioo_nontrivial_of_lt (forwardWindow_lt hr htb)) hcompat).survivalTimes x' := by
  by_contra hns
  have hR : R.times = Iic 0 := hlim.2.1
  have hb0 : b ≤ 0 := le_zero_of_Ioo_subset_Iic (forwardWindow_lt hr htb) (hR ▸ hJ)
  obtain ⟨c, hc, hfl⟩ := h.pastLimitRow_centre_kernel_floor Y hent
  have hrad : ∀ j, ENNReal.ofReal r ≤ curvatureRadius (X (φ (κ j))).data.S (p (φ (κ j)))
      (sr (φ (κ j)) + 1 / 2 + -1 / 2) := by
    intro j
    have e1 : sr (φ (κ j)) + 1 / 2 + -1 / 2 = sr (φ (κ j)) := by ring
    rw [e1]
    exact (ENNReal.ofReal_le_ofReal hr1).trans (h.centre_radius (φ (κ j)))
  obtain ⟨t, ht, zz, hzz, hlt⟩ := centredLimitForwardDeathDensityGen hdim hn r (-1 / 2) b hr htb
    hb A X y sr p B δ D h Y hent φ R C hlim κ hκ (fun j => p (φ (κ j))) hrad x hx hJ hcompat x'
    hx' s hs hsb hns c hc
  have hx'' : CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun j => p (φ (κ j)))
      (R.flow.restrictSpaceTimeEquiv hJ (x' : (R.flow.restrict hJ).SpaceTime)).val := by
    rw [hx']
    exact hx
  have hconv := limitRowSurvivorTransport (E := E) Y (h.pastLimitRow Y hent)
    (h.pastLimitRow_tolerance_tendsto Y hent) φ R C hlim κ hκ
    (fun j => p (φ (κ j))) (-1 / 2 - r ^ 2) b (-1 / 2) t (forwardWindow_lt hr htb) hJ hcompat
    x' zz (fun j => by
      rw [h.pastLimitRow_shiftStart Y hent]
      have := (h.tol_pos (φ (κ j)))
      have : 0 < (δ (φ (κ j)))⁻¹ := inv_pos.2 this
      linarith) ht.1 hx'' hzz
  have ht0 : t < 0 := by linarith [ht.2]
  have hfloor := limitRowRegularDensityLowerPass (h.pastLimitRow_tolerance_tendsto Y hent) hlim
    hκ (mem_regularPart_of_restrict_Ioo R.flow hJ zz) (centredLimitPointsConverge_time hconv)
    ht0 hconv c (Eventually.of_forall fun k => hfl (φ (κ k)) t ⟨ht.1, ht0⟩)
  exact absurd hfloor (not_le.2 hlt)

/-- **(U2), proved** (`r = 1`, `b = 0`; the lower end `-1/2 - 1²` is moved to `-3/2` by
substituting a variable). -/
theorem centredLimitCentreForwardSurvivalGen {n : ℕ} :
    CentredLimitCentreForwardSurvivalStatementGen.{u} E n := by
  intro _ hdim hn A X y sr p B δ D h Y hent φ R C hlim κ hκ x hx hJ hcompat x' hx' t ht htb
  have key : ∀ a : ℝ, ∀ ha : a = -1 / 2 - (1 : ℝ) ^ 2,
      ∀ (hJ : Ioo a 0 ⊆ R.times)
        (hcompat : ∀ c d : (R.flow.restrict hJ).RegularChart,
          c.toRegularPartChart.Compatible d.toRegularPartChart)
        (x' : (R.flow.restrict hJ).regularPart),
        (R.flow.restrictSpaceTimeEquiv hJ (x' : (R.flow.restrict hJ).SpaceTime)).val = x →
        ∀ s : ℝ, -1 / 2 ≤ s → s < 0 →
          s ∈ ((R.flow.restrict hJ).regularPartSpacetime ordConnected_Ioo
            (Ioo_nontrivial_of_lt (show a < 0 by rw [ha]; norm_num)) hcompat).survivalTimes
              x' := by
    intro a ha
    subst ha
    exact fun hJ hcompat x' hx' s hs hsb => centredLimitCentreForwardSurvivalGen' hdim hn 1 0
      (by norm_num) le_rfl (by norm_num) (by norm_num) h hent hlim hκ hx hJ hcompat x' hx' s
      hs hsb
  exact key (-3 / 2) (by norm_num) hJ hcompat x' hx' t ht htb

/-- **Decay child (2), the Claim of `Lem_improve_rrm_10`, proved for every `n`.** -/
theorem centredLimitCentreClaimGen {n : ℕ} : CentredLimitCentreClaimStatementGen.{u} E n :=
  centredLimitCentreClaimGen_of_forwardSurvival centredLimitCentreForwardSurvivalGen

/-- **Decay child (4), `Ric ≡ 0` on `ℛ_{(-∞,-1)}`, proved for every `n`.** -/
theorem centredLimitPastRicciFlatGen {n : ℕ} : CentredLimitPastRicciFlatStatementGen.{u} E n :=
  centredLimitPastRicciFlatGen_of_forwardSurvival centredLimitCentreForwardSurvivalGen

end RicciFlow.Bamler.Structure
