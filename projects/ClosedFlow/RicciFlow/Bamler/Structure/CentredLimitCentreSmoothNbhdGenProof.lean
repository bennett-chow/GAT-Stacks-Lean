/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitCentreClaimGenProof
import RicciFlow.Bamler.Structure.CentredLimitSmoothNbhdProof

/-! # (U1) Theorem 9.58 at the centre in dimension `n`, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, line 7142; Bamler II `SYNConvParabNbhd`
(Theorem 9.58). Line-for-line port of `centredLimitSmoothNbhd`
(`CentredLimitSmoothNbhdProof.lean:186`) from `CentredPastRows` to
`CentredSplitRowsGen n Φ` (`(zᵢ).time ↦ sᵢ`, `limitRow ↦ pastLimitRow`, `slab ↦ pastSlab`).
The generic steps (`limitRowAlongWindowFamilyAt`, `isOpenUnscathed_of_forall_lt`,
`lem1516g_finite_regular`, the restriction transfers) are reused unchanged.

* `centredLimitSmoothNbhdGen`: the general statement (`r, t₀, b`) in dimension `n`;
* `centredLimitCentreSmoothNbhdGen`: child (U1) of `CentredLimitCentreClaimGenProof.lean`
  (`r = 1`, `t₀ = -1/2`, `b = 0`);
* `centredLimitCentreClaimGen_of_forwardSurvival`,
  `centredLimitPastRicciFlatGen_of_forwardSurvival`: the Claim and decay child (4) over (U2)
  alone.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Manifold.Coarea
open RicciFlow.Geometry RicciFlow.Geometry.RicciFlowSpacetime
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

/-- **The row radius dominates the source radius at row time `sᵢ + 1/2 + t₀`** (port of
`CentredPastRows.curvatureRadius_le_limitRow_shift`). -/
theorem pastCurvatureRadius_le_limitRow_shift (h : CentredSplitRowsGen n Φ A X y s p B δ D)
    (Y : ℝ) (hent : h.PastPoleEntropy Y) (i : ℕ) (q : (X i).data.M) (t₀ : ℝ) :
    curvatureRadius (X i).data.S q (s i + 1 / 2 + t₀) ≤
      curvatureRadius (h.pastLimitRow Y hent i).S q ((h.pastLimitRow Y hent i).T + t₀) := by
  have hT : (h.pastLimitRow Y hent i).T + t₀ = s i + 1 / 2 + t₀ := rfl
  rw [hT]
  unfold curvatureRadius
  refine parabolicBoundRadius_anti_domain_hr ?_ _ _
  intro t ht
  exact (X i).domain.regular_subset (h.pastSlab i ht)

end CentredSplitRowsGen

/-- **General 7a-5a in dimension `n`** (port of `CentredLimitSmoothNbhdStatement`): Theorem 9.58
at every radius `r' < r` in `R|J`, `J = (t₀ - r², b)`, for row points with
`r_Rm(xⱼ, s_{φσj} + 1/2 + t₀) ≥ r`. -/
def CentredLimitSmoothNbhdStatementGen (E : Type uE) [NormedAddCommGroup E]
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
    IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C →
    ∀ σ : ℕ → ℕ, StrictMono σ → ∀ xs : ∀ j, (X (φ (σ j))).data.M,
    (∀ j, ENNReal.ofReal r ≤
      curvatureRadius (X (φ (σ j))).data.S (xs j) (s (φ (σ j)) + 1 / 2 + t₀)) →
    ∀ x : R.flow.SpaceTime, CentredLimitPointsConverge C σ (fun _ => t₀) xs x →
    ∀ (hJ : Ioo (t₀ - r ^ 2) b ⊆ R.times)
      (hcompat : ∀ c d : (R.flow.restrict hJ).RegularChart,
        c.toRegularPartChart.Compatible d.toRegularPartChart),
    ∃ x' : (R.flow.restrict hJ).regularPart,
      (R.flow.restrictSpaceTimeEquiv hJ (x' : (R.flow.restrict hJ).SpaceTime)).val = x ∧
      ∀ r' : ℝ, 0 < r' → r' < r → ∃ T' : ℝ, 0 < T' ∧ T' ≤ r' ^ 2 ∧ t₀ + T' ≤ b ∧
        ((R.flow.restrict hJ).regularPartSpacetime ordConnected_Ioo
          (Ioo_nontrivial_of_lt (forwardWindow_lt hr htb)) hcompat).IsOpenUnscathed
            x' r' (r' ^ 2) T' ∧
        (T' < r' ^ 2 → t₀ + T' < b →
          ((((x' : (R.flow.restrict hJ).SpaceTime).time : ℝ)) + T') ∉
            ((R.flow.restrict hJ).regularPartSpacetime ordConnected_Ioo
              (Ioo_nontrivial_of_lt (forwardWindow_lt hr htb)) hcompat).survivalTimes x')

/-- **General 7a-5a in dimension `n`, proved** (port of `centredLimitSmoothNbhd`). -/
theorem centredLimitSmoothNbhdGen {n : ℕ} : CentredLimitSmoothNbhdStatementGen.{u} E n := by
  intro _ _ _ r t₀ b hr htb hbr A X y s p B δ D h Y hent φ R C hlim σ hσ xs hrad x hx hJ
    hcompat
  have htol := h.pastLimitRow_tolerance_tendsto Y hent
  have hxt : (x.time : ℝ) = t₀ := centredLimitPointsConverge_time hx
  have hR : R.times = Iic 0 := hlim.2.1
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  -- `R.times = Iic 0` forces `b ≤ 0`
  have hb0 : b ≤ 0 := by
    refine not_lt.mp fun hb => ?_
    have h1 : t₀ - r ^ 2 < max (b / 2) ((t₀ + b) / 2) :=
      lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have h2 : max (b / 2) ((t₀ + b) / 2) < b := max_lt (by linarith) (by linarith)
    have h3 := hJ ⟨h1, h2⟩
    rw [hR] at h3
    have h4 : 0 < max (b / 2) ((t₀ + b) / 2) := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    exact absurd (show max (b / 2) ((t₀ + b) / 2) ≤ 0 from h3) (not_le.mpr h4)
  have ht0 : t₀ < 0 := lt_of_lt_of_le htb hb0
  have hp0 : (x.time : ℝ) < 0 := by rw [hxt]; exact ht0
  have ha : t₀ - r ^ 2 - 1 < (x.time : ℝ) := by rw [hxt]; linarith
  have hp : LimitRowAlongPointsConverge C σ (fun _ => t₀) xs x := hx
  obtain ⟨M, -, hSw, Xw, hX0, hXc, hXk⟩ := limitRowAlongWindowFamilyAt Y (h.pastLimitRow Y hent)
    htol φ R C hlim σ hσ (fun _ => t₀) xs x (t₀ - r ^ 2 - 1) ha hp0 hp
  have hXt : ((Xw none).time : ℝ) = t₀ :=
    (congrArg (fun v : R.flow.SpaceTime => (v.time : ℝ)) hX0).trans hxt
  have hInw : ∀ o,
      (limitRowWindow (h.pastLimitRow Y hent) (φ ∘ σ) R M (t₀ - r ^ 2 - 1) o).times.Nontrivial :=
    fun o => hSw.nontrivial_times o ⟨(Xw o).time, (Xw o).time.2⟩
  -- the row radius along the window family
  have hev : ∀ r' : ℝ, r' < r → ∀ᶠ k in atTop, ENNReal.ofReal r' <
      (limitRowWindowNashSupportRow' (h.pastLimitRow Y hent) (φ ∘ σ) R M (t₀ - r ^ 2 - 1) k).radius
        (Xw (some k)) := by
    intro r' hr'
    refine Eventually.of_forall fun k => ?_
    have h1 := (hrad (k + M)).trans
      (h.pastCurvatureRadius_le_limitRow_shift Y hent _ (xs (k + M)) t₀)
    have h2 := h1.trans ((h.pastLimitRow Y hent (φ (σ (k + M)))).curvatureRadius_le_pstarSolution
      (xs (k + M)) t₀)
    have e1 : ((Xw (some k)).time : ℝ) = t₀ := (hXk k).1
    have e2 : ((Xw (some k)).point.val : (h.pastLimitRow Y hent (φ (σ (k + M)))).M) = xs (k + M) :=
      (hXk k).2
    refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hr).2 hr') ?_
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
  have hmem : ∀ s : ℝ, s ≤ 0 → s ∈ R.times := fun s h => by rw [hR]; exact h
  have hJw : ((Iic (0 : ℝ) ∩ Ioo (t₀ - r ^ 2 - 1) 0) ∩ R.times).OrdConnected :=
    (ordConnected_Iic.inter ordConnected_Ioo).inter hI
  have hJmem : ∀ s : ℝ, t₀ - r ^ 2 - 1 < s → s < 0 →
      s ∈ (Iic (0 : ℝ) ∩ Ioo (t₀ - r ^ 2 - 1) 0) ∩ R.times :=
    fun s h1 h2 => ⟨⟨h2.le, h1, h2⟩, hmem s h2.le⟩
  have hopen : IsOpen (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo (t₀ - r ^ 2 - 1) 0) ∩ R.times) :
      Set R.times) := by
    have he : (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo (t₀ - r ^ 2 - 1) 0) ∩ R.times) :
        Set R.times) =
        {t : R.times | t₀ - r ^ 2 - 1 < (t : ℝ)} ∩ {t : R.times | (t : ℝ) < 0} := by
      ext t
      exact ⟨fun h => ⟨h.1.2.1, h.1.2.2⟩,
        fun h => ⟨⟨(show (t : ℝ) < 0 from h.2).le, h.1, h.2⟩, t.2⟩⟩
    rw [he]
    exact (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  have hleft : ∀ t : ((Iic (0 : ℝ) ∩ Ioo (t₀ - r ^ 2 - 1) 0) ∩ R.times : Set ℝ),
      IsLeftAccumulationTime ((Iic (0 : ℝ) ∩ Ioo (t₀ - r ^ 2 - 1) 0) ∩ R.times) t := by
    intro t
    have h1 : t₀ - r ^ 2 - 1 < (t : ℝ) := t.2.1.2.1
    have h2 : (t : ℝ) < 0 := t.2.1.2.2
    exact isLeftAccumulationTime_of_ordConnected hJw t
      ⟨⟨((t₀ - r ^ 2 - 1) + t) / 2, hJmem _ (by linarith) (by linarith)⟩,
        show ((t₀ - r ^ 2 - 1) + t) / 2 < (t : ℝ) by linarith⟩
  have hcJw := hSw.regularPartsCompatible' none
  -- the open window `J` as an open time restriction of `R`
  have hopenJ : IsOpen (Subtype.val ⁻¹' Ioo (t₀ - r ^ 2) b : Set R.times) :=
    isOpen_Ioo.preimage continuous_subtype_val
  have hleftJ : ∀ t : Ioo (t₀ - r ^ 2) b, IsLeftAccumulationTime (Ioo (t₀ - r ^ 2) b) t := by
    intro t
    have h1 : t₀ - r ^ 2 < t := t.2.1
    have h2 : (t : ℝ) < b := t.2.2
    refine isLeftAccumulationTime_of_ordConnected ordConnected_Ioo t
      ⟨⟨((t₀ - r ^ 2) + t) / 2, ⟨by linarith, by linarith⟩⟩, ?_⟩
    exact show ((t₀ - r ^ 2) + t) / 2 < (t : ℝ) by linarith
  -- a later window time
  have hsTop : ∀ T : ℝ, 0 < T → t₀ + T < 0 →
      ∃ s ∈ Iic (0 : ℝ) ∩ Ioo (t₀ - r ^ 2 - 1) 0, ((Xw none).time : ℝ) + T < s := by
    intro T hT0 hT
    refine ⟨(t₀ + T) / 2, (hJmem _ (by linarith) (by linarith)).1, ?_⟩
    rw [hXt]
    linarith
  -- regularity of `x`, from Theorem 9.24 at radius `r/2`
  obtain ⟨hreg0, -⟩ := lem1516g_finite_regular hSw hInw one_pos
    (limitRowWindowNashSupportRow' (h.pastLimitRow Y hent) (φ ∘ σ) R M (t₀ - r ^ 2 - 1))
    ⟨0, fun _ => le_rfl⟩ Xw hXc
    (r := r / 2) (Tp := min ((r / 2) ^ 2) (-t₀ / 2)) (by positivity)
    (lt_min (by positivity) (by linarith)) (min_le_left _ _)
    (hsTop _ (lt_min (by positivity) (by linarith))
      (by linarith [min_le_right ((r / 2) ^ 2) (-t₀ / 2)]))
    (hev _ (by linarith))
  have hxreg : x ∈ R.flow.regularPart := by
    have h := (isRegularPoint_restrict_iff (F := R.flow) inter_subset_right hJw hopen hleft
      (Xw none)).mp hreg0
    rw [← hX0]
    exact h
  have hxJ : (x.time : ℝ) ∈ Ioo (t₀ - r ^ 2) b := by rw [hxt]; exact ⟨by linarith, htb⟩
  let x₀ : (R.flow.restrict hJ).SpaceTime := (R.flow.restrictSpaceTimeEquiv hJ).symm ⟨x, hxJ⟩
  have hx₀ : (R.flow.restrictSpaceTimeEquiv hJ x₀).val = x := by
    simp only [x₀, Equiv.apply_symm_apply]
  have hx₀reg : x₀ ∈ (R.flow.restrict hJ).regularPart :=
    (isRegularPoint_restrict_iff (F := R.flow) hJ ordConnected_Ioo hopenJ hleftJ x₀).mpr
      (hx₀ ▸ hxreg)
  refine ⟨⟨x₀, hx₀reg⟩, hx₀, ?_⟩
  intro r' hr' hr'r
  set SJ := (R.flow.restrict hJ).regularPartSpacetime ordConnected_Ioo
    (Ioo_nontrivial_of_lt (forwardWindow_lt hr htb)) hcompat with hSJ
  set S := R.flow.regularPartSpacetime hI hIn hc with hS
  have hr'2 : r' ^ 2 < r ^ 2 := by nlinarith
  have hx'time : (((⟨x₀, hx₀reg⟩ : (R.flow.restrict hJ).regularPart).1.time : ℝ)) = t₀ := by
    change ((x₀.time : ℝ)) = t₀
    exact hxt
  -- Theorem 9.24 at radius `r'` and upper time `Tp`, transferred to `R|J`
  have core : ∀ Tp : ℝ, 0 < Tp → Tp ≤ r' ^ 2 → t₀ + Tp ≤ b → t₀ + Tp < 0 →
      ∃ T' ∈ Ioc (0 : ℝ) Tp, SJ.IsOpenUnscathed ⟨x₀, hx₀reg⟩ r' (r' ^ 2) T' ∧
        (T' < Tp → ((((⟨x₀, hx₀reg⟩ : (R.flow.restrict hJ).regularPart) :
          (R.flow.restrict hJ).SpaceTime).time : ℝ)) + T' ∉
            SJ.survivalTimes ⟨x₀, hx₀reg⟩) := by
    intro Tp hTp hTpr hTpb hTp0
    obtain ⟨hreg, T', hT', hU, hdie⟩ := lem1516g_finite_regular hSw hInw one_pos
      (limitRowWindowNashSupportRow' (h.pastLimitRow Y hent) (φ ∘ σ) R M (t₀ - r ^ 2 - 1))
      ⟨0, fun _ => le_rfl⟩ Xw hXc
      hr' hTp hTpr (hsTop _ hTp hTp0) (hev _ hr'r)
    let xr : (R.flow.restrict (inter_subset_right :
      (Iic (0 : ℝ) ∩ Ioo (t₀ - r ^ 2 - 1) 0) ∩ R.times ⊆ R.times)).regularPart :=
      ⟨Xw none, hreg⟩
    have hxrt : ((xr.1.time : ℝ)) = t₀ := hXt
    have hx'eq : (restrictRegularPartHomeomorph (F := R.flow) hJ ordConnected_Ioo hopenJ hleftJ
        ⟨x₀, hx₀reg⟩).val = (restrictRegularPartHomeomorph (F := R.flow) inter_subset_right hJw
        hopen hleft xr).val := by
      apply Subtype.ext
      rw [restrictRegularPartHomeomorph_apply, restrictRegularPartHomeomorph_apply]
      exact hx₀.trans hX0.symm
    have hwinJ : ∀ t ∈ R.times, ENNReal.ofReal
        ((((⟨x₀, hx₀reg⟩ : (R.flow.restrict hJ).regularPart).1.time : ℝ)) - t) <
          ENNReal.ofReal r' ^ (2 : ℕ) →
        t < (((⟨x₀, hx₀reg⟩ : (R.flow.restrict hJ).regularPart).1.time : ℝ)) + T' →
        t ∈ Ioo (t₀ - r ^ 2) b := by
      intro t _ hm hp'
      rw [← ENNReal.ofReal_pow hr'.le] at hm
      have hm' := (ENNReal.ofReal_lt_ofReal_iff (pow_pos hr' 2)).mp hm
      rw [hx'time] at hm' hp'
      exact ⟨by linarith, by linarith [hT'.2]⟩
    refine ⟨T', hT', ?_, ?_⟩
    · -- unscathedness: window → `R` → `R|J`
      have hUR := sharp924_isOpenUnscathed_of_restrict inter_subset_right hJw hopen hleft hI hIn
        (hInw none) hc hcJw xr hr' (fun t _ h1 h2 => by
          rw [hxrt] at h1 h2
          exact hJmem t (by linarith) (by linarith [hT'.2])) hU
      rw [← hx'eq] at hUR
      have h1 := (S.isExtendedOpenUnscathed_ofReal_iff _ hr' T').mpr hUR
      have h2 := (isExtendedOpenUnscathed_restrictRegularPart_iff hJ ordConnected_Ioo hopenJ
        hleftJ hI hIn (Ioo_nontrivial_of_lt (forwardWindow_lt hr htb)) hc hcompat ⟨x₀, hx₀reg⟩
        (ENNReal.ofReal r') T' hwinJ).mpr h1
      exact (SJ.isExtendedOpenUnscathed_ofReal_iff _ hr' T').mp h2
    · -- death: `R|J` → `R` → window
      intro hlt hsurv
      have hts : (((⟨x₀, hx₀reg⟩ : (R.flow.restrict hJ).regularPart).1.time : ℝ)) + T' =
          ((Xw none).time : ℝ) + T' := by
        rw [hx'time]
        change t₀ + T' = ((xr.1.time : ℝ)) + T'
        rw [hxrt]
      rw [survivalTimes_restrictRegularPart hJ ordConnected_Ioo hopenJ hleftJ hI hIn
        (Ioo_nontrivial_of_lt (forwardWindow_lt hr htb)) hc hcompat, hx'eq, hts] at hsurv
      have hmemW : xr ∈ ((R.flow.restrict (inter_subset_right :
          (Iic (0 : ℝ) ∩ Ioo (t₀ - r ^ 2 - 1) 0) ∩ R.times ⊆ R.times)).regularPartSpacetime hJw
            (hInw none) hcJw).openParabolicNbhd xr r' (r' ^ 2) T' :=
        ⟨sliceBall_subset_parabolicNbhd _ (pow_pos hr' 2).le hT'.1.le
          (mem_sliceBall_self _ hr'), ⟨by linarith [pow_pos hr' 2], by linarith [hT'.1]⟩⟩
      refine hdie hlt ⟨t₀ + Tp, ?_, ?_⟩ xr hmemW ?_
      · exact (hJmem _ (by linarith) hTp0).1
      · change ((xr.1.time : ℝ)) + T' < t₀ + Tp
        rw [hxrt]
        linarith
      · have hst := survivalTimes_restrictRegularPart inter_subset_right hJw hopen hleft hI hIn
          (hInw none) hc hcJw xr
        refine (Set.ext_iff.mp hst _).mpr ⟨hsurv.1, ?_⟩
        change ((xr.1.time : ℝ)) + T' ∈ (Iic (0 : ℝ) ∩ Ioo (t₀ - r ^ 2 - 1) 0) ∩ R.times
        rw [hxrt]
        exact hJmem _ (by linarith [hT'.1]) (by linarith)
  -- the choice of `T'`
  by_cases hq : t₀ + min (r' ^ 2) (b - t₀) < 0
  · obtain ⟨T', hT', hU, hdie⟩ := core (min (r' ^ 2) (b - t₀))
      (lt_min (pow_pos hr' 2) (by linarith)) (min_le_left _ _)
      (by linarith [min_le_right (r' ^ 2) (b - t₀)]) hq
    refine ⟨T', hT'.1, hT'.2.trans (min_le_left _ _),
      by linarith [hT'.2, min_le_right (r' ^ 2) (b - t₀)], hU, fun h1 h2 => hdie ?_⟩
    exact lt_min h1 (by linarith)
  · replace hq := not_lt.mp hq
    have hq1 : -t₀ ≤ r' ^ 2 := by linarith [min_le_left (r' ^ 2) (b - t₀)]
    have hq2 : 0 ≤ b := by linarith [min_le_right (r' ^ 2) (b - t₀)]
    by_cases hd : ∃ T' : ℝ, 0 < T' ∧ T' < -t₀ ∧
        SJ.IsOpenUnscathed ⟨x₀, hx₀reg⟩ r' (r' ^ 2) T' ∧
        ((((⟨x₀, hx₀reg⟩ : (R.flow.restrict hJ).regularPart) :
          (R.flow.restrict hJ).SpaceTime).time : ℝ)) + T' ∉ SJ.survivalTimes ⟨x₀, hx₀reg⟩
    · obtain ⟨T', h0, h1, hU, hdie⟩ := hd
      exact ⟨T', h0, by linarith, by linarith, hU, fun _ _ => hdie⟩
    · have hall : ∀ T ∈ Ioo (0 : ℝ) (-t₀), SJ.IsOpenUnscathed ⟨x₀, hx₀reg⟩ r' (r' ^ 2) T := by
        intro T hT
        obtain ⟨T', hT', hU, hdie⟩ := core T hT.1 (by linarith [hT.2]) (by linarith [hT.2])
          (by linarith [hT.2])
        rcases lt_or_eq_of_le hT'.2 with hlt | heq
        · exact (hd ⟨T', hT'.1, by linarith [hT.2], hU, hdie hlt⟩).elim
        · rw [heq] at hU
          exact hU
      refine ⟨-t₀, by linarith, hq1, by linarith,
        isOpenUnscathed_of_forall_lt _ _ (by linarith) hall, fun _ h2 => ?_⟩
      exact absurd h2 (not_lt.mpr (by linarith))

/-- **(U1), proved** (`r = 1`, `t₀ = -1/2`, `b = 0`, `xⱼ = pⱼ`; the radius is the row field
`centre_radius`; the lower end `-1/2 - 1²` is moved to `-3/2` by substituting a variable). -/
theorem centredLimitCentreSmoothNbhdGen {n : ℕ} :
    CentredLimitCentreSmoothNbhdStatementGen.{u} E n := by
  intro _ hdim hn A X y s p B δ D h Y hent φ R C hlim κ hκ xinf hx hJ hcompat
  have hrad : ∀ j, ENNReal.ofReal 1 ≤ curvatureRadius (X (φ (κ j))).data.S (p (φ (κ j)))
      (s (φ (κ j)) + 1 / 2 + -1 / 2) := by
    intro j
    have e1 : s (φ (κ j)) + 1 / 2 + -1 / 2 = s (φ (κ j)) := by ring
    rw [e1]
    exact h.centre_radius (φ (κ j))
  have key : ∀ a : ℝ, ∀ ha : a = -1 / 2 - 1 ^ 2,
      ∀ (hJa : Ioo a 0 ⊆ R.times)
        (hca : ∀ c d : (R.flow.restrict hJa).RegularChart,
          c.toRegularPartChart.Compatible d.toRegularPartChart),
      ∃ x' : (R.flow.restrict hJa).regularPart,
        (R.flow.restrictSpaceTimeEquiv hJa (x' : (R.flow.restrict hJa).SpaceTime)).val = xinf ∧
        ∀ r' : ℝ, 0 < r' → r' < 1 → ∃ T' : ℝ, 0 < T' ∧ T' ≤ r' ^ 2 ∧ -1 / 2 + T' ≤ 0 ∧
          ((R.flow.restrict hJa).regularPartSpacetime ordConnected_Ioo
            (Ioo_nontrivial_of_lt (show a < 0 by rw [ha]; norm_num)) hca).IsOpenUnscathed
              x' r' (r' ^ 2) T' ∧
          (T' < r' ^ 2 → -1 / 2 + T' < 0 →
            ((((x' : (R.flow.restrict hJa).SpaceTime).time : ℝ)) + T') ∉
              ((R.flow.restrict hJa).regularPartSpacetime ordConnected_Ioo
                (Ioo_nontrivial_of_lt (show a < 0 by rw [ha]; norm_num)) hca).survivalTimes
                  x') := by
    intro a ha hJa hca
    subst ha
    exact centredLimitSmoothNbhdGen hdim hn 1 (-1 / 2) 0 one_pos (by norm_num) (by norm_num)
      A X y s p B δ D h Y hent φ R C hlim κ hκ (fun j => p (φ (κ j))) hrad xinf hx hJa hca
  exact key (-3 / 2) (by norm_num) hJ hcompat

/-- **The Claim in dimension `n` over (U2) alone.** -/
theorem centredLimitCentreClaimGen_of_forwardSurvival {n : ℕ}
    (hU2 : CentredLimitCentreForwardSurvivalStatementGen.{u} E n) :
    CentredLimitCentreClaimStatementGen.{u} E n :=
  centredLimitCentreClaimGen_of_children centredLimitCentreSmoothNbhdGen hU2

/-- **Decay child (4) in dimension `n` over (U2) alone.** -/
theorem centredLimitPastRicciFlatGen_of_forwardSurvival {n : ℕ}
    (hU2 : CentredLimitCentreForwardSurvivalStatementGen.{u} E n) :
    CentredLimitPastRicciFlatStatementGen.{u} E n :=
  centredLimitPastRicciFlatGen_of_centreChildren centredLimitCentreSmoothNbhdGen hU2

end RicciFlow.Bamler.Structure
