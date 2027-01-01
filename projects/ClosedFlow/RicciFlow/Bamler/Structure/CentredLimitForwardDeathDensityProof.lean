/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitForwardSurvivalDistChildren
import RicciFlow.Bamler.Structure.CentredLimitHalfRadiusSmoothNbhdProof
import RicciFlow.Bamler.Structure.LimitRowWindowLimitDensity
import RicciFlow.Bamler.MetricFlow.RegularSpacetimeTimeRestriction

/-! # Child (ii) of P1, Theorem 9.58 (b) at a death before `b`, proved

Bamler II (`synthflow31-arxiv-2.tex`) `Thm_conv_parab_nbhd` = Theorem 9.58 (l.6202–6215, clause
(b)); Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 7139–7142.

`centredLimitForwardDeathDensity` proves `CentredLimitForwardDeathDensityStatement`
(`CentredLimitForwardSurvivalDistChildren.lean`):

1. `lem1516g_finite_density`: Theorem 9.24 (`thm924`) at one finite radius over the proved row
   geometry `lem1516gRowGeometry`, keeping the regularity, the unscathed `P°`, and clause (b) for
   every chart density `v^∞` of the limit conjugate flow;
2. the window family of the `xᵢ` (`limitRowAlongWindowFamily'`) on the window `(t₀ - 1, 0)`, at
   radius `r'` with `s - t₀ < r'² < r²` and height `Tp = min(r'², s/2 - t₀) > s - t₀`;
3. if `t₀ + T' > s`, the limit point survives to `s` in the window, hence in `R` and in `R|J`
   (`survivesTo_restrictRegularPart_iff`), contradicting the death; so `T' < Tp`, and clause (b)
   for `v^∞ = limitRowStarDensity` (`limitRowWindowLimitDensity`) gives `v^∞(x'(t)) < ε` for `t`
   just below `t₀ + T' ≤ s`, the survivor `x'(t)` passing from the window to `R|J`.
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

/-! ## Theorem 9.24 at one radius, with clause (b) for chart densities -/

/-- **Theorem 9.24 at one finite radius with clause (b)** (the proof of
`lem1516g_finite_regular`, keeping the density clause of `thm924` at `D' = r/2`). -/
theorem lem1516g_finite_density [NeZero (Module.finrank ℝ E)]
    {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A} {W : Set ℝ}
    (hS : Setting P C W (bamlerHn (Module.finrank ℝ E))) (hIn : ∀ o, (P o).times.Nontrivial)
    {τ₀ Y₀ : ℝ} (hτ₀ : 0 < τ₀) (ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k)))
    (hTop : ∃ T : ℝ, ∀ k, (ρ k).top ≤ T) (X : ∀ o, (P o).flow.SpaceTime)
    (hXc : C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) W)
    {r Tp : ℝ} (hr : 0 < r) (hTp : 0 < Tp) (hTpr : Tp ≤ r ^ 2)
    (hs : ∃ s ∈ I none, ((X none).time : ℝ) + Tp < s)
    (hrad : ∀ᶠ k in atTop, ENNReal.ofReal r < (ρ k).radius (X (some k))) :
    ∃ h : X none ∈ (P none).flow.regularPart, ∃ T' ∈ Ioc (0 : ℝ) Tp,
      (regularSpacetime hS.ordConnected_times hIn hS.regularPartsCompatible'
        none).IsOpenUnscathed ⟨X none, h⟩ r (r ^ 2) T' ∧
      (T' < Tp → (∃ s ∈ I none, ((X none).time : ℝ) + T' < s) →
        ∀ vInf : (P none).flow.SpaceTime → ℝ,
          IsChartDensityBefore (P none).flow (((X none).time : ℝ) + T')
            ((P none).conjugate.restrict (P none).flow inter_subset_left) vInf →
          (regularSpacetime hS.ordConnected_times hIn hS.regularPartsCompatible'
            none).SupTendstoZero
            ((regularSpacetime hS.ordConnected_times hIn hS.regularPartsCompatible'
              none).sliceBall ⟨X none, h⟩ (r / 2))
            (((X none).time : ℝ) + T') (fun z => vInf z.1)) := by
  obtain ⟨Cc, c, hc, hP⟩ :=
    lem1516gRowGeometry P C W hS hIn τ₀ Y₀ hτ₀ ρ hTop X hXc r Tp hr hTp hTpr hs hrad
  have hext : extend (P := P) (X none) (fun n => X (some n)) = X := by
    funext o
    cases o <;> rfl
  have hconv : C.PointConvergesWithin
      (fun o => (extend (P := P) (X none) (fun n => X (some n)) o).time)
      (fun o => (extend (P := P) (X none) (fun n => X (some n)) o).point) W := by
    rw [hext]
    exact hXc
  obtain ⟨s, hsI, hslt⟩ := hs
  have htop : ∃ s ∈ I none, ((X none).time : ℝ) < s := ⟨s, hsI, by linarith⟩
  obtain ⟨-, h', T', hT', -, hU, -, hab⟩ := thm924 hS hS.ordConnected_times hIn
    hS.regularPartsCompatible' (X none) (fun n => X (some n)) hconv htop r (r ^ 2) Tp Cc c hr
    (by positivity) hTp hc hP
  exact ⟨h', T', hT', hU, fun hlt hg vInf hv =>
    ((hab hlt hg).2 (r / 2) (by linarith)).2.1 vInf hv⟩

/-! ## The source radius along the rows at a general time -/

/-- **The row radius dominates the source radius** at every time (the argument of
`CentredPastRows.curvatureRadius_le_limitRow`). -/
theorem CentredPastRows.curvatureRadius_le_limitRow_at [NeZero (Module.finrank ℝ E)] {A : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4)}
    {y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ} {w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞}
    {T₀ : ℕ → ℝ} {L : ℕ → ℝ≥0∞}
    {z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i)}
    {p : ∀ i, (X i).data.M} {B : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {δ D : ℕ → ℝ}
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ)
    (hent : h.PoleEntropy Y) (i : ℕ) (q : (X i).data.M) (t : ℝ) :
    curvatureRadius (X i).data.S q t ≤ curvatureRadius (h.limitRow Y hent i).S q t := by
  unfold curvatureRadius
  refine parabolicBoundRadius_anti_domain_hr ?_ _ _
  intro s hs
  exact (X i).domain.regular_subset (h.slab i hs)

/-! ## The child -/

/-- **Child (ii) of P1, proved** (`CentredLimitForwardDeathDensityStatement`). -/
theorem centredLimitForwardDeathDensity : CentredLimitForwardDeathDensityStatement.{u} E := by
  intro _ _ r t₀ b hr htb hb A X e y w T₀ L z p B δ D h Y hent φ R C hlim σ hσ xs hrad x hx hJ
    hcompat x' hx' s hs hsb hns ε hε
  have htol := h.limitRow_tolerance_tendsto Y hent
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
  obtain ⟨M, -, hSw, Xw, hX0, hXc, hXk⟩ := limitRowAlongWindowFamily' Y (h.limitRow Y hent)
    htol φ R C hlim σ hσ (fun _ => t₀) xs x hp0 hp
  have hXt : ((Xw none).time : ℝ) = t₀ :=
    (congrArg (fun v : R.flow.SpaceTime => (v.time : ℝ)) hX0).trans hxt
  have hInw : ∀ o,
      (limitRowWindow (h.limitRow Y hent) (φ ∘ σ) R M ((x.time : ℝ) - 1) o).times.Nontrivial :=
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
      (limitRowWindowNashSupportRow' (h.limitRow Y hent) (φ ∘ σ) R M ((x.time : ℝ) - 1) k).radius
        (Xw (some k)) := by
    refine Eventually.of_forall fun k => ?_
    have h1 := (hrad (k + M)).trans
      (h.curvatureRadius_le_limitRow_at Y hent _ (xs (k + M)) _)
    have h2 := h1.trans ((h.limitRow Y hent (φ (σ (k + M)))).curvatureRadius_le_pstarSolution
      (xs (k + M)) t₀)
    have e1 : ((Xw (some k)).time : ℝ) = t₀ := (hXk k).1
    have e2 : ((Xw (some k)).point.val : (h.limitRow Y hent (φ (σ (k + M)))).M) = xs (k + M) :=
      (hXk k).2
    refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hr).2 hr'r) ?_
    change ENNReal.ofReal r ≤ curvatureRadius
      (h.limitRow Y hent (φ (σ (k + M)))).pstarSolution (Xw (some k)).point.val
      ((Xw (some k)).time : ℝ)
    exact le_of_le_of_eq h2 (congrArg₂ (fun (q : (h.limitRow Y hent (φ (σ (k + M)))).M)
      (t : ℝ) => curvatureRadius (h.limitRow Y hent (φ (σ (k + M)))).pstarSolution q t)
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
    (limitRowWindowNashSupportRow' (h.limitRow Y hent) (φ ∘ σ) R M ((x.time : ℝ) - 1))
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
    (limitRowWindowLimitDensity (E := E) Y (h.limitRow Y hent) (φ ∘ σ) R hR M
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

end RicciFlow.Bamler.Structure
