/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitHalfRadiusChartChildren
import RicciFlow.Bamler.Structure.CentredLimitCentreSubconvergeProof
import RicciFlow.Bamler.Structure.LimitRowRegularScaleSliceVarying
import RicciFlow.Bamler.Structure.LimitRowWindowPStarDistance
import RicciFlow.Bamler.Structure.Lem1516gRowGeometryProof
import RicciFlow.Bamler.Structure.Thm1560SharpThm924Proof

/-! # Child 7a-5a, Theorem 9.58 at every radius `r' < 1/2`, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, line 7142; Bamler II `SYNConvParabNbhd`
(Theorem 9.58 = journal Theorem 9.24, `thm924`).

`centredLimitHalfRadiusSmoothNbhd` proves `CentredLimitHalfRadiusSmoothNbhdStatement`
(`CentredLimitHalfRadiusChartChildren.lean`):

1. the window family of the given row points (`limitRowAlongWindowFamily'`) on the window
   `(-3/2, 0)` of a tail of `φ ∘ σ`;
2. the radius of the window rows at the family is `≥ r_Rm(xᵢ, zᵢ) ≥ 1/2`
   (`CentredPastRows.curvatureRadius_le_limitRow`, `LimitRow.curvatureRadius_le_pstarSolution`);
3. `thm924` over the proved row geometry `lem1516gRowGeometry`
   (`lem1516g_finite_regular`, which also returns the regularity of the limit point);
4. transfer from the window to `R` (`sharp924_isOpenUnscathed_of_restrict`) and from `R` down to
   `R|J`, `J = (-3/4, -1/4)` (`isExtendedOpenUnscathed_restrictRegularPart_iff`,
   `survivalTimes_restrictRegularPart`).

No `hCharts`, Prop 17.3, Cor 17.2 frontier, `Unif`, Nash transfer, `ℛ = ℛ*`, `Box210NullEvery`,
`CentredPastRadiusFloor`, `WindowCurvatureBound`, `Enlarged*` or `CurvatureDecay` input is used.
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

/-! ## Theorem 9.24 at one radius, with the regularity of the limit point -/

/-- **Theorem 9.24 at one finite radius, returning the regularity** (the proof of
`lem1516g_finite`, keeping the first output of `thm924`). -/
theorem lem1516g_finite_regular [NeZero (Module.finrank ℝ E)]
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
        ∀ z ∈ (regularSpacetime hS.ordConnected_times hIn hS.regularPartsCompatible'
            none).openParabolicNbhd ⟨X none, h⟩ r (r ^ 2) T',
          ((X none).time : ℝ) + T' ∉ (regularSpacetime hS.ordConnected_times hIn
            hS.regularPartsCompatible' none).survivalTimes z) := by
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
  exact ⟨h', T', hT', hU, fun hlt hg => (hab hlt hg).1⟩

/-! ## The row radius -/

/-- The parabolic bound radius can only grow when the time domain shrinks (a copy of the private
`parabolicBoundRadius_anti_domain_csc`). -/
theorem parabolicBoundRadius_anti_domain_hr {Q : Type*} {d : ℝ → Q → Q → ℝ≥0∞}
    {F : ℝ → Q → ℝ} {I J : Set ℝ} (hJI : J ⊆ I) (x : Q) (t : ℝ) :
    parabolicBoundRadius d F I x t ≤ parabolicBoundRadius d F J x t :=
  iSup₂_le fun r hr => le_iSup₂_of_le
    (f := fun r (_ : IsParabolicBoundRadius d F J x t r) => ENNReal.ofReal r) r
    ⟨hr.1, fun s hs => hr.2 s (hJI hs)⟩ le_rfl

namespace CentredPastRows

variable {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4)}
  {y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ} {w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞}
  {T₀ : ℕ → ℝ} {L : ℕ → ℝ≥0∞}
  {z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
    (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
    (y i 0) (y i 1) (w i) (T₀ i) (L i)}
  {p : ∀ i, (X i).data.M} {B : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {δ D : ℕ → ℝ}
  [NeZero (Module.finrank ℝ E)]

/-- **The row radius dominates the source radius at row time `zᵢ`** (shifted age `1/2`): the row
is the source flow on a smaller time domain (the argument of `limitRow_centre_radius`). -/
theorem curvatureRadius_le_limitRow (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ)
    (hent : h.PoleEntropy Y) (i : ℕ) (q : (X i).data.M) :
    curvatureRadius (X i).data.S q (z i).time ≤
      curvatureRadius (h.limitRow Y hent i).S q ((h.limitRow Y hent i).T + -(1 / 2)) := by
  have hT : (h.limitRow Y hent i).T + -(1 / 2) = (z i).time := by
    rw [← sub_eq_add_neg]
    exact add_sub_cancel_right _ _
  rw [hT]
  unfold curvatureRadius
  refine parabolicBoundRadius_anti_domain_hr ?_ _ _
  intro s hs
  exact (X i).domain.regular_subset (h.slab i hs)

end CentredPastRows

/-! ## The child -/

/-- **Child 7a-5a, proved** (Bamler III line 7142; Bamler II Theorem 9.58). -/
theorem centredLimitHalfRadiusSmoothNbhd : CentredLimitHalfRadiusSmoothNbhdStatement.{u} E := by
  intro _ _ A X e y w T₀ L z p B δ D h Y hent φ R C hlim σ hσ xs hrad x hx hJ hcompat
  have htol := h.limitRow_tolerance_tendsto Y hent
  have hxt : (x.time : ℝ) = -1 / 2 := centredLimitPointsConverge_time hx
  have hp0 : (x.time : ℝ) < 0 := by rw [hxt]; norm_num
  have hp : LimitRowAlongPointsConverge C σ (fun _ => -1 / 2) xs x := hx
  obtain ⟨M, -, hSw, Xw, hX0, hXc, hXk⟩ := limitRowAlongWindowFamily' Y (h.limitRow Y hent)
    htol φ R C hlim σ hσ (fun _ => -1 / 2) xs x hp0 hp
  have hXt : ((Xw none).time : ℝ) = -1 / 2 :=
    (congrArg (fun v : R.flow.SpaceTime => (v.time : ℝ)) hX0).trans hxt
  have ha' : (x.time : ℝ) - 1 = -3 / 2 := by rw [hxt]; norm_num
  have hInw : ∀ o,
      (limitRowWindow (h.limitRow Y hent) (φ ∘ σ) R M ((x.time : ℝ) - 1) o).times.Nontrivial :=
    fun o => hSw.nontrivial_times o ⟨(Xw o).time, (Xw o).time.2⟩
  -- the row radius along the window family
  have hev : ∀ r' : ℝ, r' < 1 / 2 → ∀ᶠ k in atTop, ENNReal.ofReal r' <
      (limitRowWindowNashSupportRow' (h.limitRow Y hent) (φ ∘ σ) R M ((x.time : ℝ) - 1) k).radius
        (Xw (some k)) := by
    intro r' hr'
    refine Eventually.of_forall fun k => ?_
    have h1 := (hrad (k + M)).trans (h.curvatureRadius_le_limitRow Y hent _ (xs (k + M)))
    have h2 := h1.trans ((h.limitRow Y hent (φ (σ (k + M)))).curvatureRadius_le_pstarSolution
      (xs (k + M)) (-(1 / 2)))
    have e1 : ((Xw (some k)).time : ℝ) = -(1 / 2) := by rw [(hXk k).1]; norm_num
    have e2 : ((Xw (some k)).point.val : (h.limitRow Y hent (φ (σ (k + M)))).M) = xs (k + M) :=
      (hXk k).2
    refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hr') ?_
    change ENNReal.ofReal (1 / 2) ≤ curvatureRadius
      (h.limitRow Y hent (φ (σ (k + M)))).pstarSolution (Xw (some k)).point.val
      ((Xw (some k)).time : ℝ)
    exact le_of_le_of_eq h2 (congrArg₂ (fun (q : (h.limitRow Y hent (φ (σ (k + M)))).M)
      (t : ℝ) => curvatureRadius (h.limitRow Y hent (φ (σ (k + M)))).pstarSolution q t)
      e2 e1).symm
  -- the window as an open time restriction of `R`
  have hR : R.times = Iic 0 := hlim.2.1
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
  have hJw : ((Iic (0 : ℝ) ∩ Ioo ((x.time : ℝ) - 1) 0) ∩ R.times).OrdConnected :=
    (ordConnected_Iic.inter ordConnected_Ioo).inter hI
  have hJmem : ∀ s : ℝ, ((x.time : ℝ) - 1) < s → s < 0 →
      s ∈ (Iic (0 : ℝ) ∩ Ioo ((x.time : ℝ) - 1) 0) ∩ R.times :=
    fun s h1 h2 => ⟨⟨h2.le, h1, h2⟩, hmem s h2.le⟩
  have hopen : IsOpen (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo ((x.time : ℝ) - 1) 0) ∩ R.times) :
      Set R.times) := by
    have he : (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo ((x.time : ℝ) - 1) 0) ∩ R.times) : Set R.times) =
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
  -- the open window `J` as an open time restriction of `R`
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
  -- regularity of `x`, from Theorem 9.24 at radius `1/4`
  have hsTop : ∀ T : ℝ, T < 1 / 4 →
      ∃ s ∈ Iic (0 : ℝ) ∩ Ioo ((x.time : ℝ) - 1) 0, ((Xw none).time : ℝ) + T < s := by
    intro T hT
    refine ⟨-1 / 8, (hJmem _ (by rw [ha']; norm_num) (by norm_num)).1, ?_⟩
    rw [hXt]
    linarith
  obtain ⟨hreg0, -⟩ := lem1516g_finite_regular hSw hInw one_pos
    (limitRowWindowNashSupportRow' (h.limitRow Y hent) (φ ∘ σ) R M ((x.time : ℝ) - 1))
    ⟨0, fun _ => le_rfl⟩ Xw hXc
    (r := 1 / 4) (Tp := 1 / 16) (by norm_num) (by norm_num) (by norm_num)
    (hsTop _ (by norm_num)) (hev _ (by norm_num))
  have hxreg : x ∈ R.flow.regularPart := by
    have h := (isRegularPoint_restrict_iff (F := R.flow) inter_subset_right hJw hopen hleft
      (Xw none)).mp hreg0
    rw [← hX0]
    exact h
  have hxJ : (x.time : ℝ) ∈ Ioo (-3 / 4 : ℝ) (-1 / 4) := by rw [hxt]; norm_num
  let x₀ : (R.flow.restrict hJ).SpaceTime := (R.flow.restrictSpaceTimeEquiv hJ).symm ⟨x, hxJ⟩
  have hx₀ : (R.flow.restrictSpaceTimeEquiv hJ x₀).val = x := by
    simp only [x₀, Equiv.apply_symm_apply]
  have hx₀reg : x₀ ∈ (R.flow.restrict hJ).regularPart :=
    (isRegularPoint_restrict_iff (F := R.flow) hJ ordConnected_Ioo hopenJ hleftJ x₀).mpr
      (hx₀ ▸ hxreg)
  refine ⟨⟨x₀, hx₀reg⟩, hx₀, ?_⟩
  intro r' hr' hr'2
  set SJ := (R.flow.restrict hJ).regularPartSpacetime ordConnected_Ioo
    halfRadiusWindow_nontrivial hcompat with hSJ
  set S := R.flow.regularPartSpacetime hI hIn hc with hS
  have hr2 : r' ^ 2 < 1 / 4 := by nlinarith
  obtain ⟨hreg, T', hT', hU, hdie⟩ := lem1516g_finite_regular hSw hInw one_pos
    (limitRowWindowNashSupportRow' (h.limitRow Y hent) (φ ∘ σ) R M ((x.time : ℝ) - 1))
    ⟨0, fun _ => le_rfl⟩ Xw hXc
    hr' (pow_pos hr' 2) le_rfl (hsTop _ hr2) (hev _ hr'2)
  let xr : (R.flow.restrict (inter_subset_right :
    (Iic (0 : ℝ) ∩ Ioo ((x.time : ℝ) - 1) 0) ∩ R.times ⊆ R.times)).regularPart := ⟨Xw none, hreg⟩
  have hxrt : ((xr.1.time : ℝ)) = -1 / 2 := hXt
  have hx'eq : (restrictRegularPartHomeomorph (F := R.flow) hJ ordConnected_Ioo hopenJ hleftJ
      ⟨x₀, hx₀reg⟩).val = (restrictRegularPartHomeomorph (F := R.flow) inter_subset_right hJw
      hopen hleft xr).val := by
    apply Subtype.ext
    rw [restrictRegularPartHomeomorph_apply, restrictRegularPartHomeomorph_apply]
    exact hx₀.trans hX0.symm
  have hx'time : (((⟨x₀, hx₀reg⟩ : (R.flow.restrict hJ).regularPart).1.time : ℝ)) = -1 / 2 := by
    change ((x₀.time : ℝ)) = -1 / 2
    exact hxt
  have hT'14 : T' < 1 / 4 := lt_of_le_of_lt hT'.2 hr2
  have hwinJ : ∀ t ∈ R.times, ENNReal.ofReal
      ((((⟨x₀, hx₀reg⟩ : (R.flow.restrict hJ).regularPart).1.time : ℝ)) - t) <
        ENNReal.ofReal r' ^ (2 : ℕ) →
      t < (((⟨x₀, hx₀reg⟩ : (R.flow.restrict hJ).regularPart).1.time : ℝ)) + T' →
      t ∈ Ioo (-3 / 4 : ℝ) (-1 / 4) := by
    intro t _ hm hp'
    rw [← ENNReal.ofReal_pow hr'.le] at hm
    have hm' := (ENNReal.ofReal_lt_ofReal_iff (pow_pos hr' 2)).mp hm
    rw [hx'time] at hm' hp'
    exact ⟨by linarith, by linarith⟩
  refine ⟨T', hT'.1, hT'.2, ?_, ?_⟩
  · -- unscathedness: window → `R` → `R|J`
    have hUR := sharp924_isOpenUnscathed_of_restrict inter_subset_right hJw hopen hleft hI hIn
      (hInw none) hc hcJw xr hr' (fun t _ h1 h2 => by
        rw [hxrt] at h1 h2
        exact hJmem t (by rw [ha']; linarith) (by linarith)) hU
    rw [← hx'eq] at hUR
    have h1 := (S.isExtendedOpenUnscathed_ofReal_iff _ hr' T').mpr hUR
    have h2 := (isExtendedOpenUnscathed_restrictRegularPart_iff hJ ordConnected_Ioo hopenJ hleftJ
      hI hIn halfRadiusWindow_nontrivial hc hcompat ⟨x₀, hx₀reg⟩ (ENNReal.ofReal r') T'
      hwinJ).mpr h1
    exact (SJ.isExtendedOpenUnscathed_ofReal_iff _ hr' T').mp h2
  · -- death: `R|J` → `R` → window
    intro hlt hsurv
    have hts : (((⟨x₀, hx₀reg⟩ : (R.flow.restrict hJ).regularPart).1.time : ℝ)) + T' =
        ((Xw none).time : ℝ) + T' := by
      rw [hx'time]
      change -1 / 2 + T' = ((xr.1.time : ℝ)) + T'
      rw [hxrt]
    rw [survivalTimes_restrictRegularPart hJ ordConnected_Ioo hopenJ hleftJ hI hIn
      halfRadiusWindow_nontrivial hc hcompat, hx'eq, hts] at hsurv
    have hmemW : xr ∈ ((R.flow.restrict (inter_subset_right :
        (Iic (0 : ℝ) ∩ Ioo ((x.time : ℝ) - 1) 0) ∩ R.times ⊆ R.times)).regularPartSpacetime hJw
          (hInw none) hcJw).openParabolicNbhd xr r' (r' ^ 2) T' :=
      ⟨sliceBall_subset_parabolicNbhd _ (pow_pos hr' 2).le hT'.1.le
        (mem_sliceBall_self _ hr'), ⟨by linarith [pow_pos hr' 2], by linarith [hT'.1]⟩⟩
    refine hdie hlt ⟨-1 / 8, ?_, ?_⟩ xr hmemW ?_
    · exact (hJmem _ (by rw [ha']; norm_num) (by norm_num)).1
    · change ((xr.1.time : ℝ)) + T' < -1 / 8
      rw [hxrt]
      linarith
    · have hst := survivalTimes_restrictRegularPart inter_subset_right hJw hopen hleft hI hIn
        (hInw none) hc hcJw xr
      refine (Set.ext_iff.mp hst _).mpr ⟨hsurv.1, ?_⟩
      change ((xr.1.time : ℝ)) + T' ∈ (Iic (0 : ℝ) ∩ Ioo ((x.time : ℝ) - 1) 0) ∩ R.times
      rw [hxrt]
      exact hJmem _ (by rw [ha']; linarith [hT'.1]) (by linarith)

/-- **Child 7a-5 over its one open child**, the forward survival 7a-5b
(`CentredLimitHalfRadiusForwardSurvivalStatement`); child 7a-5a is proved above. -/
theorem centredLimitHalfRadiusChart_of_forwardSurvival
    (hF : CentredLimitHalfRadiusForwardSurvivalStatement.{u} E) :
    CentredLimitHalfRadiusChartStatement.{u} E :=
  centredLimitHalfRadiusChart_of_children centredLimitHalfRadiusSmoothNbhd hF

end RicciFlow.Bamler.Structure
