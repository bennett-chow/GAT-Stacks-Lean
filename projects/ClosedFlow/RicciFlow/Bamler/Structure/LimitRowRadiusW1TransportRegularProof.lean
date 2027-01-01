/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevWidePotentialRepair
import RicciFlow.Bamler.Structure.WeakBckwdsDevAnchorDensityFloor
import RicciFlow.Bamler.Structure.LimitRowRegularScaleTransportProof
import RicciFlow.Bamler.Structure.LimitRowRegularScaleSliceVarying
import RicciFlow.Bamler.Structure.LimitRowRadiusW1WindowSurvivalProof

/-! # (T) and (G′) of the point limit (LR-P′), and (LR-P′), (LR-PF′), (PW-P) over `L3-W-V`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`, Claim
`Cl_x_pp_no_expansion` (l.7240–7294); Bamler II, arXiv:2008.09298v2, the definition of `d_{W₁}`,
`Thm_smooth_convergence` (Theorem 9.31) and Definition 9.30.

* `limitRowRadiusW1Transport` proves (T) `LimitRowRadiusW1TransportStatement`: on the slab pair,
  `d_{W₁}(δ_w, ν_{p,T; T-s})` *equals* `∫ d_{T-s}(w, ·) dν_{p,T; T-s}`
  (`LimitRow.transportRegular_dirac_slabConjugate_eq_lintegral`, a port of
  `LimitRow.wassersteinOnePrimal_dirac_slabConjugate_eq_lintegral`).
* `limitRowRadiusW1LimitRegular` proves (G) `LimitRowRadiusW1LimitRegularStatement`, hence
  `limitRowRadiusW1LimitRegular'` proves (G′): the limit point has time `-a < 0`
  (`LimitRowAlongPointsConverge.time_eq`), and within-`C` limits at negative times of row points
  with a radius floor lie in `ℛ` (`limitRowTransportRegular_radiusFloorLimit_regular`, a port of
  `weakBckwdsDevAnchorPointLimit_regular`; Theorem 9.31(a); the `W₁` bound is not needed here).
* `limitRowRadiusW1PointLimit'_of_density`, `limitRowRadiusW1PotentialFloor'_of_density`:
  (LR-P′) and (LR-PF′) over `L3-W-V` alone (`K′` is `limitRowRadiusW1PointKernel'_of_density`).
* `weakBckwdsDevNoExpansionCurvPastWidePotential_of_density`: the frozen (PW-P) over (PW-R),
  (PW-W), the slab-row child and `L3-W-V`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] borelOf
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Two ported tools -/

/-- **The transport distance from `δ_w` to the pole kernel of the slab pair is the row
integral `∫ d_{T+t}(w, ·) dν_{p,T; T+t}`.** A copy of
`LimitRow.wassersteinOnePrimal_dirac_slabConjugate_eq_lintegral`
(`WeakBckwdsDevAnchorPointLimit.lean`, not importable here). -/
theorem LimitRow.transportRegular_dirac_slabConjugate_eq_lintegral
    [NeZero (Module.finrank ℝ E)] {Y : ℝ} (X : LimitRow.{u} E Y) (t : X.slabPair.times)
    (w : X.slabPair.flow.Slice t) :
    wassersteinOnePrimal (Measure.dirac w).toProbabilityMeasure
        (X.slabPair.conjugate.probability t) =
      ∫⁻ z, riemannianEDistOf (X.S.base.metric (X.T + t)) (show X.M from w.val) z
        ∂conjugateKernelMeasure X.S.base.metric X.K X.T X.p (X.T + t) := by
  let t' : Icc X.shiftStart 0 := t
  have hmetric : X.shiftMetric t' = X.S.base.metric (X.T + t') := X.shiftMetric_apply t'
  rw [wassersteinOnePrimal_dirac]
  have hiso := X.slabConjugate.restrictSupport_isometry t'
  have hme := X.slabConjugate.restrictSupport_measurableEmbedding t'
  have hfm : Measurable fun v : X.slabFlow.Slice t' =>
      edist (α := X.slabFlow.Slice t') w.val v :=
    (continuous_const.edist continuous_id).measurable
  calc ∫⁻ y, edist w y ∂(X.slabPair.conjugate.probability t :
        Measure (X.slabPair.flow.Slice t))
      = ∫⁻ y, edist (α := X.slabFlow.Slice t') w.val y.val
          ∂(X.slabPair.conjugate.probability t : Measure (X.slabPair.flow.Slice t)) := by
        refine lintegral_congr fun y => ?_
        exact (hiso.edist_eq w y).symm
    _ = ∫⁻ v, edist (α := X.slabFlow.Slice t') w.val v
          ∂(Measure.map (α := X.slabPair.flow.Slice t) (β := X.slabFlow.Slice t')
            (fun y => y.val)
            (X.slabPair.conjugate.probability t : Measure (X.slabPair.flow.Slice t))) :=
        (lintegral_map hfm hme.measurable).symm
    _ = ∫⁻ v : X.M, edist (α := X.slabFlow.Slice t') w.val v
          ∂(conjugateKernelMeasure X.S.base.metric X.K X.T X.p (X.T + t')) := by
        rw [← X.slabConjugate_probability t',
          ← ofConjugateHeatFlowSupport_map_probability X.slabConjugate t']
        rfl
    _ = _ := by
        refine lintegral_congr fun v => ?_
        change riemannianEDistOf (X.shiftMetric t') w.val v = _
        rw [hmetric]

/-- **Within-`C` limits at negative times of row points with a radius floor lie in `ℛ`**
(Definition 9.30, Theorem 9.31(a)). The first half of the proof of
`limitRowRegularScaleLimitSlice'`, which reads only the radius floor. A copy of
`weakBckwdsDevAnchorPointLimit_regular` (`WeakBckwdsDevAnchorPointLimit.lean`), whose module
cannot be imported beside `LimitRowRadiusW1PointLimitSplit.lean` (both declare
`weakBckwdsDevAnchorPointLimit_of_children`). -/
theorem limitRowTransportRegular_radiusFloorLimit_regular [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{u} E Y) (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))}
    (hZ : IsLimitRowSlabLimit Z φ R C) {r : ℝ} (hr : 0 < r) {κ : ℕ → ℕ} (hκ : StrictMono κ)
    {τ : ℕ → ℝ} {x : ∀ k, (Z (φ (κ k))).M}
    (hx : ∀ k, ENNReal.ofReal r ≤
      curvatureRadius (Z (φ (κ k))).S (x k) ((Z (φ (κ k))).T + τ k))
    {p : R.flow.SpaceTime} (hp0 : (p.time : ℝ) < 0)
    (hp : LimitRowAlongPointsConverge C κ τ x p) : p ∈ R.flow.regularPart := by
  have hR : R.times = Iic 0 := hZ.2.1
  obtain ⟨M', -, hS', X, hX0, hXc, hXk⟩ :=
    limitRowAlongWindowFamily' Y Z hlim φ R C hZ κ hκ τ x p hp0 hp
  have hZ' := isLimitRowSlabLimit_subseq hZ hκ
  have hfloor : ∀ k, ENNReal.ofReal r ≤ curvatureRadius (Z ((φ ∘ κ) (k + M'))).S
      (limitRowWindowRowPoint Z (φ ∘ κ) R M' ((p.time : ℝ) - 1) k (X (some k)))
      ((Z ((φ ∘ κ) (k + M'))).T + (X (some k)).time) := fun k => by
    have h := hx (k + M')
    rw [← (hXk k).1, ← (hXk k).2] at h
    exact h
  have hpos : 0 < liminf (fun k => curvatureRadius (Z ((φ ∘ κ) (k + M'))).S
      (limitRowWindowRowPoint Z (φ ∘ κ) R M' ((p.time : ℝ) - 1) k (X (some k)))
      ((Z ((φ ∘ κ) (k + M'))).T + (X (some k)).time)) atTop :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.2 hr)
      (le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall hfloor))
  obtain ⟨r', α, hr', hα, hc⟩ := (limitRowWindowChartRealization_of_children
    limitRowWindowRowChart limitRowWindowParabolicNeighborhood) Y Z hlim (φ ∘ κ) R
    (thm1528SubseqCorrespondence Z φ R C κ) hZ' ((p.time : ℝ) - 1) M' hS' X hXc hpos
  have hIn : ∀ o, (limitRowWindow Z (φ ∘ κ) R M' ((p.time : ℝ) - 1) o).times.Nontrivial :=
    fun o => hS'.nontrivial_times o ⟨(X o).time, (X o).time.2⟩
  have hsm : X none ∈ smoothSet (limitRowWindowCorrespondence Z (φ ∘ κ) R
      (thm1528SubseqCorrespondence Z φ R C κ) M' ((p.time : ℝ) - 1))
      (∅ ∩ Ioo ((p.time : ℝ) - 1) 0) hS'.ordConnected_times hIn
      hS'.regularPartsCompatible' :=
    isSmoothAt_of_eventually_chart_bounds X hXc (limitRowWindow_htop (X none)) hr' hα hc
  have hregW :
      X none ∈ (limitRowWindow Z (φ ∘ κ) R M' ((p.time : ℝ) - 1) none).flow.regularPart :=
    (lemma923_chart_uniform_bounded hS' _ _ _ (X none) hsm (limitRowWindow_htop (X none))).1
  have hmem : ∀ r : ℝ, r ≤ 0 → r ∈ R.times := fun r h => by rw [hR]; exact h
  have hJ : ((Iic (0 : ℝ) ∩ Ioo ((p.time : ℝ) - 1) 0) ∩ R.times).OrdConnected :=
    (ordConnected_Iic.inter ordConnected_Ioo).inter (by rw [hR]; exact ordConnected_Iic)
  have hopen : IsOpen (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo ((p.time : ℝ) - 1) 0) ∩ R.times) :
      Set R.times) := by
    have he : (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo ((p.time : ℝ) - 1) 0) ∩ R.times) :
        Set R.times) =
        {t : R.times | ((p.time : ℝ) - 1) < (t : ℝ)} ∩ {t : R.times | (t : ℝ) < 0} := by
      ext t
      exact ⟨fun h => ⟨h.1.2.1, h.1.2.2⟩,
        fun h => ⟨⟨(show (t : ℝ) < 0 from h.2).le, h.1, h.2⟩, t.2⟩⟩
    rw [he]
    exact (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  have hleft : ∀ t : ((Iic (0 : ℝ) ∩ Ioo ((p.time : ℝ) - 1) 0) ∩ R.times : Set ℝ),
      IsLeftAccumulationTime ((Iic (0 : ℝ) ∩ Ioo ((p.time : ℝ) - 1) 0) ∩ R.times) t := by
    intro t
    have h1 : ((p.time : ℝ) - 1) < (t : ℝ) := t.2.1.2.1
    have h2 : (t : ℝ) < 0 := t.2.1.2.2
    refine isLeftAccumulationTime_of_ordConnected hJ t
      ⟨⟨(((p.time : ℝ) - 1) + t) / 2, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩, ?_⟩
    · exact show (((p.time : ℝ) - 1) + t) / 2 ≤ 0 by linarith
    · linarith
    · linarith
    · exact hmem _ (by linarith)
    · exact show (((p.time : ℝ) - 1) + t) / 2 < (t : ℝ) by linarith
  have h := (isRegularPoint_restrict_iff (F := R.flow) inter_subset_right hJ hopen hleft
    (X none)).mp hregW
  rw [← hX0]
  exact h

/-! ## (T), (G), (G′) -/

/-- **(T): the row `W₁` integral bounds the slab transport distance to the pole kernel.** On
the slab pair the transport distance from `δ_w` to `ν_{p,T; T-s}` is the row integral
`∫ d_{T-s}(w, ·) dν_{p,T; T-s}` (`T + (-s) = T - s`). -/
theorem limitRowRadiusW1Transport : LimitRowRadiusW1TransportStatement.{u} E := by
  intro _ _ Z s _ _ h w hw
  rw [sub_eq_add_neg] at hw
  exact (Z.transportRegular_dirac_slabConjugate_eq_lintegral ⟨-s, h⟩ w).trans_le hw

/-- **(G): within-`C` limits of row points with a radius floor at ages `α k → a > 0` lie in
`ℛ`.** The limit point has time `-a < 0`; Theorem 9.31(a) through
`limitRowTransportRegular_radiusFloorLimit_regular` (the radius floor alone). -/
theorem limitRowRadiusW1LimitRegular : LimitRowRadiusW1LimitRegularStatement.{u} E := by
  intro _ _ Z hlim _ _ _ hZ a _ _ ha hr _ hκ α hα _ hxr _ p hp
  have hpt : (p.time : ℝ) = -a := hp.time_eq hα.neg
  exact limitRowTransportRegular_radiusFloorLimit_regular Z hlim hZ hr hκ (τ := fun k => -α k)
    (fun k => by simpa only [sub_eq_add_neg] using hxr k) (by rw [hpt]; linarith) hp

/-- **(G′)**, from (G) (the row hypothesis is not needed). -/
theorem limitRowRadiusW1LimitRegular' : LimitRowRadiusW1LimitRegularStatement'.{u} E :=
  limitRowRadiusW1LimitRegular'_of_unprimed limitRowRadiusW1LimitRegular

/-- **(LR-P′) over `L3-W-V`**: (T), (G′) proved, (K′) over `L3-W-V`. -/
theorem limitRowRadiusW1PointLimit'_of_density
    (hV : LimitRowsAlmostStaticSelfsimilarNoEarlyDeathDensityStatement.{u} E) :
    LimitRowRadiusW1PointLimitStatement'.{u} E :=
  limitRowRadiusW1PointLimit'_of_children limitRowRadiusW1Transport
    (limitRowRadiusW1PointKernel'_of_density hV) limitRowRadiusW1LimitRegular'

/-- **(LR-PF′) over `L3-W-V`** ((LR-U) is proved). -/
theorem limitRowRadiusW1PotentialFloor'_of_density
    (hV : LimitRowsAlmostStaticSelfsimilarNoEarlyDeathDensityStatement.{u} E) :
    LimitRowRadiusW1PotentialFloorStatement'.{u} E :=
  limitRowRadiusW1PotentialFloor'_of_pointLimit (limitRowRadiusW1PointLimit'_of_density hV)

section CallSite
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor0SBundle
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-- **The frozen (PW-P) over (PW-R), (PW-W), the slab-row child and `L3-W-V`.** -/
theorem weakBckwdsDevNoExpansionCurvPastWidePotential_of_density
    (hrad : WeakBckwdsDevNoExpansionCurvPastWideRadiusStatement.{u} E)
    (hW : WeakBckwdsDevNoExpansionCurvPastWideKernelW1Statement.{u} E)
    (hst : WeakBckwdsDevSlabRowsAlmostStaticStatement.{u} E)
    (hV : LimitRowsAlmostStaticSelfsimilarNoEarlyDeathDensityStatement.{u} E) :
    WeakBckwdsDevNoExpansionCurvPastWidePotentialStatement.{u} E :=
  weakBckwdsDevNoExpansionCurvPastWidePotential'_of_children hrad hW hst
    (limitRowRadiusW1PotentialFloor'_of_density hV)

end CallSite

end RicciFlow.Bamler.Structure
