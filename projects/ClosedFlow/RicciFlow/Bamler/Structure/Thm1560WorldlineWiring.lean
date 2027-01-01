/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560WorldlineProof
import RicciFlow.Bamler.Structure.Thm1569CompletenessProof
import RicciFlow.Bamler.Structure.NashFloorRow
import RicciFlow.Bamler.Structure.NashSupportRowPrimeConsumers
import RicciFlow.Bamler.Structure.LimitRowRegularStar
import RicciFlow.Bamler.MetricFlow.ChartDensityTimeRestriction
import RicciFlow.Bamler.Structure.LimitNashSmallScale

/-! # Wiring Claim 15.65 and Theorem 15.69 to Theorem 15.45(a)', and 15.45(c) on the limit

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.45 (`Thm_NN_in_limit`,
l.5245), parts (a), (b) and (c) (l.5251–5257), Claim 15.65 (`Cl_traj_dt_exist_unti_t_star`,
l.5512) and Theorem 15.69 (`Thm_limit_from_selfsimilar`, l.5581).

## Job 1: rewiring 15.45(b)'

Lane B proved `thm1545b'_of_entropyConvergence : NashTransferEntropyConvergenceStatement' E →
Thm1545bStatement' E` (`NashFloorRow.lean`). The siblings `thm1560Worldline_of_children'` and
`thm1569Completeness_of_children'` take 15.45(a)' in place of 15.45(b)'.

## Job 2: Theorem 15.45(c) on the limit flow

`thm1560SmallScaleNash_of_children` proves `Thm1560SmallScaleNashStatement E n Δ` over
Lane B's window form `NashTransferSmallScaleStatement' E` and the restriction invariance of
`limitPointedNash` (`LimitPointedNashRestrictStatement`). The window is `(t(x) - 1, 0)`, so the
scale `r` produced on the window has `r² < 1`. The restriction child is proved here
(`limitPointedNashRestrict`, via `regularPartHeatKernel_restrict_eq`), so
`thm1560SmallScaleNash_of_windowSmallScale` rests on `NashTransferSmallScaleStatement' E` alone.

The hypotheses `CanonicalSplittingRegularity n Δ` and `3 ≤ Δ` of the frozen statement are not
used: Lane B's window statement already supplies a scale satisfying the null condition
`eq_dnu_SS_0_condition` (which holds for almost every `r`, Theorem 15.28(b)).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Job 1 -/

/-- **Claim 15.65 (`Thm1560WorldlineStatement`) over its children, with 15.45(a)'** in place of
15.45(b)' (`thm1545b'_of_entropyConvergence`). -/
theorem thm1560Worldline_of_children' {n Δ : ℕ}
    (hRic : Thm1560RicciFlatStatement.{u} E)
    (hK : Thm1560KernelIdentityStatement.{u} E)
    (ha : ∀ [NeZero (Module.finrank ℝ E)], NashTransferEntropyConvergenceStatement'.{u} E)
    (hg : ∀ [NeZero (Module.finrank ℝ E)], Lem1516gStatement.{u} E)
    (hN : Thm1560NashConstancyStatement.{u} E n Δ)
    (hLoc : Thm1560LocalSurvivalStatement.{u} E n Δ)
    (hSmall : Thm1560SmallScaleNashStatement.{u} E n Δ) :
    Thm1560WorldlineStatement.{u} E n Δ :=
  thm1560Worldline_of_children hRic hK (thm1545b'_of_entropyConvergence ha) hg hN hLoc hSmall

/-- **Theorem 15.69, completeness of `∂_𝔱 - ∇f` (`Δ ≥ 3`), over its children, with
15.45(a)'** in place of 15.45(b)' (`thm1545b'_of_entropyConvergence`). -/
theorem thm1569Completeness_of_children' {n Δ : ℕ}
    (hLoc : Thm1569LocalFlowLineStatement.{u} E n Δ)
    (hEnt : Thm1569EntropyConstancyStatement.{u} E n Δ)
    (hCont : Thm1569ContinuationStatement.{u} E n Δ)
    (ha : ∀ [NeZero (Module.finrank ℝ E)], NashTransferEntropyConvergenceStatement'.{u} E) :
    Thm1569CompletenessStatement.{u} E n Δ :=
  thm1569Completeness_of_children hLoc hEnt hCont (thm1545b'_of_entropyConvergence ha)

/-! ## Job 2 -/

/-- **Child (proved below, `limitPointedNashRestrict`): `limitPointedNash` is unchanged by an
open time restriction.** For a metric flow over an order-connected left-open `I` and
`J ⊆ I` order-connected, relatively open and left-accumulating, if `z` is a point of `F|_J`
and `t(z) - τ ∈ J`, then `𝒩_z(τ)` computed in `F|_J` equals `𝒩_z(τ)` computed in `F`.

*Why true.* The slices and transition kernels of `F|_J` are those of `F` (definitionally); a
point of `F|_J` is regular iff it is regular in `F` (`isRegularPoint_restrict_iff`); and at
regular points the heat kernels agree, both being continuous chart densities of the same
measure `ν_{z;s}` (`isChartDensityBefore_originalHeatKernel_restrictFlowTime`,
`isChartDensityBefore_regularPartHeatKernel`). -/
def LimitPointedNashRestrictStatement : Prop :=
  ∀ {I J : Set ℝ} (F : MetricFlow.{u} I) (hJI : J ⊆ I), I.OrdConnected →
    (∀ t ∈ I, ∃ s ∈ I, s < t) → J.OrdConnected → IsOpen (Subtype.val ⁻¹' J : Set I) →
    (∀ t : J, IsLeftAccumulationTime J t) →
    ∀ (n : ℕ) (z : (F.restrict hJI).SpaceTime) (τ : ℝ), (z.time : ℝ) - τ ∈ J →
      limitPointedNash (F.restrict hJI) n z τ =
        limitPointedNash F n (F.restrictSpaceTimeEquiv hJI z).val τ

/-- **The heat kernel on the regular part is unchanged by an open time restriction.** Both
`K_{F|_J}(z; ·)` and `K_F(z; ·)` are continuous chart densities of `ν_{z;s}` in every regular
chart of `F|_J` (`isChartDensityBefore_regularPartHeatKernel`,
`isChartDensityBefore_originalHeatKernel_restrictFlowTime`), hence agree
(`RegularChart.density_eq_of_slice_eq`); off `{y ∈ ℛ, t(y) < t(z)}` both vanish. -/
theorem regularPartHeatKernel_restrict_eq {I J : Set ℝ} {F : MetricFlow.{u} I} (hJI : J ⊆ I)
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (hJ : J.OrdConnected)
    (hopen : IsOpen (Subtype.val ⁻¹' J : Set I))
    (hleft : ∀ t : J, IsLeftAccumulationTime J t) (z y : (F.restrict hJI).SpaceTime) :
    (F.restrict hJI).regularPartHeatKernel z y =
      F.regularPartHeatKernel (F.restrictSpaceTimeEquiv hJI z).val
        (F.restrictSpaceTimeEquiv hJI y).val := by
  have hJl : ∀ t ∈ J, ∃ s ∈ J, s < t := fun t ht => by
    obtain ⟨s, hs, -, h2⟩ := hleft ⟨t, ht⟩ 1 one_pos
    exact ⟨s, hs, h2⟩
  by_cases h : y ∈ (F.restrict hJI).regularPart ∧ (y.time : ℝ) < z.time
  · obtain ⟨⟨c, hc, ⟨p, s⟩, rfl⟩, hlt⟩ := h
    have hs : (s : ℝ) ∈ c.openTimes := ⟨s.2, hc⟩
    obtain ⟨hcont₁, hd₁⟩ := isChartDensityBefore_regularPartHeatKernel hJ hJl z c s hs hlt
    obtain ⟨hcont₂, hd₂⟩ := isChartDensityBefore_originalHeatKernel_restrictFlowTime hI hIl hJI
      hopen hleft (F.restrictSpaceTimeEquiv hJI z).val c s hs hlt
    have hreg : ∀ q, (F.restrict hJI).IsRegularPoint (c.toSpaceTime (q, ⟨s, hs.1⟩)) :=
      fun q => c.isRegularPoint (q, ⟨s, hs.1⟩) hs.2
    exact RegularChart.density_eq_of_slice_eq c c hs.1 hs.1 (hleft ⟨s, c.times_subset hs.1⟩) _
      hcont₁ hcont₂
      (fun q => regularPartHeatKernel_nonneg hJ hJl (hreg q) hlt)
      (fun q => regularPartHeatKernel_nonneg hI hIl
        ((isRegularPoint_restrict_iff hJI hJ hopen hleft _).mp (hreg q)) hlt)
      hd₁ hd₂ rfl
  · rw [regularPartHeatKernel_of_not_mem h, regularPartHeatKernel_of_not_mem]
    exact fun h' => h ⟨(isRegularPoint_restrict_iff hJI hJ hopen hleft y).mpr h'.1, h'.2⟩

/-- **`limitPointedNash` is unchanged by an open time restriction** (the child
`LimitPointedNashRestrictStatement`, proved). -/
theorem limitPointedNashRestrict : LimitPointedNashRestrictStatement.{u} := by
  intro I J F hJI hI hIl hJ hopen hleft n z τ hsJ
  by_cases hτ : 0 < τ
  · rw [limitPointedNash_eq_setIntegral (F.restrict hJI) n z hτ hsJ,
      limitPointedNash_eq_setIntegral F n _ hτ (hJI hsJ)]
    congr 1
    have hfun : nashPotential (F.restrict hJI) n z τ hsJ =
        nashPotential F n (F.restrictSpaceTimeEquiv hJI z).val τ (hJI hsJ) := by
      funext y
      unfold nashPotential
      rw [regularPartHeatKernel_restrict_eq hJI hI hIl hJ hopen hleft]
      rfl
    have hset : regularSlice (F.restrict hJI) ⟨_, hsJ⟩ =
        regularSlice F ⟨_, hJI hsJ⟩ := by
      ext y
      exact isRegularPoint_restrict_iff hJI hJ hopen hleft ⟨⟨_, hsJ⟩, y⟩
    rw [hfun, hset]
    rfl
  · rw [limitPointedNash_of_nonpos _ _ _ (not_lt.1 hτ),
      limitPointedNash_of_nonpos _ _ _ (not_lt.1 hτ)]

/-- **Theorem 15.45(c) on the limit flow (`Thm1560SmallScaleNashStatement`)**, over Lane B's
window form `NashTransferSmallScaleStatement'` (`Thm_NN_in_limit` (c), l.5256) and the
restriction invariance of `limitPointedNash`. -/
theorem thm1560SmallScaleNash_of_children {n Δ : ℕ}
    (hc : ∀ [NeZero (Module.finrank ℝ E)], NashTransferSmallScaleStatement'.{u} E)
    (hres : LimitPointedNashRestrictStatement.{u}) :
    Thm1560SmallScaleNashStatement.{u} E n Δ := by
  intro _ hn _ _ Y Z hlim φ R C hZ x hx hx0 ε hε
  set a : ℝ := (x.time : ℝ) - 1 with ha
  have ha0 : a < 0 := by linarith
  obtain ⟨N, hNs⟩ := hZ.exists_setting_restrict hlim a
  obtain ⟨hlt, hS⟩ := hNs N le_rfl
  have hIn := limitRowWindow_nontrivial ha0 hlt hS
  have hsw : (x.time : ℝ) ∈ Ioo a 0 := ⟨by linarith, hx0⟩
  have hzreg := limitRowWindowPoint_mem_regularPart Z φ R hZ.2.1 N a x.time.2 hsw x.point hx
  obtain ⟨r, hr, hbase, -, hNz⟩ := hc (limitRowWindow Z φ R N a)
    (limitRowWindowCorrespondence Z φ R C N a) (∅ ∩ Ioo a 0) hS hIn 1 Y one_pos
    (limitRowWindowNashSupportRow' Z φ R N a) ⟨0, fun _ => le_rfl⟩
    (limitRowWindowPoint Z φ R N a x.time.2 hsw x.point) hzreg (limitRowWindow_htop _) ε hε
  have hr2 : r ^ 2 < 1 := by
    have h := hbase.1.2.1
    change a < (x.time : ℝ) - r ^ 2 at h
    linarith
  have hr1 : r ≤ 1 := by nlinarith
  have hmem : ∀ s : ℝ, s ≤ 0 → s ∈ R.times := fun s h => by rw [hZ.2.1]; exact h
  have hI : R.times.OrdConnected := by rw [hZ.2.1]; exact ordConnected_Iic
  have hIl : ∀ t ∈ R.times, ∃ s ∈ R.times, s < t := fun t ht => by
    rw [hZ.2.1] at ht
    exact ⟨t - 1, hmem _ (by linarith [mem_Iic.1 ht]), by linarith⟩
  have hJ : ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times).OrdConnected :=
    (ordConnected_Iic.inter ordConnected_Ioo).inter hI
  have hopen : IsOpen (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) :
      Set R.times) := by
    have he : (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) : Set R.times) =
        {t : R.times | a < (t : ℝ)} ∩ {t : R.times | (t : ℝ) < 0} := by
      ext t
      exact ⟨fun h => ⟨h.1.2.1, h.1.2.2⟩,
        fun h => ⟨⟨(show (t : ℝ) < 0 from h.2).le, h.1, h.2⟩, t.2⟩⟩
    rw [he]
    exact (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  have hleft : ∀ t : ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times : Set ℝ),
      IsLeftAccumulationTime ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) t := by
    intro t
    have h1 : a < (t : ℝ) := t.2.1.2.1
    have h2 : (t : ℝ) < 0 := t.2.1.2.2
    refine isLeftAccumulationTime_of_ordConnected hJ t ⟨⟨(a + t) / 2, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩, ?_⟩
    · exact show (a + t) / 2 ≤ 0 by linarith
    · linarith
    · linarith
    · exact hmem _ (by linarith)
    · exact show (a + t) / 2 < (t : ℝ) by linarith
  have heq := hres R.flow inter_subset_right hI hIl hJ hopen hleft (Module.finrank ℝ E)
    (limitRowWindowPoint Z φ R N a x.time.2 hsw x.point) (r ^ 2) hbase
  refine ⟨r, hr, hr1, ?_⟩
  rw [← hn]
  exact hNz.trans_eq heq

/-- **Theorem 15.45(c) on the limit flow over Lane B's window form alone**
(`NashTransferSmallScaleStatement'`, Bamler III `Thm_NN_in_limit` (c), l.5256). -/
theorem thm1560SmallScaleNash_of_windowSmallScale {n Δ : ℕ}
    (hc : ∀ [NeZero (Module.finrank ℝ E)], NashTransferSmallScaleStatement'.{u} E) :
    Thm1560SmallScaleNashStatement.{u} E n Δ :=
  thm1560SmallScaleNash_of_children hc limitPointedNashRestrict

end RicciFlow.Bamler.Structure
