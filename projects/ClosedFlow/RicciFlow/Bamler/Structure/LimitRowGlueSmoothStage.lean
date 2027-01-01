/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowStarDim
import RicciFlow.Bamler.Spacetime.SliceTransition

/-! # Slices of window-row regular charts are smooth into the row manifold

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31, journal
9.21), proof l.6018–6186: the stage charts of the atlas, read in the row manifold, are smooth.

`LimitRow.contMDiff_windowRegularChart_slice`: for a limit row `X` whose slab starts below `a`,
every slice of every regular chart of the window `[shiftStart, 0] ∩ (a, 0)`, read in `X.M`, is
`C^∞`. Through each slice point passes the identity chart of the row read in `ℝ^{dim E}` (the
construction of `LimitRow.exists_windowRegularChart_dim`), whose slices are the model change
`ModelChanged E X.M → X.M` (a diffeomorphism); the slice transition into it is a smooth local
isometry (local Myers–Steenrod, `RegularChart.exists_sliceTransition_isometry`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence RicciFlow.Geometry.ModelChange
open RicciFlow.Analysis.Heat.Evolving
open scoped Topology ENNReal NNReal Manifold ContDiff
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Slices of window-row regular charts are smooth into the row manifold.** -/
theorem LimitRow.contMDiff_windowRegularChart_slice [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (X : LimitRow.{u} E Y) (a : ℝ) (hlt : X.shiftStart < a)
    (c : (X.slabPair.restrict
      (inter_subset_left : Icc X.shiftStart 0 ∩ Ioo a 0 ⊆ _)).flow.RegularChart)
    (t : c.times) :
    ContMDiff (𝓡 c.dim) 𝓘(ℝ, E) ∞ (show c.Carrier → X.M from fun y => (c.slice t y).val) := by
  intro y0
  let z := c.toSpaceTime (y0, t)
  have hz : X.shiftStart < (z.time : ℝ) := hlt.trans (c.toSpaceTime (y0, t)).time.2.1.2.1
  let J' : Set ℝ := Ioo X.shiftStart 0 ∩ Ioo a 0
  have hJ'o : IsOpen J' := isOpen_Ioo.inter isOpen_Ioo
  have hJ'c : OrdConnected J' := ordConnected_Ioo.inter ordConnected_Ioo
  have hJ's : J' ⊆ Icc X.shiftStart 0 := fun r hr => Ioo_subset_Icc_self hr.1
  have hJ'W : J' ⊆ (Icc X.shiftStart 0 ∩ Ioo a 0) ∩ Icc X.shiftStart 0 :=
    fun r hr => ⟨⟨hJ's hr, hr.2⟩, hJ's hr⟩
  have hJ'l : ∀ r ∈ J', ∃ s ∈ J', s < r := by
    intro r hr
    have h1 : max X.shiftStart a < r := max_lt hr.1.1 hr.2.1
    have h2 := le_max_left X.shiftStart a
    have h3 := le_max_right X.shiftStart a
    refine ⟨(max X.shiftStart a + r) / 2, ⟨⟨by linarith, by linarith [hr.1.2]⟩,
      ⟨by linarith, by linarith [hr.1.2]⟩⟩, by linarith⟩
  have htJ : (z.time : ℝ) ∈ J' := ⟨⟨hz, z.time.2.1.2.2⟩, z.time.2.1.2⟩
  have hflowE := X.shift_isRicciFlowOn.mono hJ's
  have hKE := X.shift_isEvolvingHeatKernelOn.mono hJ's
  have hflowR := (isRicciFlowOn_modelChanged X.shiftStart_lt X.shift_isRicciFlowOn).mono hJ's
  have hKR := (isEvolvingHeatKernelOn_modelChanged X.shift_isEvolvingHeatKernelOn
    X.shift_isRicciFlowOn.metric_local_extension).mono hJ's
  have hfull : ∀ r : J', (X.slabConjugate.probability ⟨r, hJ's r.2⟩ :
      Measure (X.slabFlow.Slice ⟨r, hJ's r.2⟩)).support = univ := by
    intro r
    rw [MetricFlow.ConjugateHeatFlow.support_eq_sliceSupport _ _
      ⟨r, hJ's r.2⟩ ⟨0, X.isGreatest_slab.1⟩ r.2.1.2]
    unfold LimitRow.slabFlow metricFlowOfRicciFlowOn
    exact sliceSupport_evolvingMetricFlowOfSuperRicciFlowOn_eq_univ ordConnected_Icc _ _ _
      (t := ⟨0, X.isGreatest_slab.1⟩) r.2.1.2
  let W := (X.slabPair.restrict (inter_subset_left : Icc X.shiftStart 0 ∩ Ioo a 0 ⊆ _)).flow
  let iso3 : FlowIsometry (X.slabPair.flow.restrict hJ's) (W.restrict hJ'W) :=
    FlowIsometry.refl _
  let iso : FlowIsometry (metricFlowOfRicciFlowOn hJ'c hflowR hKR) (W.restrict hJ'W) :=
    ((modelChangeFlowIsometry hJ'c hflowE hKE hflowR hKR).trans
      (ofConjugateHeatFlowSupportFlowIsometry X.slabConjugate hJ's hfull).symm).trans iso3
  have hopen : IsOpen (Subtype.val ⁻¹' J' :
      Set ↥((Icc X.shiftStart 0 ∩ Ioo a 0) ∩ Icc X.shiftStart 0)) :=
    hJ'o.preimage continuous_subtype_val
  have hleft : ∀ r : J', IsLeftAccumulationTime J' r := by
    intro r
    apply MetricFlow.isLeftAccumulationTime_of_ordConnected hJ'c r
    obtain ⟨s, hs, hsr⟩ := hJ'l r r.2
    exact ⟨⟨s, hs⟩, hsr⟩
  let ψ : W.RegularChart :=
    ((regularChartOfRicciFlowOn hJ'c hJ'l hflowR hKR).mapFlowIsometry iso
      ).liftTimeRestrictionOfLeftAccumulation hopen hleft
  have hψ : ψ.toSpaceTime ((z.point.val : ModelChanged E X.M), ⟨_, htJ⟩) = z := rfl
  have hval : ∀ (r : ψ.times) (w : ψ.Carrier),
      (show X.M from (ψ.slice r w).val) = modelChangeDiffeomorph E X.M w := fun _ _ => rfl
  obtain ⟨-, χ, U, hU, hy0U, -, hχ, hχd, -⟩ :=
    RegularChart.exists_sliceTransition_isometry c ψ t.2 htJ hψ.symm
  have heq : ∀ y ∈ U, (show c.Carrier → X.M from fun y => (c.slice t y).val) y =
      modelChangeDiffeomorph E X.M (χ y) := by
    intro y hy
    have h := hχ y hy
    simp only [RegularChart.toSpaceTime, SpaceTime.mk.injEq, heq_eq_eq, true_and] at h
    refine Eq.trans ?_ (hval ⟨_, htJ⟩ (χ y))
    exact congrArg Subtype.val h
  have hχ0 : ContMDiffAt (𝓡 c.dim) (𝓡 ψ.dim) ∞ χ y0 := (hχd ⟨y0, hy0U⟩).contMDiffAt
  have hd : ContMDiff (𝓡 ψ.dim) 𝓘(ℝ, E) ∞
      (fun w : ψ.Carrier => modelChangeDiffeomorph E X.M w) :=
    (modelChangeDiffeomorph E X.M).contMDiff
  exact (hd.contMDiffAt.comp y0 hχ0).congr_of_eventuallyEq
    (Filter.eventually_of_mem (hU.mem_nhds hy0U) heq)

end RicciFlow.Bamler.Structure
