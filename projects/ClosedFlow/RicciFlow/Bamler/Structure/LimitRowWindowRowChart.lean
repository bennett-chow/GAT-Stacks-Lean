/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowRegularStarAssembly
import RicciFlow.Bamler.MetricFlow.OriginalNoncollapseChart
import RicciFlow.Bamler.MetricFlow.ModelChangeTransport
import RicciFlow.Bamler.MetricFlow.FlowIsometryRegularChart
import RicciFlow.Bamler.MetricFlow.RegularChartTimeLift
import RicciFlow.Bamler.MetricFlow.ConjugateSupportFlowIsometry
import RicciFlow.Bamler.Entropy.NashScaling

/-! # One regular chart of a limit-row window row

Bamler II (Inventiones 2023), Section 9 introduction, and Bamler I, Theorem 6.1: at a point of
a window row with curvature radius `> n ρ`, a two-sided time margin and a Nash floor `-B` at
scale `ρ²`, the original row carries a regular chart with the bounds of Definition 9.20 at
scale `ρ` and volume constant `c_n e^{-B} (ρ/2)^n`.

The proof reads the translated row in the model `ℝ^{dim E}` (`ModelChanged E M`) on the open
time set `J' = (shiftStart, 0) ∩ (a, 0)`, applies the `ℝⁿ` chart theorem
`regularChartOfRicciFlowOn_bounds_of_entropy_curvatureRadius` there, and carries the chart
through the model change (`modelChangeFlowIsometry`), the support identification
(`ofConjugateHeatFlowSupportFlowIsometry`) and the open time lift
(`liftTimeRestrictionOfLeftAccumulation`) into the window row.

* `LimitRow.exists_windowRegularChart`: the chart on one row window.
* `limitRowWindowRowChart`: `LimitRowWindowRowChartStatement E`.
* `badRowWindowRowChart`: `BadRowWindowRowChartStatement E`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Parabolic RicciFlow.Geometry.ModelChange
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume RicciFlow.Analysis.Heat.Evolving
open scoped Topology ENNReal NNReal Manifold
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The parabolic bound radius can only grow when the time domain shrinks. -/
private theorem parabolicBoundRadius_anti_domain {X : Type*} {d : ℝ → X → X → ℝ≥0∞}
    {F : ℝ → X → ℝ} {I J : Set ℝ} (hJI : J ⊆ I) (x : X) (t : ℝ) :
    parabolicBoundRadius d F I x t ≤ parabolicBoundRadius d F J x t :=
  iSup₂_le fun r hr => le_iSup₂_of_le
    (f := fun r (_ : IsParabolicBoundRadius d F J x t r) => ENNReal.ofReal r) r
    ⟨hr.1, fun s hs => hr.2 s (hJI hs)⟩ le_rfl

/-- The translated row read in `ℝ^{dim E}` has the Nash entropy of the original row. -/
private theorem LimitRow.modelChanged_shift_entropy {Y : ℝ} (X : LimitRow.{u} E Y)
    {t τ : ℝ} (hs : X.shiftStart ≤ t - τ) (hτ : 0 < τ) (ht : t ≤ 0) (x : X.M) :
    pointedNashEntropy (fun r => modelChangedMetric (X.shiftMetric r))
        (X.shiftKernel : KernelFunction (ModelChanged E X.M)) (t - τ) t
        (x : ModelChanged E X.M) =
      pointedNashEntropy X.S.base.metric X.K (X.T + t - τ) (X.T + t) x := by
  have h1 := pointedNashEntropy_modelChanged X.shiftMetric X.shiftKernel (t - τ) t x
  have hs' : splittingStart X.T X.tolerance 1 ≤ X.T + t - τ := by
    have := X.shiftStart_eq
    linarith
  have h2 := pointedNashEntropy_parabolic_rescale (s := X.T + t - τ) (t := X.T + t)
    X.heatKernel hs' (by linarith) (by linarith) 1 one_pos X.T x
  have e1 : (1 : ℝ) * (X.T + t - τ - X.T) = t - τ := by ring
  have e2 : (1 : ℝ) * (X.T + t - X.T) = t := by ring
  rw [e1, e2] at h2
  exact h1.trans h2

/-- The translated row read in `ℝ^{dim E}` on a smaller time domain has curvature radius at
least that of the original row. -/
private theorem LimitRow.curvatureRadius_le_modelChanged {Y : ℝ} (X : LimitRow.{u} E Y)
    {D' : RealTimeInterval} (hD : D'.carrier ⊆ Icc X.shiftStart 0) (x : X.M) (t : ℝ) :
    curvatureRadius X.S x (X.T + t) ≤
      curvatureRadius (modelChangedSolution
        ({ base := parabolicFamily X.S.base X.T 1 one_pos } :
          SolutionOn (I := 𝓘(ℝ, E)) (M := X.M) D')) (x : ModelChanged E X.M) t := by
  rw [curvatureRadius_modelChanged]
  have hT : X.T ∈ X.D.carrier := X.window ⟨X.start_lt.le, le_rfl⟩
  have h := curvatureRadius_parabolicSolution X.S X.T 1 one_pos hT t x
  have hp : parabolicTime X.T 1 t = X.T + t := by simp [parabolicTime]
  rw [Real.sqrt_one, ENNReal.ofReal_one, one_mul, hp] at h
  rw [← h]
  unfold curvatureRadius
  exact parabolicBoundRadius_anti_domain (fun r hr => X.shift_slab_subset (hD hr)) _ _

/-- **One regular chart of a row window.** At a point `z` of the window `[shiftStart, 0] ∩
(a, 0)` of a limit row, a curvature radius `> n ρ` at the untranslated time, a two-sided margin
and a Nash floor `-B` at scale `ρ²` give a regular chart of the window through `z` with the
bounds of Definition 9.20 at scale `ρ`. -/
theorem LimitRow.exists_windowRegularChart [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (X : LimitRow.{u} E Y) (a : ℝ)
    (z : (X.slabPair.restrict
      (inter_subset_left : Icc X.shiftStart 0 ∩ Ioo a 0 ⊆ _)).flow.SpaceTime)
    (ρ B : ℝ) (hρ : 0 < ρ)
    (hcurv : ENNReal.ofReal ((Module.finrank ℝ E : ℝ) * ρ) <
      curvatureRadius X.S (z.point.val : X.M) (X.T + z.time))
    (hwin : Icc ((z.time : ℝ) - ρ ^ 2) (z.time + ρ ^ 2) ⊆ Ioo a 0)
    (hstart : X.shiftStart < z.time - ρ ^ 2)
    (hN : -B ≤ pointedNashEntropy X.S.base.metric X.K (X.T + z.time - ρ ^ 2) (X.T + z.time)
      (z.point.val : X.M)) :
    ∃ (ψ : (X.slabPair.restrict
        (inter_subset_left : Icc X.shiftStart 0 ∩ Ioo a 0 ⊆ _)).flow.RegularChart)
      (y : ψ.Carrier) (ht : (z.time : ℝ) ∈ ψ.times),
      ψ.toSpaceTime (y, ⟨_, ht⟩) = z ∧
      (ψ.toChartFlow y z.time).Bounds ρ (noncollapseVolumeConstant (Module.finrank ℝ E) *
        Real.exp (-B) * (ρ / 2) ^ Module.finrank ℝ E) ∧
      Icc ((z.time : ℝ) - ρ ^ 2) (z.time + ρ ^ 2) ⊆ ψ.openTimes := by
  have hρ2 : 0 < ρ ^ 2 := pow_pos hρ 2
  have htmem : (z.time : ℝ) ∈ Icc ((z.time : ℝ) - ρ ^ 2) (z.time + ρ ^ 2) :=
    ⟨by linarith, by linarith⟩
  have ht0 : (z.time : ℝ) < 0 := (hwin htmem).2
  -- the open time set of the chart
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
  have hwJ : Icc ((z.time : ℝ) - ρ ^ 2) (z.time + ρ ^ 2) ⊆ J' :=
    fun r hr => ⟨⟨by linarith [hr.1], (hwin hr).2⟩, hwin hr⟩
  have htJ : (z.time : ℝ) ∈ J' := hwJ htmem
  -- the translated row read in `ℝ^{dim E}` on `J'`
  let D' : RealTimeInterval :=
    { carrier := J'
      regular := J'
      initial := z.time
      initial_mem := htJ
      regular_subset := subset_rfl
      regular_isOpen := hJ'o
      regular_mem_nhds := fun h => hJ'o.mem_nhds h }
  let S₀ : SolutionOn (I := 𝓘(ℝ, E)) (M := X.M) D' :=
    { base := parabolicFamily X.S.base X.T 1 one_pos }
  let S' := modelChangedSolution S₀
  have hflowE := X.shift_isRicciFlowOn.mono hJ's
  have hKE := X.shift_isEvolvingHeatKernelOn.mono hJ's
  have hflowR : RicciFlow.Geometry.Flow.IsRicciFlowOn S'.base.metric J' :=
    (isRicciFlowOn_modelChanged X.shiftStart_lt X.shift_isRicciFlowOn).mono hJ's
  have hKR : IsEvolvingHeatKernelOn S'.base.metric J'
      (X.shiftKernel : KernelFunction (ModelChanged E X.M)) :=
    (isEvolvingHeatKernelOn_modelChanged X.shift_isEvolvingHeatKernelOn
      X.shift_isRicciFlowOn.metric_local_extension).mono hJ's
  -- the curvature radius and the Nash floor
  have hrad : ENNReal.ofReal ((Module.finrank ℝ E : ℝ) * ρ) <
      curvatureRadius S' (z.point.val : ModelChanged E X.M) z.time :=
    hcurv.trans_le (X.curvatureRadius_le_modelChanged (D' := D') hJ's _ _)
  have hNR : -B ≤ pointedNashEntropy S'.base.metric
      (X.shiftKernel : KernelFunction (ModelChanged E X.M)) (z.time - ρ ^ 2) z.time
      (z.point.val : ModelChanged E X.M) :=
    le_of_le_of_eq hN (X.modelChanged_shift_entropy hstart.le hρ2 ht0.le (z.point.val : X.M)).symm
  -- the `ℝⁿ` chart and its bounds
  have hv := regularChartOfRicciFlowOn_bounds_of_entropy_curvatureRadius S' hJ'c
    interior_subset hJ'l hflowR hKR (z.point.val : ModelChanged E X.M) hρ (τ := ρ ^ 2)
    (by nlinarith) (fun r hr => hwJ ⟨hr.1, by linarith [hr.2]⟩) hrad hwJ hNR
  -- transport to the window row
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
  refine ⟨ψ, (z.point.val : ModelChanged E X.M), htJ, ?_, hv.2.1, ?_⟩
  · rfl
  · intro r hr
    exact ⟨hwJ hr, mem_nhdsWithin_of_mem_nhds (hJ'o.mem_nhds (hwJ hr))⟩

/-- **`LimitRowWindowRowChartStatement E`**: one regular chart of a limit-row window row. -/
theorem limitRowWindowRowChart : LimitRowWindowRowChartStatement.{u} E := by
  intro _ Y Z φ R M a k z ρ B hρ hcurv hwin hstart hN
  exact (Z (φ (k + M))).exists_windowRegularChart a z ρ B hρ hcurv hwin hstart hN

/-- **`BadRowWindowRowChartStatement E`**: the bad-row form, through the underlying limit rows. -/
theorem badRowWindowRowChart : BadRowWindowRowChartStatement.{u} E :=
  badRowWindowRowChart_of_limitRow limitRowWindowRowChart

end RicciFlow.Bamler.Structure
