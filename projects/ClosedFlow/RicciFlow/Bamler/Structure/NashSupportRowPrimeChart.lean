/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashSupportRowPrime
import RicciFlow.Bamler.Structure.NoncollapsedChartRealization

/-! # One regular chart of a restriction-branch support row

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.5304 (`Lem_tdrrm`); Bamler II,
Definition 9.20; Bamler I, Theorem 6.1.

`NashSupportRow'.exists_rowRegularChart` is `ClosedPointedRicciSequence.exists_rowRegularChart`
(`NoncollapsedChartRealization.lean`) for a restriction-branch row `NashSupportRow' E τ₀ Y₀ P`:
at a point `z` of `P` with curvature radius `> n r`, a two-sided window
`[t - r², t + r²] ⊆ (c, d)` with `[c, d]` among the times of `P`, and a Nash floor `-B` at scale
`r²`, the pair `P` carries a regular chart through `z` with the bounds of Definition 9.20 at
scale `r` and volume constant `c_n e^{-B} (r/2)^n`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Parabolic RicciFlow.Geometry.ModelChange
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume RicciFlow.Analysis.Heat.Evolving
open scoped Topology ENNReal NNReal Manifold
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- The parabolic bound radius can only grow when the time domain shrinks. -/
private theorem parabolicBoundRadius_anti_domain'' {X : Type*} {d : ℝ → X → X → ℝ≥0∞}
    {F : ℝ → X → ℝ} {I J : Set ℝ} (hJI : J ⊆ I) (x : X) (t : ℝ) :
    parabolicBoundRadius d F I x t ≤ parabolicBoundRadius d F J x t :=
  iSup₂_le fun r hr => le_iSup₂_of_le
    (f := fun r (_ : IsParabolicBoundRadius d F J x t r) => ENNReal.ofReal r) r
    ⟨hr.1, fun s hs => hr.2 s (hJI hs)⟩ le_rfl

namespace NashSupportRow'

variable {τ₀ Y₀ : ℝ} {I : Set ℝ} {P : MetricFlowPair.{u} I}

/-- The support pair of a row, restricted to the ambient times: the pair `P` itself
(`realize`). -/
abbrev supportPair (ρ : NashSupportRow'.{u} E τ₀ Y₀ P) : MetricFlowPair.{u} I :=
  (MetricFlowPair.ofConjugateHeatFlowSupport
    ((metricFlowOfRicciFlowOn ρ.ordConnected ρ.isRicciFlowOn ρ.isKernel
      ).conjugateHeatKernelOfGreatest ρ.isGreatest ρ.pole)).restrict ρ.ambient_subset

/-- **One regular chart of the restricted support pair**, for any pair `P'` equal to it and any
point `z` of `P'` whose row point is `q`. -/
theorem exists_regularChart_of_eq (ρ : NashSupportRow'.{u} E τ₀ Y₀ P)
    {P' : MetricFlowPair.{u} I} (hP' : P' = ρ.supportPair) (z : P'.flow.SpaceTime) (q : ρ.M)
    (hq : ∀ z' : ρ.supportPair.flow.SpaceTime, HEq z z' → q = z'.point.val)
    (r B c d : ℝ) (hr : 0 < r) (hcd : c < d) (hsub : Icc c d ⊆ P'.times)
    (hcurv : ENNReal.ofReal ((Module.finrank ℝ E : ℝ) * r) <
      curvatureRadius ρ.toNashSupportRow.solution q z.time)
    (hwin : Icc ((z.time : ℝ) - r ^ 2) (z.time + r ^ 2) ⊆ Ioo c d)
    (hN : -B ≤ pointedNashEntropy ρ.metric ρ.kernel (z.time - r ^ 2) z.time q) :
    ∃ (ψ : P'.flow.RegularChart) (y : ψ.Carrier) (ht : (z.time : ℝ) ∈ ψ.times),
      ψ.toSpaceTime (y, ⟨_, ht⟩) = z ∧
      (ψ.toChartFlow y z.time).Bounds r (noncollapseVolumeConstant (Module.finrank ℝ E) *
        Real.exp (-B) * (r / 2) ^ Module.finrank ℝ E) ∧
      Icc ((z.time : ℝ) - r ^ 2) (z.time + r ^ 2) ⊆ ψ.openTimes := by
  subst hP'
  have hqz : q = z.point.val := hq z HEq.rfl
  subst hqz
  have hρ2 : 0 < r ^ 2 := pow_pos hr 2
  have htmem : (z.time : ℝ) ∈ Icc ((z.time : ℝ) - r ^ 2) (z.time + r ^ 2) :=
    ⟨by linarith, by linarith⟩
  let J' : Set ℝ := Ioo c d
  have hJ'o : IsOpen J' := isOpen_Ioo
  have hJ'c : OrdConnected J' := ordConnected_Ioo
  have hJ'P : J' ⊆ I ∩ ρ.D := Ioo_subset_Icc_self.trans hsub
  have hJ's : J' ⊆ ρ.D := hJ'P.trans inter_subset_right
  have hIcc : Icc c d ⊆ ρ.D := hsub.trans inter_subset_right
  have hJ'l : ∀ s ∈ J', ∃ s' ∈ J', s' < s := by
    intro s hs
    exact ⟨(c + s) / 2, ⟨by linarith [hs.1], by linarith [hs.1, hs.2]⟩, by linarith [hs.1]⟩
  have htJ : (z.time : ℝ) ∈ J' := hwin htmem
  let D' : RealTimeInterval :=
    { carrier := J'
      regular := J'
      initial := z.time
      initial_mem := htJ
      regular_subset := subset_rfl
      regular_isOpen := hJ'o
      regular_mem_nhds := fun h => hJ'o.mem_nhds h }
  let S₀ : SolutionOn (I := 𝓘(ℝ, E)) (M := ρ.M) D' := { base := ρ.toNashSupportRow.solution.base }
  let S' := modelChangedSolution S₀
  have hflowI := ρ.isRicciFlowOn.mono hIcc
  have hflowE := ρ.isRicciFlowOn.mono hJ's
  have hKE := ρ.isKernel.mono hJ's
  have hflowR : RicciFlow.Geometry.Flow.IsRicciFlowOn S'.base.metric J' :=
    (isRicciFlowOn_modelChanged hcd hflowI).mono Ioo_subset_Icc_self
  have hKR : IsEvolvingHeatKernelOn S'.base.metric J'
      (ρ.kernel : KernelFunction (ModelChanged E ρ.M)) :=
    (isEvolvingHeatKernelOn_modelChanged (ρ.isKernel.mono hIcc)
      hflowI.metric_local_extension).mono Ioo_subset_Icc_self
  have hle : curvatureRadius ρ.toNashSupportRow.solution z.point.val z.time ≤
      curvatureRadius S' (z.point.val : ModelChanged E ρ.M) z.time := by
    refine le_of_le_of_eq ?_ (curvatureRadius_modelChanged S₀ z.point.val z.time).symm
    unfold curvatureRadius
    exact parabolicBoundRadius_anti_domain'' hJ's _ _
  have hrad : ENNReal.ofReal ((Module.finrank ℝ E : ℝ) * r) <
      curvatureRadius S' (z.point.val : ModelChanged E ρ.M) z.time :=
    hcurv.trans_le hle
  have hNR : -B ≤ pointedNashEntropy S'.base.metric
      (ρ.kernel : KernelFunction (ModelChanged E ρ.M)) (z.time - r ^ 2) z.time
      (z.point.val : ModelChanged E ρ.M) :=
    le_of_le_of_eq hN (pointedNashEntropy_modelChanged ρ.metric ρ.kernel _ _ _).symm
  have hv := regularChartOfRicciFlowOn_bounds_of_entropy_curvatureRadius S' hJ'c
    interior_subset hJ'l hflowR hKR (z.point.val : ModelChanged E ρ.M) hr (τ := r ^ 2)
    (by nlinarith) (fun s hs => hwin ⟨hs.1, by linarith [hs.2]⟩) hrad hwin hNR
  have hT : IsGreatest ρ.D ρ.top := ρ.isGreatest
  let O := metricFlowOfRicciFlowOn ρ.ordConnected ρ.isRicciFlowOn ρ.isKernel
  let ν := O.conjugateHeatKernelOfGreatest hT ρ.pole
  have hdT : d ≤ ρ.top := hT.2 (hIcc ⟨hcd.le, le_rfl⟩)
  have hfull : ∀ s : J', (ν.probability ⟨s, hJ's s.2⟩ :
      Measure (O.Slice ⟨s, hJ's s.2⟩)).support = univ := by
    intro s
    have hsT : (⟨s, hJ's s.2⟩ : ρ.D) < ⟨ρ.top, hT.1⟩ :=
      show (s : ℝ) < ρ.top from s.2.2.trans_le hdT
    rw [MetricFlow.ConjugateHeatFlow.support_eq_sliceSupport _ _ _ ⟨ρ.top, hT.1⟩ hsT]
    unfold O metricFlowOfRicciFlowOn
    exact sliceSupport_evolvingMetricFlowOfSuperRicciFlowOn_eq_univ _ _ _ _ hsT
  let iso : FlowIsometry (metricFlowOfRicciFlowOn hJ'c hflowR hKR)
      (ρ.supportPair.flow.restrict hJ'P) :=
    (modelChangeFlowIsometry hJ'c hflowE hKE hflowR hKR).trans
      (ofConjugateHeatFlowSupportFlowIsometry ν hJ's hfull).symm
  have hopen : IsOpen (Subtype.val ⁻¹' J' : Set (I ∩ ρ.D : Set ℝ)) :=
    hJ'o.preimage continuous_subtype_val
  have hleft : ∀ s : J', IsLeftAccumulationTime J' s := by
    intro s
    apply MetricFlow.isLeftAccumulationTime_of_ordConnected hJ'c s
    obtain ⟨s', hs', hss⟩ := hJ'l s s.2
    exact ⟨⟨s', hs'⟩, hss⟩
  let ψ : ρ.supportPair.flow.RegularChart :=
    ((regularChartOfRicciFlowOn hJ'c hJ'l hflowR hKR).mapFlowIsometry iso
      ).liftTimeRestrictionOfLeftAccumulation hopen hleft
  refine ⟨ψ, (z.point.val : ModelChanged E ρ.M), htJ, ?_, hv.2.1, ?_⟩
  · rfl
  · intro s hs
    exact ⟨hwin hs, mem_nhdsWithin_of_mem_nhds (hJ'o.mem_nhds (hwin hs))⟩

/-- **One regular chart of a restriction-branch row** (the restriction-branch form of
`ClosedPointedRicciSequence.exists_rowRegularChart`). -/
theorem exists_rowRegularChart (ρ : NashSupportRow'.{u} E τ₀ Y₀ P) (z : P.flow.SpaceTime)
    (r B c d : ℝ) (hr : 0 < r) (hcd : c < d) (hsub : Icc c d ⊆ P.times)
    (hcurv : ENNReal.ofReal ((Module.finrank ℝ E : ℝ) * r) < ρ.radius z)
    (hwin : Icc ((z.time : ℝ) - r ^ 2) (z.time + r ^ 2) ⊆ Ioo c d)
    (hN : -B ≤ pointedNashEntropy ρ.metric ρ.kernel (z.time - r ^ 2) z.time (ρ.point z)) :
    ∃ (ψ : P.flow.RegularChart) (y : ψ.Carrier) (ht : (z.time : ℝ) ∈ ψ.times),
      ψ.toSpaceTime (y, ⟨_, ht⟩) = z ∧
      (ψ.toChartFlow y z.time).Bounds r (noncollapseVolumeConstant (Module.finrank ℝ E) *
        Real.exp (-B) * (r / 2) ^ Module.finrank ℝ E) ∧
      Icc ((z.time : ℝ) - r ^ 2) (z.time + r ^ 2) ⊆ ψ.openTimes :=
  ρ.exists_regularChart_of_eq ρ.realize.1 z (ρ.point z) (ρ.realize.2 z) r B c d hr hcd hsub
    hcurv hwin hN

end NashSupportRow'

end RicciFlow.Bamler.Structure
