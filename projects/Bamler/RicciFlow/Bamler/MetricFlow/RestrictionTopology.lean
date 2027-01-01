/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.NaturalConvergence
/-! # The natural topology under time restriction
At left-accumulation times of the restricted domain, its natural topology
agrees with the subspace topology inherited from the ambient space-time.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure Set Filter
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ}

/-- Identify a restricted flow's points with the actual ambient time slab. -/
def restrictSpaceTimeEquiv (F : MetricFlow.{u} I) {J : Set ℝ} (hJI : J ⊆ I) :
    (F.restrict hJI).SpaceTime ≃ {x : F.SpaceTime // (x.time : ℝ) ∈ J} where
  toFun x := ⟨⟨⟨x.time, hJI x.time.property⟩, x.point⟩, x.time.property⟩
  invFun x := ⟨⟨x.val.time, x.property⟩, x.val.point⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

/-- The time-restriction inclusion is continuous for arbitrary time subsets. -/
theorem continuous_restrictSpaceTimeEquiv (F : MetricFlow.{u} I)
    {J : Set ℝ} (hJI : J ⊆ I) : Continuous (F.restrictSpaceTimeEquiv hJI) := by
  apply Continuous.subtype_mk
  rw [continuous_def]
  intro U hU x hx
  obtain ⟨r, hr, hUr⟩ := (F.isOpen_natural_iff U).mp hU
    (F.restrictSpaceTimeEquiv hJI x).val hx
  refine ⟨r, hr, ?_⟩
  intro r' hr' hle hb y hy
  exact hUr r' hr' hle (hJI hb) hy

/-- The inverse slab identification is continuous under left accumulation in its time domain. -/
theorem continuous_restrictSpaceTimeEquiv_symm (F : MetricFlow.{u} I)
    {J : Set ℝ} (hJI : J ⊆ I) (hJ : ∀ t : J, IsLeftAccumulationTime J t) :
    Continuous (F.restrictSpaceTimeEquiv hJI).symm := by
  rw [continuous_iff_continuousAt]
  intro x
  apply (F.restrict hJI).tendsto_of_time_of_hasPastKernelLimit
    (F.restrictSpaceTimeEquiv hJI).symm (𝓝 x) ((F.restrictSpaceTimeEquiv hJI).symm x)
    (hJ _)
  · exact (F.continuous_time.comp continuous_subtype_val).continuousAt
  · have hk := F.hasPastKernelLimit_of_tendsto
      (fun y : {x : F.SpaceTime // (x.time : ℝ) ∈ J} => y.val) (𝓝 x) x.val
      continuous_subtype_val.continuousAt
    intro s hs ε hε
    exact hk ⟨s, hJI s.property⟩ hs ε hε

/-- Time restriction preserves the ambient subspace topology on a left-accumulating domain. -/
def restrictSpaceTimeHomeomorph (F : MetricFlow.{u} I) {J : Set ℝ} (hJI : J ⊆ I)
    (hJ : ∀ t : J, IsLeftAccumulationTime J t) :
    (F.restrict hJI).SpaceTime ≃ₜ {x : F.SpaceTime // (x.time : ℝ) ∈ J} where
  toEquiv := F.restrictSpaceTimeEquiv hJI
  continuous_toFun := F.continuous_restrictSpaceTimeEquiv hJI
  continuous_invFun := F.continuous_restrictSpaceTimeEquiv_symm hJI hJ
/-- An interval time with an earlier interval point is a left-accumulation time. -/
theorem isLeftAccumulationTime_of_ordConnected (hI : I.OrdConnected)
    (t : I) (ht : ∃ s : I, s < t) : IsLeftAccumulationTime I t := by
  intro ε hε
  obtain ⟨s, hst⟩ := ht
  obtain ⟨r, hl, hr⟩ := exists_between (show max (s : ℝ) ((t : ℝ) - ε) < t by
    exact max_lt hst (by linarith))
  refine ⟨r, hI.out s.property t.property ⟨(le_max_left _ _).trans hl.le, hr.le⟩,
    (le_max_right _ _).trans_lt hl, hr⟩


end Bamler.MetricFlow
