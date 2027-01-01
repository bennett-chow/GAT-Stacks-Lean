/-
Copyright (c) 2026 Ayush Khaitan. All rights reserved.
No license is granted by this file.
Authors: Ayush Khaitan (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SupportRestriction
import RicciFlow.Bamler.MetricFlow.ParabolicTopology
import RicciFlow.MeasureTheory.WassersteinOne.IsometryAmbient

/-!
# The natural topology on intrinsic support

The actual inclusion of support space-time preserves the primal transport
costs defining parabolic neighborhoods. It is a topological embedding for the
existing natural metric-flow topology, including isolated times. No claim is
made that its image is closed in space-time merely because each spatial
support is closed in its own slice.
-/

open MeasureTheory MeasureTheory.ProbabilityMeasure Set Filter Topology
open scoped ENNReal NNReal Topology

universe u

namespace Bamler.MetricFlow

variable {I : Set ℝ} (F : MetricFlow.{u} I)

/-- The inclusion of every support slice, with the original time unchanged. -/
def supportSpaceTimeInclusion (x : F.supportFlow.SpaceTime) : F.SpaceTime :=
  ⟨x.time, x.point.val⟩

/-- The actual support space-time inclusion is injective. -/
theorem supportSpaceTimeInclusion_injective : Function.Injective F.supportSpaceTimeInclusion := by
  rintro ⟨s, x⟩ ⟨t, y⟩ h
  have ht : s = t := congrArg SpaceTime.time h
  cases ht
  have hx : x.val = y.val := eq_of_heq (SpaceTime.mk.inj h).2
  have hxy : x = y := Subtype.ext hx
  cases hxy
  rfl

/-- Taking intrinsic support preserves the exact extended primal transport cost
between two backward rows, including equal times and infinite costs. -/
theorem supportFlow_wassersteinOnePrimal_kernel (s t r : I) (hst : s ≤ t) (hsr : s ≤ r)
    (x : F.supportFlow.Slice t) (y : F.supportFlow.Slice r) :
    wassersteinOnePrimal (F.supportFlow.kernelProbability s t hst x)
      (F.supportFlow.kernelProbability s r hsr y) =
        wassersteinOnePrimal (F.kernelProbability s t hst x.val)
          (F.kernelProbability s r hsr y.val) := by
  have hx : (F.supportFlow.kernelProbability s t hst x).map Subtype.val =
      F.kernelProbability s t hst x.val :=
    Subtype.ext (F.supportFlow_map_kernel s t hst x)
  have hy : (F.supportFlow.kernelProbability s r hsr y).map Subtype.val =
      F.kernelProbability s r hsr y.val :=
    Subtype.ext (F.supportFlow_map_kernel s r hsr y)
  exact (wassersteinOnePrimal_map_eq_of_separable_source
    (F.supportFlow.kernelProbability s t hst x)
    (F.supportFlow.kernelProbability s r hsr y)
    (F.supportFlow_isometry s) (F.supportFlow_measurableEmbedding s)).symm.trans
      (congrArg₂ wassersteinOnePrimal hx hy)

/-- Every supported parabolic neighborhood is the preimage of the original
neighborhood under the actual space-time inclusion. -/
theorem supportSpaceTimeInclusion_preimage_parabolicNeighborhood
    (x : F.supportFlow.SpaceTime) (A Tminus Tplus : ℝ≥0)
    (hb : (x.time : ℝ) - Tminus ∈ I) :
    F.supportSpaceTimeInclusion ⁻¹'
      F.parabolicNeighborhood (F.supportSpaceTimeInclusion x) A Tminus Tplus hb =
        F.supportFlow.parabolicNeighborhood x A Tminus Tplus hb := by
  ext y
  constructor
  · rintro ⟨hy, htime, hcost⟩
    refine ⟨hy, htime, ?_⟩
    exact (F.supportFlow_wassersteinOnePrimal_kernel _ _ _ _ _ x.point y.point).trans_lt hcost
  · rintro ⟨hy, htime, hcost⟩
    refine ⟨hy, htime, ?_⟩
    exact (F.supportFlow_wassersteinOnePrimal_kernel _ _ _ _ _ x.point y.point).symm.trans_lt hcost

/-- The exact preimage identity for the parabolic balls defining natural topology. -/
theorem supportSpaceTimeInclusion_preimage_parabolicBall (x : F.supportFlow.SpaceTime)
    (r : ℝ≥0) (hb : (x.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I) :
    F.supportSpaceTimeInclusion ⁻¹'
      F.parabolicBall (F.supportSpaceTimeInclusion x) r hb =
        F.supportFlow.parabolicBall x r hb :=
  F.supportSpaceTimeInclusion_preimage_parabolicNeighborhood x r (r ^ 2) (r ^ 2) hb

/-- The inclusion is continuous for the actual natural metric-flow topology,
without a concentration or left-accumulation assumption. -/
theorem continuous_supportSpaceTimeInclusion : Continuous F.supportSpaceTimeInclusion := by
  rw [continuous_def]
  intro U hU
  rw [F.supportFlow.isOpen_natural_iff]
  intro x hx
  obtain ⟨r, hr, hball⟩ := (F.isOpen_natural_iff U).mp hU (F.supportSpaceTimeInclusion x) hx
  refine ⟨r, hr, ?_⟩
  intro r' hr' hle hb y hy
  apply hball r' hr' hle hb
  change y ∈ F.supportSpaceTimeInclusion ⁻¹'
    F.parabolicBall (F.supportSpaceTimeInclusion x) r' hb
  rw [F.supportSpaceTimeInclusion_preimage_parabolicBall]
  exact hy

/-- The natural topology of the support flow is exactly the subspace topology
from the original space-time. Isolated times are treated separately, so no
interval or left-accumulation assumption is needed. -/
theorem isEmbedding_supportSpaceTimeInclusion : IsEmbedding F.supportSpaceTimeInclusion := by
  apply IsEmbedding.mk' _ F.supportSpaceTimeInclusion_injective
  intro x
  apply le_antisymm
  · intro U hU
    by_cases ht : IsLeftAccumulationTime I x.time
    · obtain ⟨r, hr, hb, hsub⟩ :=
        (F.supportFlow.mem_nhds_iff_exists_parabolicBall x ht U).mp hU
      refine mem_comap.mpr ⟨F.parabolicBall (F.supportSpaceTimeInclusion x) r hb,
        F.parabolicBall_mem_nhds (F.supportSpaceTimeInclusion x) r hr hb, ?_⟩
      rw [F.supportSpaceTimeInclusion_preimage_parabolicBall]
      exact hsub
    · refine mem_comap.mpr ⟨{F.supportSpaceTimeInclusion x},
        F.singleton_mem_nhds_of_not_leftAccumulation (F.supportSpaceTimeInclusion x) ht, ?_⟩
      intro y hy
      have hyx := F.supportSpaceTimeInclusion_injective (mem_singleton_iff.mp hy)
      subst y
      exact mem_of_mem_nhds hU
  · exact map_le_iff_le_comap.mp F.continuous_supportSpaceTimeInclusion.continuousAt

/-- The image consists of precisely the original points lying in their actual
intrinsic slice supports. -/
theorem range_supportSpaceTimeInclusion :
    range F.supportSpaceTimeInclusion = {x : F.SpaceTime | x.point ∈ F.sliceSupport x.time} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact y.point.property
  · intro hx
    exact ⟨⟨x.time, ⟨x.point, hx⟩⟩, rfl⟩

end Bamler.MetricFlow
