/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalTangentSequence
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalSupport

/-! # The entire physical slice of a nested tangent sequence

A metric-flow pair has full intrinsic support at every time, because its
distinguished conjugate probability has full support. Thus the second
support restriction loses no spatial point. Full support of the actual
closed source proves the same for the first restriction.
-/
noncomputable section
open Set MeasureTheory Bamler Function
open scoped ENNReal NNReal
universe u

namespace Bamler.MetricFlowPair

/-- Every actual slice of a metric-flow pair has full intrinsic support. -/
private theorem full_intrinsic_slice_support {I : Set ℝ} (P : MetricFlowPair.{u} I) (s : P.times) :
    P.flow.sliceSupport s = univ := by
  by_cases hs : ∃ t : P.times, s < t
  · obtain ⟨t, hst⟩ := hs
    exact (P.conjugate.support_eq_sliceSupport P.flow s t hst).symm.trans (P.fullSupport s)
  · exact P.flow.sliceSupport_eq_univ_of_greatest s (fun t => le_of_not_gt fun h => hs ⟨t,h⟩)

end Bamler.MetricFlowPair

namespace Bamler.MetricFlow
variable {I : Set ℝ} (F : MetricFlow.{u} I) (t : I) (p : F.Slice t) (l : ℝ≥0) [NeZero l]

/-- The spatial inclusion of the rescaled pointed past is onto whenever its
physical source slice has full intrinsic support. -/
theorem surjective_pointedPhysicalPoint (v : (F.rescaledPointedPair t p l).times)
    (h : F.sliceSupport (F.pointedPhysicalTime t p l v) = univ) :
    Surjective (F.pointedPhysicalPoint t p l v) := by
  intro x
  have hx : x ∈ F.sliceSupport (F.pointedPhysicalTime t p l v) := h.symm ▸ mem_univ _
  exact ⟨ScaledMetric.mk ⟨x,hx⟩,rfl⟩

end Bamler.MetricFlow

namespace BryantBlueprint.PhysicalTangentSequence
variable {S : ClosedFlowSource.{u}} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
attribute [local instance] scale_ne secondScale_ne

/-- No spatial point is lost by either support restriction of the double
rescaling. The target is the *whole* closed physical slice. -/
theorem surjective_nestedPhysicalPoint (R : PhysicalTangentSequence S Q) (n : ℕ)
    (v : (R.approximant n).times) :
    Surjective (S.flow.nestedPhysicalPoint (R.time n) (R.pole n) (R.scale n)
      ⟨R.secondTime, R.actual n⟩ (R.secondPole n) (R.secondScale n) v) := by
  let P := S.flow.rescaledPointedPair (R.time n) (R.pole n) (R.scale n)
  let s : P.times := ⟨R.secondTime, R.actual n⟩
  exact (S.flow.surjective_pointedPhysicalPoint _ _ _ _ (S.sliceSupport_eq_univ _)).comp
    (P.flow.surjective_pointedPhysicalPoint s (R.secondPole n) (R.secondScale n) v
      (Bamler.MetricFlowPair.full_intrinsic_slice_support P _))

/-- The whole physical time slice, with its product length dilation, is
isometric to the exact slice in the given weak convergence correspondence. -/
def physicalSliceIsometry (R : PhysicalTangentSequence S Q) (n : ℕ)
    (v : (R.approximant n).times) :
    (R.approximant n).flow.Slice v ≃ᵢ
      ScaledMetric (R.secondScale n * R.scale n) (S.flow.Slice (R.physicalSliceTime n v)) := by
  let proj := S.flow.nestedPhysicalPoint (R.time n) (R.pole n) (R.scale n)
    ⟨R.secondTime, R.actual n⟩ (R.secondPole n) (R.secondScale n) v
  let k (x : (R.approximant n).flow.Slice v) :
      ScaledMetric (R.secondScale n * R.scale n) (S.flow.Slice (R.physicalSliceTime n v)) :=
    ScaledMetric.mk (proj x)
  have hi : Isometry k := by
    intro x y
    change (↑(R.secondScale n * R.scale n) : ℝ≥0∞) * edist (proj x) (proj y) = _
    rw [ENNReal.coe_mul]
    exact (S.flow.nested_physical_edist _ _ _ _ _ _ v x y).symm
  have hs : Surjective k := by
    intro y
    obtain ⟨x,hx⟩ := R.surjective_nestedPhysicalPoint n v y.val
    exact ⟨x,congrArg ScaledMetric.mk hx⟩
  exact ⟨Equiv.ofBijective k ⟨hi.injective,hs⟩,hi⟩

end BryantBlueprint.PhysicalTangentSequence
