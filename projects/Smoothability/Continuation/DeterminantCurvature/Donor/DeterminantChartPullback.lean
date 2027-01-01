import Continuation.DeterminantCurvature.Donor.ChartCovectors
import Continuation.DeterminantCurvature.Donor.DeterminantChartCurvature

/-! Selected original curvature producer. Exact source ranges/hashes:
work/determinant-curvature-port/ReferenceCurvature/source-provenance.json.
Main owns serial receiving compilation; proof adaptations preserve the original values. -/

noncomputable section
namespace IndexTheory.Index.Spin4.BundleWeitzenbock4.Helpers
open DifferentialGeometry Filter Set
open BundleSquareTransport4 DeterminantConnection4 DeterminantCurvature4
open scoped Manifold ContDiff Topology
section Comparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {ι : Type*} (C : SpinCCocycle4 I M ι)

/-- The actual determinant connection coefficient equals the explicit
one-form pullback at every point lying in the same determinant chart. -/
theorem determinantChartForm_inverseChart_eq (i : ι) (a : M) {z : E}
    (hzBase : (extChartAt I a).symm z ∈ C.baseSet i) :
    determinantChartForm C i (extChartAt I a).symm z =
      inverseChartPullback (determinantForm C i) a z := by
  ext X
  rw [determinantChartForm_apply C i (extChartAt I a).symm hzBase]
  rfl

variable [I.Boundaryless]

/-- The equality of the actual coefficient and explicit pullback holds on
the open original chart domain, so it can be used under ordinary derivatives. -/
theorem inverseChartPullback_determinantForm_eventuallyEq (i : ι) (a : M) {z : E}
    (hzDomain : z ∈ metricChartFrameDomain (I := I) a (C.baseSet i)) :
    inverseChartPullback (determinantForm C i) a =ᶠ[𝓝 z]
      determinantChartForm C i (extChartAt I a).symm := by
  filter_upwards [(isOpen_metricChartFrameDomain (I := I) a (C.isOpen_baseSet i)).mem_nhds hzDomain]
    with w hw
  exact (determinantChartForm_inverseChart_eq C i a hw.2).symm

/-- Full coefficient smoothness is inherited from the actual constructed
determinant connection through the proved neighborhood equality. -/
theorem contDiffAt_inverseChartPullback_determinantForm (i : ι) (a : M) {z : E}
    (hzDomain : z ∈ metricChartFrameDomain (I := I) a (C.baseSet i)) :
    ContDiffAt ℝ ∞ (inverseChartPullback (determinantForm C i) a) z := by
  have hf := (contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x := a)).contMDiffAt
    ((isOpen_extChartAt_target (I := I) a).mem_nhds hzDomain.1)
  exact (contDiffAt_determinantChartForm C i hf hzDomain.2).congr_of_eventuallyEq
    (inverseChartPullback_determinantForm_eventuallyEq C i a hzDomain)


end Comparison
end IndexTheory.Index.Spin4.BundleWeitzenbock4.Helpers
end
