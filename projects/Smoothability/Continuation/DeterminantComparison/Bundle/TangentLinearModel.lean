import Continuation.SpinCCompatibility.Donor.ConnectionForm4

/-! Original manifold/model/simplex pullback slices. Source-only stage, not compiled. -/

namespace DifferentialGeometry

open scoped Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

noncomputable def tangentLinearMapToModel
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    {x : M} {y : M'} (A : TangentSpace I x →L[𝕜] TangentSpace I' y) : E →L[𝕜] E' :=
  (tangentSpaceModelContinuousLinearEquiv (I := I') y).toContinuousLinearMap.comp
    (A.comp (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm.toContinuousLinearMap)

theorem tangentLinearMapToModel_apply
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    {x : M} {y : M'} (A : TangentSpace I x →L[𝕜] TangentSpace I' y) (v : E) :
    tangentLinearMapToModel A v =
      tangentSpaceModelContinuousLinearEquiv (I := I') y
        (A ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm v)) := by
  rfl

end DifferentialGeometry
