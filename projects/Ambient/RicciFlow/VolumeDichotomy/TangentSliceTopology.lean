/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.TangentSmoothSlice
import RicciFlow.VolumeDichotomy.LocalMetricIsometry

/-! Topological and measurable identifications associated with genuine
Riemannian slice realizations. They transport the actual native kernel
probabilities, rather than supplying separate comparison measures. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open scoped Bundle Manifold ContDiff Topology ENNReal
universe u uE uH
namespace RicciFlow.VolumeDichotomy
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
private local instance (P : PointedRiemannianManifold.{u, uE, uH} I) :
    MeasurableSpace P.M := borel P.M
private local instance (P : PointedRiemannianManifold.{u, uE, uH} I) : BorelSpace P.M := ⟨rfl⟩

namespace RiemannianSliceRealization
variable {X : Type u} [MetricSpace X] (R : RiemannianSliceRealization (I := I) X)

/-- Distance identification gives the actual manifold/slice homeomorphism. -/
def homeomorph : R.model.M ≃ₜ X := by
  let : Bundle.RiemannianBundle (fun x : R.model.M => TangentSpace I x) :=
    ⟨R.model.metric.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : R.model.M => TangentSpace I x) :=
    ⟨⟨R.model.metric.inner,R.model.metric.contMDiff.continuous,fun _ _ _ => rfl⟩⟩
  let : MetrizableSpace R.model.M := Manifold.metrizableSpace I R.model.M
  let : T3Space R.model.M := inferInstance
  let : EMetricSpace R.model.M := EMetricSpace.ofRiemannianMetric I R.model.M
  let e : R.model.M ≃ᵢ X := { R.identify with isometry_toFun := R.edist_eq }
  exact e.toHomeomorph

omit [CompleteSpace E] [I.Boundaryless] in
@[simp] theorem homeomorph_apply (x : R.model.M) : R.homeomorph x = R.identify x := rfl
omit [CompleteSpace E] [I.Boundaryless] in
@[simp] theorem homeomorph_symm_apply (x : X) : R.homeomorph.symm x = R.identify.symm x := rfl

/-- The actual Borel identification used to pull native probability kernels
onto the Riemannian source/limit manifolds. -/
def measurableEquiv [MeasurableSpace X] [BorelSpace X] : R.model.M ≃ᵐ X :=
  R.homeomorph.toMeasurableEquiv

omit [CompleteSpace E] [I.Boundaryless] in
/-- A native finite-distance intrinsic slice is connected; its genuine
Riemannian realization inherits connectedness. -/
theorem connectedSpace (hint : IsLengthSpace X) : ConnectedSpace R.model.M := by
  let : Nonempty X := ⟨R.identify R.model.basepoint⟩
  let : PathConnectedSpace X := {
    nonempty := inferInstance
    joined := fun x y => by
      obtain ⟨γ,-⟩ := hint.exists_eLength_lt (lt_top_iff_ne_top.mpr (edist_ne_top x y))
      exact ⟨γ⟩ }
  exact R.homeomorph.connectedSpace_iff.mpr inferInstance

end RiemannianSliceRealization
end RicciFlow.VolumeDichotomy
