/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.TangentSmoothSlice
import DifferentialGeometry.Geometry.Metric.DistancePullback
import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype

/-! The full open subtype realizes the very same metric slice, with the
literal restricted metric and the actual subtype projection. -/
noncomputable section
open Bundle Manifold Set TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [MetricSpace X]
namespace RiemannianSliceRealization

/-- The actual smooth equivalence from the full open subtype to the model. -/
def topOpenDiffeomorph (R : RiemannianSliceRealization (I := I) X) :
    (⊤ : Opens R.model.M) ≃ₘ⟮I,I⟯ R.model.M where
  toEquiv := {
    toFun := Subtype.val
    invFun := fun x => ⟨x,mem_univ x⟩
    left_inv := fun x => Subtype.ext rfl
    right_inv := fun _ => rfl }
  contMDiff_toFun := contMDiff_subtype_val
  contMDiff_invFun := by
    apply (ContMDiff.subtypeVal_comp_iff (⊤ : Opens R.model.M) _).mp
    exact contMDiff_id

/-- The same slice on the full open model, with literal restricted metric. -/
def topOpenRealization (R : RiemannianSliceRealization (I := I) X) :
    RiemannianSliceRealization (I := I) X := by
  let A : Opens R.model.M := ⊤
  let e := R.topOpenDiffeomorph
  let _ : SigmaCompactSpace A := e.toHomeomorph.isClosedEmbedding.sigmaCompactSpace
  let _ : IsManifold I 1 R.model.M := IsManifold.of_le (n := ∞) (by decide)
  let _ : SecondCountableTopology H := I.secondCountableTopology
  let _ : SecondCountableTopology R.model.M :=
    ChartedSpace.secondCountable_of_sigmaCompact H R.model.M
  let P : PointedRiemannianManifold I := {
    M := A
    basepoint := ⟨R.model.basepoint,mem_univ _⟩
    metric := R.model.metric.restrictOpen A }
  have hmetric : Diffeomorph.pullbackMetricCross R.model.metric e = P.metric := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [Diffeomorph.pullbackMetricCross_inner,SmoothRiemannianMetric.restrictOpen_inner]
    change R.model.metric.inner x.val
      (mfderiv I I (Subtype.val : A → R.model.M) x v)
      (mfderiv I I (Subtype.val : A → R.model.M) x w) = R.model.metric.inner x.val v w
    rw [mfderiv_subtype_val_apply,mfderiv_subtype_val_apply]
  exact {
    model := P
    identify := e.toEquiv.trans R.identify
    edist_eq := fun x y => by
      rw [Equiv.trans_apply,Equiv.trans_apply,R.edist_eq]
      exact (hmetric ▸ edistOf_pullbackMetricCross R.model.metric e x y).symm }

omit [CompleteSpace E] [I.Boundaryless] in
@[simp] theorem topOpenRealization_identify (R : RiemannianSliceRealization (I := I) X)
    (x : (⊤ : Opens R.model.M)) : R.topOpenRealization.identify x = R.identify x.val := rfl
end RiemannianSliceRealization
end RicciFlow.VolumeDichotomy
