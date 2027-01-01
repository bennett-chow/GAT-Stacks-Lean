import Continuation.DeterminantCurvature.Donor.CurvatureValues
import Continuation.DeterminantCurvature.Donor.SuppliedCurvatureValue
import Continuation.DeterminantCurvature.Donor.SuppliedPerturbation

/-! # The original supplied-versus-constructed curvature comparison -/

noncomputable section
open Bundle DifferentialGeometry Set
open IndexTheory.Index IndexTheory.Index.Spin4
open IndexTheory.Index.Spin4.VariationWeitzenbock4
open IndexTheory.Index.DeterminantCurvatureVariation4
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProSuppliedConnectionConsumer

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : EuclideanSpace ℝ (Fin 4), ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  (A : SpinCConnectionForms4 C) (RA : SpinCFrameRegularity4 A g q)

variable [I.Boundaryless]

omit [I.Boundaryless] in
/-- Equality of actual intrinsic curvature values for the same line covariant operator. -/
theorem suppliedCurvatureValue_eq_constructed (x : M) (X Y : TangentSpace I x) :
    suppliedCurvatureValue g q A RA x X Y =
      curvatureValue g q hm hq (suppliedPerturbation g q hm hq A RA) x X Y := by
  let : A.determinantCovariantDerivative.ContMDiffCovariantDerivative ∞ :=
    determinantCovariantDerivative_contMDiff A g q RA
  have hcurv :
      riemannOp A.determinantCovariantDerivative x X Y
        (show C.determinantCore.Fiber x from (1 : ℂ)) =
      riemannOp
        (perturbedGeometricForms g q hm hq
          (suppliedPerturbation g q hm hq A RA)).determinantCovariantDerivative
        x X Y (show C.determinantCore.Fiber x from (1 : ℂ)) := by
    change riemannOpFun A.determinantCovariantDerivative x X Y
      (show C.determinantCore.Fiber x from (1 : ℂ)) = riemannOpFun
      (perturbedGeometricForms g q hm hq
        (suppliedPerturbation g q hm hq A RA)).determinantCovariantDerivative
      x X Y (show C.determinantCore.Fiber x from (1 : ℂ))
    rw [suppliedDeterminantCovariantDerivative_eq g q hm hq A RA]
  exact congrArg (fun z : C.determinantCore.Fiber x => (show ℂ from z)) hcurv

end IndexTheory.SpinCIndex.ProSuppliedConnectionConsumer
