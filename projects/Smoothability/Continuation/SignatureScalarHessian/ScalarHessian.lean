import Continuation.SignatureScalarHessian.CotangentConnection

/-! The original scalar Hessian defined by the original cotangent connection. -/
noncomputable section

open Bundle Manifold Set FiberBundle
open scoped Manifold Topology ContDiff


namespace DifferentialGeometry
namespace Geometry
namespace Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure

def abstractHessian
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) :
    Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  fun x => (cotangentCov (LeviCivita (I := I) g)).toFun (mvfderiv (I := I) f) x

@[simp] lemma abstractHessian_apply
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) (x : M) (v w : TangentSpace I x) :
    abstractHessian (I := I) g f x v w =
      ((cotangentCov (LeviCivita (I := I) g)).toFun
        (mvfderiv (I := I) f) x v) w := rfl


end Connection
end Geometry
end DifferentialGeometry
