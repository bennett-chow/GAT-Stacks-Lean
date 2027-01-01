import Continuation.SignatureOriginalCurvature.SectionGerms
import Continuation.DiracNativeRadialGauge.CurvatureComparison

/-! The original raw curvature on local tangent germs equals the original intrinsic operator. -/

noncomputable section
namespace DifferentialGeometry
open Bundle Geometry.Curvature Geometry.Curvature.CovariantDerivative
open scoped Manifold ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]

theorem connectionRiemannCurvatureField_tangentConst_eq_riemannOp
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [_root_.CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov ∞)
    (x : M) (X Y Z : TangentSpace I x) :
    connectionRiemannCurvatureField cov (CovariantDerivative.tangentConstAt (I := I) x X)
        (CovariantDerivative.tangentConstAt (I := I) x Y)
        (CovariantDerivative.tangentConstAt (I := I) x Z) x
      = riemannOp cov x X Y Z := by
  obtain ⟨Xc, hXc, hXcx⟩ :=
    exists_contMDiffSection_eventuallyEq_tangentConstAt (I := I) x X
  obtain ⟨Yc, hYc, hYcx⟩ :=
    exists_contMDiffSection_eventuallyEq_tangentConstAt (I := I) x Y
  obtain ⟨Zc, hZc, hZcx⟩ :=
    exists_contMDiffSection_eventuallyEq_tangentConstAt (I := I) x Z
  rw [connectionRiemannCurvatureField_eq_smooth_of_eventuallyEq_tangentConst
      (I := I) cov hcov X Y Z Xc Yc Zc hXc hYc hZc]
  have hsec :
      connectionRiemannCurvatureField cov
          (fun p : M => Xc p) (fun p : M => Yc p) (fun p : M => Zc p) x
        = riemannSec cov (fun p : M => Xc p) (fun p : M => Yc p)
            (fun p : M => Zc p) x := rfl
  rw [hsec, ← riemannOp_apply_smooth (cov := cov) Xc.contMDiff Yc.contMDiff Zc.contMDiff,
    hXcx, hYcx, hZcx]


end DifferentialGeometry
