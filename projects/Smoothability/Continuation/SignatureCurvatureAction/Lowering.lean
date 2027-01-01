import Continuation.SignatureCurvatureAction.CotangentContraction
import Continuation.SignatureCurvatureAction.CurvatureAction

/-! The original mixed/lowered curvature compatibility and all-rank contraction. -/

noncomputable section
open Bundle DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def Rm04LowersRm13At
    (g : SmoothRiemannianMetric I M) (x : M)
    (Rm13 : Tensor13At (I := I) (M := M) x)
    (Rm04 : Tensor04At (I := I) (M := M) x) : Prop :=
  forall X Y Z W : TangentSpace I x,
    Rm04 (vec4 X Y Z W) =
      Rm13 (dualToCotangent (I := I) ((tangentFlatLinear (I := I) g x) W))
        (vec3 X Y Z)

theorem riemannCurvature04At_lowers_riemannCurvatureAt
    (g : SmoothRiemannianMetric I M)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov ∞) (x : M) :
    Rm04LowersRm13At g x (CovariantDerivative.riemannCurvatureAt cov hcov x)
      (CovariantDerivative.riemannCurvature04At g cov hcov x) :=
  fun X Y Z W => CovariantDerivative.riemannCurvature04At_eq_lower_riemannCurvatureAt
    g cov hcov X Y Z W

theorem metricRm04_lowers_metricRm13 [T2Space M]
    (g : SmoothRiemannianMetric I M) (x : M) :
    Rm04LowersRm13At g x (metricRm13 g x) (metricRm04 g x) :=
  riemannCurvature04At_lowers_riemannCurvatureAt g (metricCov g) (metricCov_smooth g) x

variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx] {x : M}

theorem curvatureAction0SAt_eq_rm04 {s : ℕ}
    (g : SmoothRiemannianMetric I M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) g x basis gInv)
    (Rm13 : Tensor13Section (I := I) (M := M))
    (Rm04 : Tensor04At (I := I) (M := M) x)
    (hLower : Rm04LowersRm13At (I := I) g x (Rm13 x) Rm04)
    (S : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x)
    (X Y : TangentSpace I x) (slots : Fin s -> TangentSpace I x) :
    curvatureAction0SAt (I := I) Rm13 S X Y slots =
      -∑ q : Fin s, ∑ p : Idx,
        (∑ r : Idx, gInv p r * S (Function.update slots q (basis r))) *
          Rm04 (vec4 (I := I) X Y (slots q) (basis p)) := by
  unfold curvatureAction0SAt
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [rm13_oneForm_apply_eq_sum_inv_flat (I := I) g basis gInv hinv (Rm13 x)
    (oneFormAtSlot0S (I := I) S slots q) X Y (slots q)]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [oneFormAtSlot0S_apply]
  rw [(hLower X Y (slots q) (basis p)).symm]

end DifferentialGeometry.Geometry.Curvature
