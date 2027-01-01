import Continuation.SignatureTensorMetrics.OrthonormalCoordinates
import Continuation.SignatureCurvatureSections.MetricTensor
import Continuation.SignatureOriginalCurvature.CurvatureSlots

/-! The original metric trace pairing and its diagonal contraction formula. -/

noncomputable section
open Bundle DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Multilinear
open scoped BigOperators Manifold ContDiff
namespace DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

def metricTensor0S (g : SmoothRiemannianMetric I M) (x : M) :
    Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x :=
  (((continuousMultilinearCurryFin1 Real (TangentSpace I x) Real).symm.toContinuousLinearMap).comp
    (g.inner x)).uncurryLeft

@[simp]
theorem metricTensor0S_apply
    (g : SmoothRiemannianMetric I M) (x : M)
    (v : Fin 2 -> TangentSpace I x) :
    metricTensor0S (I := I) g x v = g.inner x (v 0) (v 1) := by
  unfold metricTensor0S
  change
    ((continuousMultilinearCurryFin1 Real (TangentSpace I x) Real).symm
      (g.inner x (v 0))) (fun i : Fin 1 => v i.succ) =
      g.inner x (v 0) (v 1)
  have htail : (fun i : Fin 1 => v i.succ) = fun _ : Fin 1 => v 1 := by
    funext i
    fin_cases i
    rfl
  rw [htail]
  rfl

def metricTracePair0SAt (g : SmoothRiemannianMetric I M)
    {x : M}
    (B : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x) :
    Real :=
  inner0S (I := I) g x 2 (metricTensor0S (I := I) g x) B

private theorem sum_fin_two_fun {Idx : Type*} [Fintype Idx]
    {α : Type*} [AddCommMonoid α]
    (F : (Fin 2 -> Idx) -> α) :
    (∑ I0 : Fin 2 -> Idx, F I0) =
      ∑ i : Idx, ∑ j : Idx, F (fun a : Fin 2 => if a = 0 then i else j) := by
  classical
  rw [Fintype.sum_equiv (finTwoArrowEquiv Idx) F
    (fun p : Idx × Idx => F (fun a : Fin 2 => if a = 0 then p.1 else p.2))]
  · rw [Fintype.sum_prod_type]
  · intro I0
    congr
    funext a
    fin_cases a <;> simp [finTwoArrowEquiv]

theorem metricTensor0S_eq_metricTensorField (g : SmoothRiemannianMetric I M) (x : M) :
    metricTensor0S g x = metricTensorField g x := by
  ext v
  simp only [metricTensor0S_apply, metricTensorField_apply]

theorem metricTracePair0SAt_eq_sum_orthonormalBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (x : M) (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (B : Tensor0SSpace 2 I x) :
    metricTracePair0SAt g B = ∑ i, B (Curvature.vec2 (b i) (b i)) := by
  classical
  rw [metricTracePair0SAt, inner0S_eq_sum_orthonormalBasis g x 2 b hb,
    sum_fin_two_fun]
  calc
    _ = ∑ i, B (fun _ => b i) := by simp [metricTensor0S_apply, hb]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      funext a
      fin_cases a <;> rfl

end DifferentialGeometry.Geometry.Operator
