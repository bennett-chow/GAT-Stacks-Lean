import Continuation.SignatureMetricTraceDerivative.GramTrace
import Continuation.SignatureTensorMetrics.TensorMetric

/-! Original tensor metric contraction in an arbitrary nondegenerate frame. -/
noncomputable section
open Bundle
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The original ordered tensor inner product contracts against the inverse Gram matrix
of any nondegenerate frame, in every tensor degree including zero. -/
theorem inner0S_eq_sum_gramInverse
    (g : SmoothRiemannianMetric I M) (x : M) (V : ι → TangentSpace I x)
    (hcard : Fintype.card ι = Module.finrank ℝ E)
    (hdet : Matrix.det (fun i j => g.inner x (V i) (V j)) ≠ 0)
    (s : ℕ) (A B : Tensor0SSpace s I x) :
    inner0S g x s A B =
      ∑ u : Fin s → ι, ∑ v : Fin s → ι,
        (∏ a : Fin s, (@Inv.inv (Matrix ι ι ℝ) Matrix.inv
          (fun i j => g.inner x (V i) (V j))) (u a) (v a)) *
          A (fun a => V (u a)) * B (fun a => V (v a)) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let G : Matrix ι ι ℝ := fun i j => g.inner x (V i) (V j)
  have hlin : LinearIndependent ℝ V := Matrix.linearIndependent_of_det_gram_ne_zero hdet
  let b : Module.Basis ι ℝ (TangentSpace I x) :=
    basisOfLinearIndependentOfCardEqFinrank' V hlin hcard
  have hb (i : ι) : b i = V i := by
    exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' V hlin hcard) i
  have hinv : MetricInverseInBasis g x b (fun i j => G⁻¹ i j) := by
    intro i j
    have hl := congrFun (congrFun (Matrix.nonsing_inv_mul G
      (isUnit_iff_ne_zero.mpr hdet)) i) j
    have hr := congrFun (congrFun (Matrix.mul_nonsing_inv G
      (isUnit_iff_ne_zero.mpr hdet)) i) j
    simp only [Matrix.mul_apply, Matrix.one_apply] at hl hr
    constructor
    · simpa only [hb, G] using hl
    · simpa only [hb, G] using hr
  simpa only [coordInner0S, tensor0SComponent, hb, G] using
    inner0S_eq_coord g x s b _ hinv A B

end DifferentialGeometry.Tensor0SBundle
