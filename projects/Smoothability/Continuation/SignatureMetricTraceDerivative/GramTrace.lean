import Continuation.SignatureMetricTraceDerivative.MetricCompatibility
import Continuation.SignatureMetricTraceDerivative.MatrixDerivative

/-! The original trace in an arbitrary frame and the first derivative of its Gram matrix. -/
noncomputable section
open Bundle DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Tensor.RSTensor
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem metricTracePair0SAt_eq_sum_gramInverse
    (g : SmoothRiemannianMetric I M) (x : M) (V : ι → TangentSpace I x)
    (hcard : Fintype.card ι = Module.finrank ℝ E)
    (hdet : Matrix.det (fun i j => g.inner x (V i) (V j)) ≠ 0)
    (T : Tensor0SSpace 2 I x) :
    metricTracePair0SAt g T =
      ∑ i, ∑ j, (@Inv.inv (Matrix ι ι ℝ) Matrix.inv (fun i j => g.inner x (V i) (V j))) i j *
        T (Geometry.Curvature.vec2 (V i) (V j)) := by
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
  simpa only [hb, G] using metricTracePair0SAt_eq_sum_basis g b _ hinv T

omit [Fintype ι] [DecidableEq ι] [FiniteDimensional ℝ E] in
theorem hasMFDerivAt_metricGram_zero
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : SmoothRiemannianMetric I M)
    (hmc : Geometry.Connection.IsMetricCompatible cov g)
    (V : ι → ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (x : M) (hcov : ∀ i, cov (fun y => V i y) x = 0) (i j : ι) :
    HasMFDerivAt I 𝓘(ℝ) (fun y => g.inner y (V i y) (V j y)) x 0 := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hd : MDifferentiableAt I 𝓘(ℝ) (fun y => g.inner y (V i y) (V j y)) x :=
    MDifferentiableAt.inner_bundle (IB := I) (F := E)
      (E := fun y : M => TangentSpace I y) (V i).mdifferentiableAt
      (V j).mdifferentiableAt
  have hm : mfderiv I 𝓘(ℝ) (fun y => g.inner y (V i y) (V j y)) x = 0 := by
    ext X
    rw [hmc (V i).mdifferentiableAt (V j).mdifferentiableAt (Set.mem_univ x) X]
    simp only [hcov, _root_.zero_apply, map_zero, zero_add]
    rfl
  simpa only [hm] using hd.hasMFDerivAt

omit [FiniteDimensional ℝ E] in
theorem det_metricGram_basis_ne_zero (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) :
    Matrix.det (fun i j => g.inner x (b i) (b j)) ≠ 0 := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  exact Matrix.det_gram_ne_zero_iff_linearIndependent.mpr b.linearIndependent

omit [FiniteDimensional ℝ E] in
theorem metricInverseInBasis_eq_gramInverse (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (gInv : ι → ι → ℝ)
    (hinv : MetricInverseInBasis g x b gInv) (i j : ι) :
    gInv i j = (@Inv.inv (Matrix ι ι ℝ) Matrix.inv
      (fun k l => g.inner x (b k) (b l))) i j := by
  let G : Matrix ι ι ℝ := fun k l => g.inner x (b k) (b l)
  let N : Matrix ι ι ℝ := gInv
  have hNG : N * G = 1 := by
    ext k l
    exact (hinv k l).1
  exact (congrFun (congrFun (Matrix.inv_eq_left_inv hNG) i) j).symm

end DifferentialGeometry.Tensor.RSTensor
