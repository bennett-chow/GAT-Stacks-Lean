import IndexTheory.Integration.MetricVolumeForm
import DifferentialGeometry.Geometry.Connection.MetricTrace.CovariantDerivative
import DifferentialGeometry.Geometry.Curvature.Metric.Defs
import DifferentialGeometry.Tensor.Alternating.Section

/-! # Intrinsic volume–curvature contraction

The two metric traces contract the last two slots of the oriented volume
with the two output slots of the actual Levi–Civita curvature tensor.
-/

noncomputable section

open Bundle DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff BigOperators

namespace IndexTheory.AngularForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private def volumeCurvatureSlots : Equiv.Perm (Fin 8) where
  toFun := ![4, 5, 0, 2, 6, 7, 3, 1]
  invFun := ![2, 7, 3, 6, 0, 1, 4, 5]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- The smooth tensor `Σₖₗ vol(u,v,eₖ,eₗ) ⟨R(w,z)eₗ,eₖ⟩`.
Its definition uses metric traces, so it contains no choice of local frame. -/
def volumeCurvatureTensor (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) : Tensor0SField (I := I) (M := M) (n := ∞) 4 := by
  letI : Nontrivial E := Module.nontrivial_of_finrank_pos
    (by rw [o.dimension_eq]; norm_num)
  exact metricTraceFirstTwoField g (metricTraceFirstTwoField g
    (Tensor0SField.domDomCongr ∞ volumeCurvatureSlots
      (tensor0SFieldProduct ∞
        (⟨fun x => (metricVolumeForm g o x).toContinuousMultilinearMap,
          (metricVolumeForm g o).contMDiff.alternating_bundle_toMultilinear⟩) (metricRm04 g))))

omit [T2Space M] in
private theorem traceFirstTwo_apply_orthonormal {s : ℕ}
    (g : SmoothRiemannianMetric I M) (x : M)
    (A : Tensor0SField (I := I) (M := M) (n := ∞) (s + 2))
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (v : Fin s → TangentSpace I x) :
    metricTraceFirstTwoField g A x v =
      ∑ i, A x (Fin.cons (b i) (Fin.cons (b i) v)) := by
  rw [metricTraceFirstTwoField_apply, metricTraceFirstTwo0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis g b _ (metricInverseInBasis_of_orthonormal g b hb)]
  simp [metricTrace0S2InBasis, identityInvMetric, diagonalInvMetric]
  rfl

/-- Evaluation in any actual metric-orthonormal basis. -/
theorem volumeCurvatureTensor_apply_orthonormal
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (v : Fin 4 → TangentSpace I x) :
    volumeCurvatureTensor g o x v =
      ∑ j, ∑ i, metricVolumeFormAt g o x ![v 0, v 1, b i, b j] *
        metricRm04At g x (vec4 (v 2) (v 3) (b j) (b i)) := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (by rw [o.dimension_eq]; norm_num)
  rw [volumeCurvatureTensor, traceFirstTwo_apply_orthonormal g x _ b hb]
  apply Finset.sum_congr rfl
  intro j _
  rw [traceFirstTwo_apply_orthonormal g x _ b hb]
  apply Finset.sum_congr rfl
  intro i _
  rw [Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply]
  change Bundle.continuousMultilinearMap.productFun _ _ _ = _
  rw [Bundle.continuousMultilinearMap.product_fun_apply]
  congr 1
  · change metricVolumeForm g o x _ = _
    rw [metricVolumeForm_apply]
    congr 1
    funext k
    fin_cases k <;> rfl

/-- The two projection slots are alternating, with the actual curvature sign. -/
theorem volumeCurvatureTensor_skew_last
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (x : M)
    (u v w z : TangentSpace I x) :
    volumeCurvatureTensor g o x ![u, v, z, w] =
      -volumeCurvatureTensor g o x ![u, v, w, z] := by
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  rw [volumeCurvatureTensor_apply_orthonormal g o x b hb,
    volumeCurvatureTensor_apply_orthonormal g o x b hb]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change metricVolumeFormAt g o x ![u, v, b i, b j] *
    metricRm04At g x (vec4 z w (b j) (b i)) =
      -(metricVolumeFormAt g o x ![u, v, b i, b j] *
        metricRm04At g x (vec4 w z (b j) (b i)))
  have h := DifferentialGeometry.Geometry.Connection.rm04InputSkewAt_of_leviCivita_realizes
    g (metricRm04 g) (metricCurvatureSections g).rm04Realizes w z (b j) (b i)
  simp only [metricRm04_apply] at h
  rw [h, mul_neg]

/-- Reversing orientation reverses the volume–curvature tensor. -/
theorem volumeCurvatureTensor_opposite
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) :
    volumeCurvatureTensor g o.opposite = -volumeCurvatureTensor g o := by
  apply ContMDiffSection.ext
  intro x
  apply ContinuousMultilinearMap.ext
  intro v
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  change volumeCurvatureTensor g o.opposite x v = -(volumeCurvatureTensor g o x v)
  rw [volumeCurvatureTensor_apply_orthonormal g o.opposite x b hb,
    volumeCurvatureTensor_apply_orthonormal g o x b hb]
  simp only [metricVolumeFormAt_opposite, ContinuousAlternatingMap.neg_apply, neg_mul,
    Finset.sum_neg_distrib]

end IndexTheory.AngularForm
