import IndexTheory.Geometry.HodgeLaplacian
import IndexTheory.Connection.MetricCodifferentialCovariant
import IndexTheory.Connection.ExteriorDerivativeCovariantDerivative
import IndexTheory.Connection.MetricCovariantCommutator
import IndexTheory.Connection.CurvatureTensorActionAgreement
import IndexTheory.Geometry.FormCurvatureTrace

/-! # The all-degree covariant Weitzenböck identity -/
noncomputable section
set_option autoImplicit false
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff BigOperators
namespace IndexTheory
/-- The two alternating second-derivative sums combine into the rough trace
and contracted covariant commutators. -/
private theorem hodge_covariant_sum {V ι : Type*} [Fintype ι] {k : ℕ}
    (A : V → V → (Fin (k + 1) → V) → ℝ) (b : ι → V) (v : Fin (k + 1) → V) :
    -(∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) *
      ∑ a, A (v i) (b a) (Fin.cons (b a) (i.removeNth v))) -
    (∑ a, ∑ j : Fin (k + 2), (-1 : ℝ) ^ (j : ℕ) *
      A (b a) ((Fin.cons (b a) v : Fin (k + 2) → V) j) (j.removeNth (Fin.cons (b a) v : Fin (k + 2) → V))) =
    -(∑ a, A (b a) (b a) v) +
      ∑ a, ∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) *
        (A (b a) (v i) (Fin.cons (b a) (i.removeNth v)) -
          A (v i) (b a) (Fin.cons (b a) (i.removeNth v))) := by
  have hremove (a : ι) (i : Fin (k + 1)) :
      i.succ.removeNth (Fin.cons (b a) v : Fin (k + 2) → V) = Fin.cons (b a) (i.removeNth v) := by
    exact Fin.cons_comp_succ_succAbove (b a) v i
  have hsum (a : ι) :
      (∑ j : Fin (k + 2), (-1 : ℝ) ^ (j : ℕ) *
        A (b a) ((Fin.cons (b a) v : Fin (k + 2) → V) j) (j.removeNth (Fin.cons (b a) v : Fin (k + 2) → V))) =
      A (b a) (b a) v - ∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) *
        A (b a) (v i) (Fin.cons (b a) (i.removeNth v)) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Fin.cons_zero, Fin.removeNth_zero, Fin.tail_cons,
      one_mul, Fin.val_succ, pow_succ, Fin.cons_succ, hremove, mul_neg_one,
      neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
  simp_rw [hsum, Finset.sum_sub_distrib, Finset.mul_sum, mul_sub]
  simp_rw [Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun (i : Fin (k + 1)) (a : ι) => (-1 : ℝ) ^ (i : ℕ) *
    A (v i) (b a) (Fin.cons (b a) (i.removeNth v)))]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The Hodge Laplacian on a positive-degree form is the negative rough
trace plus its contracted covariant commutators. -/
private theorem metricHodgeLaplacian_succ_covariant_expansion [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) (k : ℕ)
    (α : DifferentialForm I M (k + 1)) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (v : Fin (k + 1) → TangentSpace I x) :
    metricHodgeLaplacian g (k + 1) α x v =
      let A := metricNabla0S g (metricNabla0S g
        (AlternatingSection.toMultilinearSection (IB := I) (F := E)
          (E := (TangentSpace I : M → Type _)) α));
      -(∑ a, A x (Fin.cons (b a) (Fin.cons (b a) v))) +
        ∑ a, ∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) *
          (A x (Fin.cons (b a) (Fin.cons (v i) (Fin.cons (b a) (i.removeNth v)))) -
           A x (Fin.cons (v i) (Fin.cons (b a) (Fin.cons (b a) (i.removeNth v))))) := by
  rw [metricHodgeLaplacian_succ_apply]
  change DifferentialForm.exteriorDerivative (metricCodifferential g k α) x v +
    metricCodifferential g (k + 1) (DifferentialForm.exteriorDerivative α) x v = _
  rw [DifferentialForm.exteriorDerivative_eq_leviCivita g,
    metricCodifferential_apply_orthonormal g (k + 1) _ x b hON]
  simp_rw [metricCodifferential_covariantDerivative_apply_orthonormal g k α x b hON,
    DifferentialForm.exteriorDerivative_covariantDerivative g α]
  simp only [mul_neg, Finset.sum_neg_distrib, ← sub_eq_add_neg]
  exact hodge_covariant_sum
    (fun X Y w => metricNabla0S g (metricNabla0S g
      (AlternatingSection.toMultilinearSection α)) x (Fin.cons X (Fin.cons Y w))) b v


/-- The scalar Hodge Laplacian is negative contraction of the second covariant
 derivative, with no negative-degree form space introduced. -/
private theorem metricHodgeLaplacian_zero_covariant_expansion [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 0) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (v : Fin 0 → TangentSpace I x) :
    metricHodgeLaplacian g 0 α x v =
      -∑ a, metricNabla0S g (metricNabla0S g
        (AlternatingSection.toMultilinearSection (IB := I) (F := E)
          (E := (TangentSpace I : M → Type _)) α)) x
        (Fin.cons (b a) (Fin.cons (b a) v)) := by
  rw [metricHodgeLaplacian_zero_apply, metricCodifferential_apply_orthonormal g 0 _ x b hON]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [DifferentialForm.exteriorDerivative_covariantDerivative g α]
  erw [Fin.sum_univ_one]
  change (1 : ℝ) * _ = _
  exact one_mul _

/-- The all-degree rough Laplacian is the orthonormal trace of the actual
 second covariant derivative. -/
private theorem roughLap0SField_apply_orthonormal {k : ℕ}
    (g : SmoothRiemannianMetric I M)
    (T : Tensor0SField (I := I) (M := M) (n := ∞) k) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (v : Fin k → TangentSpace I x) :
    roughLap0SField g T x v =
      ∑ a, metricNabla0S g (metricNabla0S g T) x (Fin.cons (b a) (Fin.cons (b a) v)) := by
  change metricTraceFirstTwoField g (metricNabla0S g (metricNabla0S g T)) x v = _
  exact metricTraceFirstTwoField_apply_orthonormal g x _ b hON v

/-- The all-degree Weitzenböck formula, before packaging its actual smooth
curvature coefficient field. The rough term has the nonnegative sign `-roughLap`. -/
theorem metricHodgeLaplacian_succ_eq_neg_rough_add_curvature [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) (k : ℕ)
    (α : DifferentialForm I M (k + 1)) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (v : Fin (k + 1) → TangentSpace I x) :
    metricHodgeLaplacian g (k + 1) α x v =
      -roughLap0SField g
        (AlternatingSection.toMultilinearSection (IB := I) (F := E)
          (E := (TangentSpace I : M → Type _)) α) x v +
      ∑ a, ∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) *
        curvatureAction0SAt (metricRm13 g) (α x).toContinuousMultilinearMap
          (b a) (v i) (Fin.cons (b a) (i.removeNth v)) := by
  rw [metricHodgeLaplacian_succ_covariant_expansion g k α x b hON]
  dsimp only
  erw [roughLap0SField_apply_orthonormal g _ x b hON]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  exact metricNabla0S_commutator g _ x (b a) (v i) (Fin.cons (b a) (i.removeNth v))

end IndexTheory


namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [BoundarylessManifold I M]

/-- The geometric Weitzenböck formula in every degree: the actual Hodge
Laplacian is the nonnegative rough Laplacian plus the actual smooth curvature
contraction. No orientation or global frame is required. -/
theorem metricHodgeLaplacian_toMultilinearSection
    (g : SmoothRiemannianMetric I M) (k : ℕ) (α : DifferentialForm I M k) :
    AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) (metricHodgeLaplacian g k α) =
      (-1 : ℝ) • roughLap0SField g (AlternatingSection.toMultilinearSection α) +
        metricCurvatureTraceSum g k (AlternatingSection.toMultilinearSection α) := by
  classical
  apply DFunLike.ext
  intro x
  apply tensor0SSpace_ext
  intro v
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  cases k with
  | zero =>
    change metricHodgeLaplacian g 0 α x v =
      (-1 : ℝ) * roughLap0SField g (AlternatingSection.toMultilinearSection α) x v + 0
    rw [neg_one_mul, add_zero, metricHodgeLaplacian_zero_covariant_expansion g α x b hb]
    erw [roughLap0SField_apply_orthonormal g _ x b hb]
  | succ k =>
    change metricHodgeLaplacian g (k + 1) α x v =
      (-1 : ℝ) * roughLap0SField g (AlternatingSection.toMultilinearSection α) x v +
        metricCurvatureTraceSum g (k + 1) (AlternatingSection.toMultilinearSection α) x v
    rw [neg_one_mul, metricHodgeLaplacian_succ_eq_neg_rough_add_curvature g k α x b hb]
    erw [metricCurvatureTraceSum_succ_apply_orthonormal g k _ x b hb]
    simp_rw [curvatureOperatorOnTensorFib_apply_eq_curvatureAction g, Finset.mul_sum]
    rw [Finset.sum_comm]
    rfl

end IndexTheory
