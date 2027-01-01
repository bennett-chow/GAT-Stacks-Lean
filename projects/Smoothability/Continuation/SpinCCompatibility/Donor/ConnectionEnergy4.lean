import Continuation.SpinCCompatibility.Donor.NativeConnection4
import Continuation.SpinCCompatibility.Donor.MetricCoframe4

/-! Exact donor coframe-independent covariant energy definition and algebra. -/

noncomputable section

open scoped BigOperators RealInnerProductSpace

namespace OrthonormalBasis

variable {E F ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommMonoid F] [Module ℝ F] [Fintype ι] [Fintype κ]

theorem sum_bilinear_diag_eq (e : OrthonormalBasis ι ℝ E)
    (f : OrthonormalBasis κ ℝ E) (B : E →ₗ[ℝ] E →ₗ[ℝ] F) :
    (∑ i, B (e i) (e i)) = ∑ j, B (f j) (f j) := by
  classical
  have h_expand (v : E) :
      B v v = ∑ j, ∑ l, (⟪f j, v⟫ * ⟪f l, v⟫) • B (f j) (f l) := by
    conv_lhs => rw [← f.sum_repr' v]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  have h_coeff (j l : κ) :
      (∑ i, ⟪f j, e i⟫ * ⟪f l, e i⟫) = if j = l then 1 else 0 := by
    calc
      _ = ∑ i, ⟪f j, e i⟫ * ⟪e i, f l⟫ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [real_inner_comm (f l) (e i)]
      _ = ⟪f j, f l⟫ := e.sum_inner_mul_inner _ _
      _ = _ := orthonormal_iff_ite.mp f.orthonormal j l
  conv_lhs => simp only [h_expand]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, h_coeff]
  simp

end OrthonormalBasis

end

namespace IndexTheory.Index
noncomputable section
open Bundle
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
open DifferentialGeometry
/-- A pointwise metric coframe exists without any global parallelizability
assumption; smooth local extensions are provided below. -/
def defaultMetricTangentCoframe (g : SmoothRiemannianMetric I M) (x : M) :
    MetricTangentCoframe g x := by
  letI : ∀ x : M, NormedAddCommGroup (TangentSpace I x) := metricTangentNormedAddCommGroup g
  letI : ∀ x : M, InnerProductSpace ℝ (TangentSpace I x) := metricTangentInnerProductSpace g
  exact (stdOrthonormalBasis ℝ (TangentSpace I x)).repr.trans (stdOrthonormalBasis ℝ E).repr.symm

end
end IndexTheory.Index

namespace IndexTheory.Index.Spin4.ConnectionEnergy4
noncomputable section
open Bundle
open scoped Manifold ContDiff
open DifferentialGeometry
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, NormedSpace ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  (D : CovariantDerivative I F V) (g : SmoothRiemannianMetric I M)
/-- The positive, unaveraged metric contraction of the two actual derivatives. -/
def covariantEnergy (s t : ∀ y, V y) (x : M) : ℂ :=
  ∑ a : Fin 4, inner ℂ
    (D s x (((defaultMetricTangentCoframe g x).toContinuousLinearEquiv g).symm
      (EuclideanSpace.single a 1)))
    (D t x (((defaultMetricTangentCoframe g x).toContinuousLinearEquiv g).symm
      (EuclideanSpace.single a 1)))

omit [InnerProductSpace ℂ F] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] in
theorem covariantEnergy_coframe (s t : ∀ y, V y) (x : M) (p : MetricTangentCoframe g x) :
    covariantEnergy D g s t x = ∑ a : Fin 4, inner ℂ
      (D s x ((p.toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)))
      (D t x ((p.toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1))) := by
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
  let B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℂ :=
    LinearMap.mk₂ ℝ (fun X Y => inner ℂ (D s x X) (D t x Y))
      (by intros; simp only [map_add, inner_add_left])
      (by intros; simp only [map_smul, inner_smul_left_eq_smul])
      (by intros; simp only [map_add, inner_add_right])
      (by intros; simp only [map_smul, inner_smul_right_eq_smul])
  have h := ((EuclideanSpace.basisFun (Fin 4) ℝ).map
      (defaultMetricTangentCoframe g x).symm).sum_bilinear_diag_eq
    ((EuclideanSpace.basisFun (Fin 4) ℝ).map p.symm) B
  have hd (v : E4) : (defaultMetricTangentCoframe g x).symm v =
      ((defaultMetricTangentCoframe g x).toContinuousLinearEquiv g).symm v := rfl
  have hp (v : E4) : p.symm v = (p.toContinuousLinearEquiv g).symm v := rfl
  simpa only [covariantEnergy, B, OrthonormalBasis.map_apply, hd, hp,
    EuclideanSpace.basisFun_apply, LinearMap.mk₂_apply] using h

end
end IndexTheory.Index.Spin4.ConnectionEnergy4
