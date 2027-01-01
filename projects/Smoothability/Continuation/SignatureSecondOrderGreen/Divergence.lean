import Continuation.SignatureSecondOrderGreen.Contraction
import Continuation.SignatureSecondOrderGreen.CurrentDerivative
import Continuation.SignatureScalarProduct.Frame

/-! The divergence identity for the original rough Laplacian and tensor energy. -/
noncomputable section
open Bundle DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

omit [T2Space M] [FiniteDimensional ℝ E] in
private theorem trace_eq_sum_metric {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (L : TangentSpace I x →ₗ[ℝ] TangentSpace I x) :
    LinearMap.trace ℝ _ L = ∑ i, g.inner x (L (b i)) (b i) := by
  have hrepr (v : TangentSpace I x) (i : ι) : b.repr v i = g.inner x v (b i) := by
    have h := congrArg ((g.inner x).flip (b i)) (b.sum_repr v)
    simpa only [_root_.map_sum, _root_.map_smul, ContinuousLinearMap.flip_apply, hb,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] using h
  rw [LinearMap.trace_eq_matrix_trace ℝ b L]
  apply Fintype.sum_congr
  intro i
  rw [Matrix.diag_apply, L.toMatrix_apply, hrepr]

/-- The divergence of the original current is the rough-Laplacian pairing plus the
ordered derivative energy. This pointwise identity needs neither compactness nor a boundary rule. -/
theorem divergence_tensorDirichletCurrent (g : SmoothRiemannianMetric I M) {s : ℕ}
    (A B : Tensor0SField ∞ s (I := I) (M := M)) (x : M) :
    divergence (LeviCivita g) (fun y => tensorDirichletCurrent g A B y) x =
      inner0S g x s (roughLap0SField g A x) (B x) +
      inner0S g x (s + 1) (metricNabla0S g A x) (metricNabla0S g B x) := by
  classical
  let b := smoothOrthoFrameBasis g x
  have hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 := by
    intro i j
    let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    simpa only [b, smoothOrthoFrameBasis_apply] using smoothOrthoFrame_orthonormal_at_center g x i j
  rw [divergence, trace_eq_sum_metric g x b hb]
  have he (i : Fin (Module.finrank ℝ E)) :=
    inner_covariant_tensorDirichletCurrent g A B x (b i) (b i)
  simp only [ContinuousLinearMap.coe_coe]
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  have htrace : roughLap0SField g A x =
      metricTraceFirstTwo0STensor g (metricNabla0S g (metricNabla0S g A) x) := rfl
  rw [htrace, inner0S_metricTraceFirstTwo_eq_sum_orthonormal g x s b hb,
    inner0S_eq_sum_curryLeft_orthonormal g x s b hb]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    apply congrArg (fun T : Tensor0SSpace s I x => inner0S g x s T (B x))
    ext v
    exact (totalNabla0SFun_totalNabla0S_apply_eq_hessian s (LeviCivita g) A
      (totalNabla0S_regularity s (metricCov g) (metricCov_smooth g) A)
      x (b i) (b i) v).symm
  · apply Finset.sum_congr rfl
    intro i _
    have hA := totalNabla0S_curryLeft_eq_multilinear s (LeviCivita g) A
      (totalNabla0S_regularity s (metricCov g) (metricCov_smooth g) A) x
    have hB := totalNabla0S_curryLeft_eq_multilinear s (LeviCivita g) B
      (totalNabla0S_regularity s (metricCov g) (metricCov_smooth g) B) x
    erw [hA, hB]

end DifferentialGeometry.Tensor0SBundle
