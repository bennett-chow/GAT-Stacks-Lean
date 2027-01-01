import Continuation.SignatureSecondOrderGreen.Divergence
import Continuation.SignatureScalarProduct.Scalar

/-! Pointwise value and gradient control for scalar pairings of genuine covariant tensors. -/
noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

private theorem gradient_sq (g : SmoothRiemannianMetric I M) (f : M → ℝ) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) :
    g.inner x (gradientFun g f x) (gradientFun g f x) =
      ∑ i, (mvfderiv I f x (b i)) ^ 2 := by
  let v := gradientFun g f x
  have hrepr (i : ι) : b.repr v i = mvfderiv I f x (b i) := by
    have h := congrArg ((g.inner x).flip (b i)) (b.sum_repr v)
    simpa only [_root_.map_sum, _root_.map_smul, ContinuousLinearMap.flip_apply, hb,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, v, inner_gradientFun] using h
  have h := congrArg (g.inner x v) (b.sum_repr v)
  simpa only [_root_.map_sum, _root_.map_smul, hrepr, smul_eq_mul, v, inner_gradientFun,
    pow_two] using h.symm

private theorem cov_energy [T2Space M] (g : SmoothRiemannianMetric I M) {k : ℕ}
    (A : Tensor0SField ∞ k (I := I) (M := M)) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) :
    (∑ i, normSq0S g x k ((LeviCivita g).multilinear k (fun y => A y) x (b i))) =
      normSq0S g x (k + 1) (metricNabla0S g A x) := by
  have he := inner0S_eq_sum_curryLeft_orthonormal g x k b hb
    (metricNabla0S g A x) (metricNabla0S g A x)
  have ha := totalNabla0S_curryLeft_eq_multilinear k (LeviCivita g) A
    (totalNabla0S_regularity k (metricCov g) (metricCov_smooth g) A) x
  erw [ha] at he
  exact he.symm

/-- Pointwise product estimate for the intrinsic gradient of an ordered tensor pairing. -/
theorem gradientFun_inner0S_sq_le [T2Space M] (g : SmoothRiemannianMetric I M) {k : ℕ}
    (A B : Tensor0SField ∞ k (I := I) (M := M)) (x : M) :
    let f := fun y => inner0S g y k (A y) (B y)
    g.inner x (gradientFun g f x) (gradientFun g f x) ≤
      2 * (normSq0S g x k (B x) * normSq0S g x (k + 1) (metricNabla0S g A x) +
        normSq0S g x k (A x) * normSq0S g x (k + 1) (metricNabla0S g B x)) := by
  classical
  let b := smoothOrthoFrameBasis g x
  have hb (i j : Fin (Module.finrank ℝ E)) :
      g.inner x (b i) (b j) = if i = j then 1 else 0 := by
    let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    simpa only [b, smoothOrthoFrameBasis_apply] using smoothOrthoFrame_orthonormal_at_center g x i j
  dsimp only
  rw [gradient_sq g _ x b hb, ← cov_energy g A x b hb, ← cov_energy g B x b hb,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let a := (LeviCivita g).multilinear k (fun y => A y) x (b i)
  let d := (LeviCivita g).multilinear k (fun y => B y) x (b i)
  rw [mvfderiv_inner0S (LeviCivita g) g (leviCivitaConnectionOfMetric_isMetricCompatible g)]
  have hA := inner0S_sq_le_mul g x k a (B x)
  have hB := inner0S_sq_le_mul g x k (A x) d
  nlinarith only [hA, hB, sq_nonneg (inner0S g x k a (B x) - inner0S g x k (A x) d)]

end DifferentialGeometry.Tensor0SBundle
