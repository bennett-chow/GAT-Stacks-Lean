import Continuation.SignatureRoughLaplacian.All
import Continuation.SignatureAlternatingSections.Sections

/-! Consumers check actual original producers without trace regularity assumptions. -/
noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor.RSTensor
open scoped Manifold ContDiff BigOperators
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

example (g : SmoothRiemannianMetric I M) (x : M) :
    metricTraceFirstTwo0STensor (s := 0) g (metricTensor0S g x) Fin.elim0 =
      (Module.finrank ℝ E : ℝ) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp b.orthonormal
  rw [metricTraceFirstTwo0STensor_apply_orthonormal g x _ b.toBasis hb]
  change (∑ i, g.inner x (b i) (b i)) = _
  simp only [hb, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  rfl

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x


example (g : SmoothRiemannianMetric I M) {s : ℕ}
    (A : Tensor0SField ∞ s (I := I) (M := M)) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel s ℝ E)) ∞
      (fun x => TotalSpace.mk' (Tensor0SModel s ℝ E) x (roughLap0SField g A x)) :=
  (roughLap0SField g A).contMDiff

example (g : SmoothRiemannianMetric I M) {s : ℕ}
    (A B : Tensor0SField ∞ s (I := I) (M := M)) :
    roughLap0SField g (A - B) = roughLap0SField g A - roughLap0SField g B := by
  rw [roughLap0SField, metricNabla0S_sub, covDiv0SField_sub]
  rfl

example (g : SmoothRiemannianMetric I M) (x : M)
    (α : DifferentialForm I M 2)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (u v : TangentSpace I x) :
    roughLap0SField g (AlternatingSection.toMultilinearSection α) x ![u, v] =
      ∑ i, metricNabla0S g (metricNabla0S g
        (AlternatingSection.toMultilinearSection α)) x
        (Fin.cons (b i) (Fin.cons (b i) ![u, v])) :=
  roughLap0SField_apply_orthonormal g x _ b hb _

example (g : SmoothRiemannianMetric I M) (x : M)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) :
    roughLap0SField g (Tensor0SField.fromScalarField ∞ f hf) x Fin.elim0 =
      ∑ i, metricNabla0S g (metricNabla0S g
        (Tensor0SField.fromScalarField ∞ f hf)) x
        (Fin.cons (b i) (Fin.cons (b i) Fin.elim0)) :=
  roughLap0SField_apply_orthonormal g x _ b hb _
