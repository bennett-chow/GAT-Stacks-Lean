import Continuation.SignatureScalarHessian.Comparison
import Continuation.SignatureScalarHessian.TrivialAlong

/-! The original scalar Hessian and the second derivative along an arbitrary C2 curve. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- The acceleration term is retained for every C2 curve, without a geodesic assumption. -/
theorem iteratedDeriv_two_eq_abstractHessian_add
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {γ : ℝ → M} {t : ℝ}
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f (γ t))
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t) :
    let velocity := fun s => mfderiv 𝓘(ℝ, ℝ) I γ s
      ((NormedSpace.fromTangentSpace s).symm 1)
    iteratedDeriv 2 (f ∘ γ) t =
      abstractHessian g f (γ t) (velocity t) (velocity t) +
        mvfderiv I f (γ t) ((LeviCivita g).derivAlongWithin γ velocity univ t) := by
  have hσ : ContMDiffAt I (I.prod 𝓘(ℝ, ℝ)) 2 (T% f) (γ t) :=
    (contMDiffAt_section (F := ℝ) (E := Bundle.Trivial M ℝ) (γ t)).mpr hf
  have h := (CovariantDerivative.trivial I M ℝ).derivAlongWithin_twice_section
    (inferInstance : CovariantDerivative.ContMDiffCovariantDerivative
      (CovariantDerivative.trivial I M ℝ) ∞) (LeviCivita g) hγ hσ
  dsimp only at h ⊢
  rw [CovariantDerivative.derivAlongWithin_trivial,
    CovariantDerivative.hessian_trivial_eq_cotangentCov _ hf] at h
  simp only [CovariantDerivative.derivAlongWithin_trivial, derivWithin_univ,
    CovariantDerivative.trivial_apply] at h
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact h

end DifferentialGeometry.Geometry.Connection
