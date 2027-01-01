/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameBilinearComparison
import RicciFlow.Geometry.Hodge.FrameWeightedOperator
/-!
# Actual weighted bilinear comparison for finite-output form families

Finite Cauchy--Schwarz sums the true operator errors without an output-cardinality
factor. The proved geometric scalar-weight identities make the squared operator
error scale by f ^ 2. Thus a common scalar weight retains a single zeroth-order
error factor in the comparison. These statements use no derivative of torsion
and do not assume D-parallelness, a PDE, or a bound on the correction.
-/
noncomputable section
open Bundle
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm ContinuousAlternatingMap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless] {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ]

omit [DecidableEq ι] in
private theorem error_nonneg (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {k : ℕ} (α : DifferentialForm I M (k + 1)) (x : M) :
    0 ≤ formOperatorErrorDensity g D X α x :=
  add_nonneg (normalizedMetric_inner_self_nonneg g _ x _)
    (normalizedMetric_inner_self_nonneg g _ x _)

omit [I.Boundaryless] [DecidableEq ι] in
private theorem prime_nonneg (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {k : ℕ} (α : DifferentialForm I M (k + 1)) (x : M) :
    0 ≤ primeFormDensity g D X α x :=
  add_nonneg (normalizedMetric_inner_self_nonneg g _ x _)
    (normalizedMetric_inner_self_nonneg g _ x _)

private theorem ordinary_nonneg (g : SmoothRiemannianMetric I M)
    {k : ℕ} (α : DifferentialForm I M (k + 1)) (x : M) :
    0 ≤ ordinaryFormPairingDensity g α α x :=
  add_nonneg (normalizedMetric_inner_self_nonneg g _ x _)
    (normalizedMetric_inner_self_nonneg g _ x _)

omit [DecidableEq ι] in
/-- The actual finite-output bilinear comparison has no output-cardinality factor. -/
theorem abs_sum_primeFormPairingDensity_sub_ordinary_le
    (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {k : ℕ} (α β : σ → DifferentialForm I M (k + 1)) (x : M) :
    |∑ a, (primeFormPairingDensity g D X (α a) (β a) x -
      ordinaryFormPairingDensity g (α a) (β a) x)| ≤
    Real.sqrt (∑ a, formOperatorErrorDensity g D X (α a) x) *
      Real.sqrt (∑ a, ordinaryFormPairingDensity g (β a) (β a) x) +
    Real.sqrt (∑ a, primeFormDensity g D X (α a) x) *
      Real.sqrt (∑ a, formOperatorErrorDensity g D X (β a) x) := by
  calc
    _ ≤ ∑ a, |primeFormPairingDensity g D X (α a) (β a) x -
        ordinaryFormPairingDensity g (α a) (β a) x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, (Real.sqrt (formOperatorErrorDensity g D X (α a) x) *
        Real.sqrt (ordinaryFormPairingDensity g (β a) (β a) x) +
      Real.sqrt (primeFormDensity g D X (α a) x) *
        Real.sqrt (formOperatorErrorDensity g D X (β a) x)) :=
      Finset.sum_le_sum fun a _ => abs_primeFormPairingDensity_sub_ordinary_le g D X (α a) (β a) x
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      exact add_le_add
        (Real.sum_sqrt_mul_sqrt_le Finset.univ (fun a => error_nonneg g D X (α a) x)
          (fun a => ordinary_nonneg g (β a) x))
        (Real.sum_sqrt_mul_sqrt_le Finset.univ (fun a => prime_nonneg g D X (α a) x)
          (fun a => error_nonneg g D X (β a) x))

/-- A true smooth scalar weight multiplies the squared operator error by its square. -/
theorem formOperatorErrorDensity_scalarMultiply
    (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    {k : ℕ} (f : C^∞⟮I, M; ℝ⟯) (α : DifferentialForm I M (k + 1)) (x : M) :
    formOperatorErrorDensity g D X (scalarMultiply f α) x =
      (f x) ^ 2 * formOperatorErrorDensity g D X α x := by
  unfold formOperatorErrorDensity
  rw [exteriorDerivative_sub_uncurryFin_scalarMultiply,
    codifferential_add_frameContraction_scalarMultiply g D X hframe horth]
  simp only [_root_.map_smul, _root_.smul_apply, smul_eq_mul]
  ring

/-- Actual common scalar weights retain the zeroth-order factor in the finite-output error. -/
theorem abs_sum_primeFormPairingDensity_weighted_sub_ordinary_le
    (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    {k : ℕ} (f : C^∞⟮I, M; ℝ⟯) (α : σ → DifferentialForm I M (k + 1)) (x : M) :
    |∑ a, (primeFormPairingDensity g D X (α a) (scalarMultiply f (α a)) x -
      ordinaryFormPairingDensity g (α a) (scalarMultiply f (α a)) x)| ≤
    Real.sqrt (∑ a, formOperatorErrorDensity g D X (α a) x) *
      (Real.sqrt (∑ a, ordinaryFormPairingDensity g
        (scalarMultiply f (α a)) (scalarMultiply f (α a)) x) +
       |f x| * Real.sqrt (∑ a, primeFormDensity g D X (α a) x)) := by
  have h := abs_sum_primeFormPairingDensity_sub_ordinary_le g D X α
    (fun a => scalarMultiply f (α a)) x
  simp only [formOperatorErrorDensity_scalarMultiply g D X hframe horth,
    ← Finset.mul_sum] at h
  rw [Real.sqrt_mul (sq_nonneg (f x)), Real.sqrt_sq_eq_abs] at h
  exact h.trans_eq (by ring)
end DifferentialGeometry.Geometry.Hodge.Frame
