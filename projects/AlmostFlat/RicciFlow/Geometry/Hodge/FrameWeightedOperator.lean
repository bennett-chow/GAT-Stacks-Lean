/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameCoframeOperators
/-!
# The true ordinary-versus-prime error under smooth scalar weights

The actual exterior and codifferential product rules cancel the derivative of
the scalar against the corresponding principal connection term. Thus each
operator error transforms by multiplication by the scalar alone. These are
pointwise geometric identities for arbitrary connections; D-parallelness,
torsion estimates and derivatives of torsion are not hypotheses.
-/
noncomputable section
open Bundle
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm ContinuousAlternatingMap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- The actual exterior-versus-prime error is zeroth order under every smooth scalar weight. -/
theorem exteriorDerivative_sub_uncurryFin_scalarMultiply [I.Boundaryless]
    (D : CovariantDerivative I E (TangentSpace I)) {k : ℕ}
    (f : C^∞⟮I, M; ℝ⟯) (α : DifferentialForm I M k) (x : M) :
    exteriorDerivative (scalarMultiply f α) x -
        uncurryFin (D.alternating k (scalarMultiply f α) x) =
      f x • (exteriorDerivative α x - uncurryFin (D.alternating k α x)) := by
  rw [exteriorDerivative_scalarMultiply, alternating_scalarMultiply]
  change f x • exteriorDerivative α x + covectorWedge (mvfderiv I f x) (α x) -
    uncurryFinCLM (f x • D.alternating k α x + (mvfderiv I f x).smulRight (α x)) = _
  rw [map_add, map_smul, covectorWedge, smul_sub]
  change f x • exteriorDerivative α x + uncurryFin ((mvfderiv I f x).smulRight (α x)) -
    (f x • uncurryFin (D.alternating k α x) + uncurryFin ((mvfderiv I f x).smulRight (α x))) =
      f x • exteriorDerivative α x - f x • uncurryFin (D.alternating k α x)
  abel

/-- The actual codifferential-versus-prime error is zeroth order under every scalar weight. -/
theorem codifferential_add_frameContraction_scalarMultiply
    (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I))
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    {k : ℕ} (f : C^∞⟮I, M; ℝ⟯) (α : DifferentialForm I M (k + 1)) (x : M) :
    codifferential g (scalarMultiply f α) x +
        ∑ i, (D.alternating (k + 1) (scalarMultiply f α) x (X i x)).curryLeft (X i x) =
      f x • (codifferential g α x +
        ∑ i, (D.alternating (k + 1) α x (X i x)).curryLeft (X i x)) := by
  rw [codifferential_scalarMultiply, alternating_scalarMultiply]
  simp only [_root_.add_apply, _root_.smul_apply, curryLeft_add, curryLeft_smul,
    Finset.sum_add_distrib, ← Finset.smul_sum,
    sum_curryLeft_smulRight_eq_gradient g X hframe horth]
  rw [smul_add]
  abel
end DifferentialGeometry.Geometry.Hodge.Frame
