/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.CovariantTensor
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Algebra
import DifferentialGeometry.Geometry.Connection.Coordinates.CovariantDerivativeRealization
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison

/-! # Covariant projector derivatives depend only on their tensor germs

This is same-manifold locality. No pullback or identification of a geometric
projection is assumed: the representative tensors must agree near each center.
-/
noncomputable section
open Bundle Filter DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- The actual covariant derivative of a smooth tensor depends only on its germ. -/
theorem metricNabla0S_eq_of_germ_eq {r : ℕ}
    (g : SmoothRiemannianMetric I M)
    (A B : Tensor0SField (I := I) (M := M) ∞ r) (x : M)
    (hAB : ∀ᶠ y in 𝓝 x, A y = B y) :
    metricNabla0S g A x = metricNabla0S g B x := by
  classical
  apply tensor0SSpace_ext (r + 1) x
  intro slots
  obtain ⟨X, hX⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) x (slots 0)
  choose V hV using fun i : Fin r => ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) x (slots i.succ)
  have hslots : slots = Fin.cons (X x) (fun i => V i x) := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hX.symm
    · exact (hV j).symm
  have he : (fun y => A y (fun i => V i y)) =ᶠ[𝓝 x]
      (fun y => B y (fun i => V i y)) := hAB.mono fun y hy =>
        congrArg (fun C : Tensor0SSpace r I y => C (fun i => V i y)) hy
  have hd := mvfderiv_eventuallyEq_congr (X x) he
  change covStep g r A x slots = covStep g r B x slots
  rw [hslots, covStep_eval_smooth_slots, covStep_eval_smooth_slots, hd, hAB.self_of_nhds]

/-- In particular, the genuine derivative norm of a covariant projector representative is local. -/
theorem projection_derivative_norm_eq_of_germ_eq
    (g : SmoothRiemannianMetric I M)
    (A B : Tensor0SField (I := I) (M := M) ∞ 2) (x : M)
    (hAB : ∀ᶠ y in 𝓝 x, A y = B y) :
    Real.sqrt (normSq0S g x 3 (metricNabla0S g A x)) =
      Real.sqrt (normSq0S g x 3 (metricNabla0S g B x)) := by
  rw [metricNabla0S_eq_of_germ_eq g A B x hAB]

/-- Arbitrary scalar normalization preserves the derivative limit under eventual germ equality. -/
theorem projection_derivative_limit_congr
    {α : Type*} {l : Filter α}
    (g : α → SmoothRiemannianMetric I M)
    (A B : α → Tensor0SField (I := I) (M := M) ∞ 2) (x : α → M) (a : α → ℝ)
    (hAB : ∀ᶠ i in l, ∀ᶠ y in 𝓝 (x i), A i y = B i y)
    (hlim : Tendsto (fun i => a i * Real.sqrt (normSq0S (g i) (x i) 3
      (metricNabla0S (g i) (A i) (x i)))) l (𝓝 0)) :
    Tendsto (fun i => a i * Real.sqrt (normSq0S (g i) (x i) 3
      (metricNabla0S (g i) (B i) (x i)))) l (𝓝 0) := by
  apply hlim.congr'
  filter_upwards [hAB] with i hi
  rw [projection_derivative_norm_eq_of_germ_eq (g i) (A i) (B i) (x i) hi]

/-- The scalar-scale Q^(-1/2) limit is independent of the smooth projection representative.
Q is arbitrary; no positivity or convergence hypothesis on Q is needed for this congruence. -/
theorem normalized_projection_derivative_limit_congr
    {α : Type*} {l : Filter α}
    (g : α → SmoothRiemannianMetric I M)
    (A B : α → Tensor0SField (I := I) (M := M) ∞ 2) (x : α → M) (Q : α → ℝ)
    (hAB : ∀ᶠ i in l, ∀ᶠ y in 𝓝 (x i), A i y = B i y)
    (hlim : Tendsto (fun i => Q i ^ (-(1 : ℝ) / 2) * Real.sqrt
      (normSq0S (g i) (x i) 3 (metricNabla0S (g i) (A i) (x i)))) l (𝓝 0)) :
    Tendsto (fun i => Q i ^ (-(1 : ℝ) / 2) * Real.sqrt
      (normSq0S (g i) (x i) 3 (metricNabla0S (g i) (B i) (x i)))) l (𝓝 0) :=
  projection_derivative_limit_congr g A B x _ hAB hlim

end RicciFlow.VolumeDichotomy
