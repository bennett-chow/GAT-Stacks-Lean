/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Strain.MetricDual
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Strain.Ricci
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.CorrectedField

/-! # Subtraction of the Ricci mode in the steady stability equation -/

noncomputable section
open Bundle Manifold
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle

namespace BryantBlueprint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.PDE.DeTurck DifferentialGeometry.PDE.RicciFlow.Pullback
open DifferentialGeometry.TensorLieDeriv DifferentialGeometry.Integral.DivergenceTheorem
local notation "Vec" => Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯
local notation "Field" => Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) ∞

open DifferentialGeometry.Tensor.RicciIdentity
open DifferentialGeometry.Geometry.Curvature.CovariantDerivative

omit [I.Boundaryless] in
/-- Multiplication by a real constant commutes with the weighted rough Laplacian
for a smooth covariant tensor of any rank. -/
theorem weightedRoughLaplacian0S_const_smul (g : SmoothRiemannianMetric I M)
    (p : C^∞⟮I, M; ℝ⟯) {s : ℕ} (c : ℝ) (A : Field s) (x : M) :
    weightedRoughLaplacian0S g p (c • A) x = c • weightedRoughLaplacian0S g p A x := by
  obtain ⟨e, he⟩ := Tensor0SBundle.exists_orthonormal_basis g x
  apply tensor0SSpace_ext (I := I) s x
  intro vs
  rw [Tensor0SSpace.smul_apply, smul_eq_mul, weightedRoughLaplacian0S_frame g p _ x e he,
    weightedRoughLaplacian0S_frame g p _ x e he, metricNabla0S_smul, metricNabla0S_smul]
  change (∑ i, (c • metricNabla0S g (metricNabla0S g A) x)
    (metricTraceInput (I := I) (e i) (e i) vs)) -
    (c • metricNabla0S g A x) (Fin.cons (gradFun g p x) vs) = _
  simp only [Tensor0SSpace.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_sub]

omit [I.Boundaryless] in
/-- Linear combinations of solutions of the genuine tensor stability equation. -/
theorem SteadyStabilityEquation.sub_smul {g : SmoothRiemannianMetric I M}
    {p : C^∞⟮I, M; ℝ⟯} {h k : Field 2} (hh : SteadyStabilityEquation g p h)
    (hk : SteadyStabilityEquation g p k) (c : ℝ) : SteadyStabilityEquation g p (h - c • k) := by
  intro x n e he v w
  rw [weightedRoughLaplacian0S_sub, weightedRoughLaplacian0S_const_smul,
    Tensor0SSpace.sub_apply, Tensor0SSpace.smul_apply, smul_eq_mul, hh x e he, hk x e he]
  change _ = -2 * ∑ i, ∑ j, metricRm04StandardAt g x v (e i) (e j) w *
    (h x - c • k x) (vec2 (I := I) (e i) (e j))
  simp only [Tensor0SSpace.sub_apply, Tensor0SSpace.smul_apply, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib, mul_left_comm (b := c), ← Finset.mul_sum]

/-- On a steady soliton, subtracting any constant multiple of Ricci from a stable
two-tensor gives another stable two-tensor, with the same drift weight. -/
theorem steadyStabilityEquation_correctedStrain {g : SmoothRiemannianMetric I M}
    {p : C^∞⟮I, M; ℝ⟯} (hs : gradientRicciSoliton g p 0) {h : Field 2}
    (hh : SteadyStabilityEquation g p h) (c : ℝ) :
    SteadyStabilityEquation g p (correctedStrain g h c) :=
  hh.sub_smul (steadyStabilityEquation_metricRicci hs) c

end BryantBlueprint
