/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
import DifferentialGeometry.Geometry.Connection.LeviCivita.Defs

/-!
# Weighted divergence and the continuity residual

The reference measure is m dVg. For smooth positive m the divergence
below equals div_g(m v)/m. The product rule identifies the characteristic
density source with the usual continuity-equation residual.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
/-- Divergence relative to m dVg, in its drift expression. -/
def weightedDivergence (g : SmoothRiemannianMetric I M) (m : M → ℝ)
    (v : (x : M) → TangentSpace I x) (x : M) : ℝ :=
  divergence (LeviCivita g) v x + mvfderiv I m x (v x) / m x
/-- For a nonzero differentiable density this is normalized geometric divergence. -/
theorem weightedDivergence_eq_div_smul_div
    (g : SmoothRiemannianMetric I M) {m : M → ℝ}
    {v : (x : M) → TangentSpace I x} {x : M}
    (hm : MDifferentiableAt I 𝓘(ℝ, ℝ) m x)
    (hv : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y => (⟨y, v y⟩ : TangentBundle I M)) x)
    (hmx : m x ≠ 0) :
    weightedDivergence g m v x = divergence (LeviCivita g) (m • v) x / m x := by
  rw [divergence_smul (LeviCivita g) inferInstance hm hv, weightedDivergence]
  field_simp
/-- Product rule for weighted divergence. -/
theorem weightedDivergence_smul
    (g : SmoothRiemannianMetric I M) (m : M → ℝ) {f : M → ℝ}
    {v : (x : M) → TangentSpace I x} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x)
    (hv : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y => (⟨y, v y⟩ : TangentBundle I M)) x) :
    weightedDivergence g m (f • v) x =
      f x * weightedDivergence g m v x + mvfderiv I f x (v x) := by
  rw [weightedDivergence, weightedDivergence,
    divergence_smul (LeviCivita g) inferInstance hf hv]
  change _ + mvfderiv I m x (f x • v x) / m x = _
  rw [map_smul]
  simp only [smul_eq_mul]
  ring
/-- The actual time derivative plus weighted divergence of the density flux. -/
def continuityResidual (g : SmoothRiemannianMetric I M) (m : M → ℝ)
    (v : (x : M) → TangentSpace I x) (ρ : ℝ → M → ℝ) (t : ℝ) (x : M) : ℝ :=
  deriv (fun s => ρ s x) t + weightedDivergence g m (ρ t • v) x
end DifferentialGeometry.Geometry.Operator

