/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedBandRadialBounds
import RicciFlow.VolumeDichotomy.FourDimensionalRicciReaction
import RicciFlow.VolumeDichotomy.HighPowerDensity

/-! # The scalar row of the signed eigenvalue system in a principal frame -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.VolumeDichotomy

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}

/-- The scalar soliton equation gives the principal reaction and an explicit
radial remainder. No derivatives of the approximate horizontal trace identity occur. -/
theorem halfScalarWeight_principal_reaction
    (hn : normalizedGradientRicciSoliton g f) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (ho : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (μ : Fin 3 → ℝ)
    (hdiag : pointwiseHorizontalHodgeMatrix g x (fun i => b i.succ) = Matrix.diagonal μ) :
    let τ := ∑ i, μ i
    let n := ricciTensor g x (b 0) (b 0)
    let t := fun i : Fin 3 => ricciTensor g x (b 0) (b i.succ)
    let r := fun i j : Fin 3 => metricRm04 g x ![b 0, b i.succ, b j.succ, b 0]
    calibrationOperator g f (halfScalarWeight g) x =
      ((∑ i, (μ i) ^ 2) - τ ^ 2) +
        (-4 * τ * n - n ^ 2 + 2 * ∑ i, (t i) ^ 2 +
          2 * ∑ i, (τ - μ i) * r i i + ∑ i, ∑ j, (r i j) ^ 2) := by
  intro τ n t r
  have htr := horizontal_hodge_trace_eq_half_scalar_sub_radial_ricci g x b ho
  rw [hdiag, Matrix.trace_diagonal] at htr
  have hS : metricScalarAt g x = 2 * (τ + n) := by
    change τ = metricScalarAt g x / 2 - n at htr
    linarith
  have hRic := ricci_norm_sq_in_horizontal_sectional_frame g x b ho
  change normSq0S g x 2 (metricRicciAt g x) =
    n ^ 2 + 2 * (∑ i, (t i) ^ 2) + ∑ i, ∑ j,
    ((metricScalarAt g x / 2 - n) * (if i = j then 1 else 0) -
      pointwiseHorizontalHodgeMatrix g x (fun a => b a.succ) i j + r i j) ^ 2 at hRic
  rw [calibrationOperator_halfScalarWeight hn, hRic, hdiag, hS]
  simp [τ, Fin.sum_univ_three, Matrix.diagonal_apply]
  ring

/-- The horizontal part in the order (top, lower, lower) is exactly the
manuscript polynomial for `Q(S/2)`, including at a lower tie. -/
theorem principal_scalar_reaction_in_signed_variables (μ : Fin 3 → ℝ) :
    let w := μ 0
    let b := μ 1 + μ 2
    let c := μ 2 - μ 1
    (∑ i, (μ i) ^ 2) - (∑ i, μ i) ^ 2 = -2 * w * b - (b ^ 2 - c ^ 2) / 2 := by
  simp only [Fin.sum_univ_three]
  ring

end RicciFlow.VolumeDichotomy
