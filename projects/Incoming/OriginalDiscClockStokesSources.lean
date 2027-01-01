/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockStokes
import OriginalDiscClockAdaptedSources

/-! # The cost of one fixed logarithm by two scalar inequalities -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

open DifferentialGeometry.Integral.DivergenceTheorem

open DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Analysis.ConvexLogCutoff

/-- The auxiliary bounded function can change at each clock.
The proper logarithm itself stays fixed. -/
def nativeDiscPoleCostContract (g : SmoothRiemannianMetric I M) : Prop :=
  let μ := riemannianVolumeMeasure I M g
  IsFiniteMeasure μ →
  ∀ (L v : C^∞⟮I, M; ℝ⟯) (θ d B : ℝ), 0 < θ → 0 ≤ d →
    (∀ z : ℝ, IsCompact {x | L x ≤ z}) → (∀ x, v x ≤ B) →
    (∀ x, -d ≤ ΔG g v x) → (∀ x, -d ≤ ΔG g v x + θ * ΔG g (-L) x) →
    ∃ f : M → ℝ, Integrable f μ ∧ (∫ x, f x ∂μ) ≤ 2 * d * μ.real univ / θ ∧
      ∀ x, 0 ≤ f x ∧ -f x ≤ ΔG g (-L) x

open private laplace_scale from RicciFlow.Geometry.Flow.RicciFlow.NativeHeatBarrier

/-- Twice the bounded correction plus the negative pole has
compact superlevels. Its corrected Laplacian gives the majorant. -/
theorem native_disc_pole_cost (g : SmoothRiemannianMetric I M) :
    nativeDiscPoleCostContract g := by
  unfold nativeDiscPoleCostContract
  intro μ hμ L v θ d B hθ hd hk hv h₁ h₂
  let Z : C^∞⟮I, M; ℝ⟯ := (2 : ℝ) • v + θ • (-L)
  have hZ (z : ℝ) : IsCompact {x | z ≤ Z x} := by
    apply (hk ((2 * B - z) / θ)).of_isClosed_subset
      (isClosed_le continuous_const Z.contMDiff.continuous)
    intro x hx
    change z ≤ 2 * v x + θ * (-L x) at hx
    exact (le_div_iff₀ hθ).mpr (by linarith only [hx, hv x])
  have he (x) : ΔG g Z x = 2 * ΔG g v x + θ * ΔG g (-L) x := by
    unfold Z
    rw [Δ_g_add, laplace_scale, laplace_scale]
  have hl (x) : -(2 * d) ≤ ΔG g Z x := by
    linarith only [he x, h₁ x, h₂ x]
  obtain ⟨hi, hm⟩ := native_disc_clock_stokes g hμ Z (2 * d) (by positivity) hZ hl
  have hc : Integrable (fun _ : M => 2 * d) μ := integrable_const _
  refine ⟨fun x => (ΔG g Z x + 2 * d) / θ, (hi.add hc).div_const θ, ?_, ?_⟩
  · rw [integral_div, integral_add hi hc, integral_const, smul_eq_mul]
    exact div_le_div_of_nonneg_right (by linarith only [hm]) hθ.le
  intro x
  refine ⟨div_nonneg (by linarith only [hl x]) hθ.le, ?_⟩
  rw [← neg_div, div_le_iff₀ hθ]
  linarith only [he x, h₂ x]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_pole_cost))

end DifferentialGeometry.PDE.RicciFlow
end
