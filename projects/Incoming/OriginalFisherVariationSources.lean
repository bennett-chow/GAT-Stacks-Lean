/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeFisherVariation
import OriginalPhysicalPairingClockSources

/-! # Variational bound at the initial clock -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

/-- Fix b before the trial. A heat path realizing the physical
core square is enough for every compact datum in the chosen open set.
Only the density version at s is needed for the initial test. -/
def nativeStoppedFisherVariationContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  ∀ s b : ℝ, s < b →
    let g := S.family.metric s
    let μ := riemannianVolumeMeasure II M g
    ∀ (ν : ℝ → Measure M) (k : Lp ℝ 2 μ) (ρ : C^∞⟮II, M; ℝ⟯) (U : Set M),
      ν s = nativeRowMeasure μ k → ⇑ρ =ᵐ[μ] k → (∀ x, 0 < ρ x) →
      (∀ v : C^∞⟮II, M; ℝ⟯, HasCompactSupport v → tsupport (⇑v) ⊆ U →
        ∃ u : ℝ → C^∞⟮II, M; ℝ⟯, u s = v ∧ nativeCoreSquare S ν u s b) →
      nativeFisherTestBound g ρ U
        ((Module.finrank ℝ E : ℝ) / (2 * (b - s)) - ∫ x, S.scalar s x ∂ν s)

open private fisher_reweight from RicciFlow.Geometry.Flow.RicciFlow.NativeFisherAction

/-- The stop is b while the actual row stays fixed. The weighted
action and final energy are both nonnegative there. -/
theorem native_stopped_fisher_variation {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeStoppedFisherVariationContract S := by
  intro s b hs g μ ν k ρ U hν hk hp hcore
  refine native_fisher_variation g ρ U (b - s) (Module.finrank ℝ E)
    (∫ x, S.scalar s x ∂ν s) (sub_pos.mpr hs) ?_
  intro v hv hu
  obtain ⟨u, h0, h⟩ := hcore v hv hu
  obtain ⟨hess, _, _, _, _, _, hstop⟩ := h
  obtain ⟨_, _, hn, he⟩ := hstop b le_rfl
  have hfinal := (hess.1 b (right_mem_Icc.mpr hs.le)).2.1
  have hstart : 0 ≤ (∫ x, normGradSqFun g v x ∂ν s) +
      2 * (b - s) * (∫ x, ΔG g v x ∂ν s) - (b - s) ^ 2 * (∫ x, S.scalar s x ∂ν s) +
        (Module.finrank ℝ E : ℝ) / 2 * (b - s) := by
    have hle := (le_add_of_nonneg_right (mul_nonneg two_pos.le hn)).trans he
    simp only [sub_self, mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero, sub_zero,
      intervalIntegral.integral_same, h0] at hle
    exact hfinal.trans hle
  have hw (f : M → ℝ) : (∫ x, f x ∂ν s) = ∫ x, ρ x * f x ∂μ := by
    rw [hν]
    exact (fisher_reweight μ k hk hp f).2
  rw [← hw (normGradSqFun g v), ← hw (ΔG g v)]
  exact hstart

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_stopped_fisher_variation))

end DifferentialGeometry.PDE.RicciFlow
end
