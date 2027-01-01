/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeReverseTesting
import OriginalJointPartialsSources

/-! # Conservative reversed equation at a fixed completed pole -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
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
local notation "II" => 𝓘(ℝ, E)

/-- The density is the one already prescribed at every proper clock.
The test sees the time derivative of the whole moving measure. -/
def nativeCompletedReverseTestingContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (a c T : ℝ), a < c → c < T →
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure II M (g t)
    ∀ (k : ∀ t, Lp ℝ 2 (μ t)) (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ),
      let ν := fun t => nativeRowMeasure (μ t) (k t)
      (∀ t ∈ Icc a c, ∀ᵐ x ∂μ t, 0 ≤ k t x) →
      nativeFixedPoleHeat a T ν P →
      (∀ s ∈ Ico a T, ∀ b ∈ Ioo s T, nativeForcingSlab S s b T ∧ nativeForcingHeat S s b T P) →
      ∀ φ : ℝ × M → ℝ, ContMDiff (𝓘(ℝ).prod II) 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
        let τ := timeMeasure (c - a)
        let R := fun r => ∫ x, k (c - r) x * (deriv (fun s => φ (s, x)) r +
          laplacian (Geometry.Connection.LeviCivita (g (c - r))) (g (c - r))
            (fun y => φ (r, y)) x) ∂μ (c - r)
        Integrable R τ ∧
          (∫ r, R r ∂τ) = (∫ x, φ (c - a, x) ∂ν a) - ∫ x, φ (0, x) ∂ν c

/-- Test the same completed row directly by the signed forcing identity. -/
theorem native_completed_reverse_testing {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeCompletedReverseTestingContract S := by
  intro hS a c T ha hc g μ k P ν hk hν hs
  refine native_reverse_testing S a c ha k hk ?_
  intro Y K hY hK hy
  exact (native_weak_conjugate S hS a T ν P hν hs Y K hY hK hy).1 a c le_rfl ha hc

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_completed_reverse_testing))

end DifferentialGeometry.PDE.RicciFlow
end
