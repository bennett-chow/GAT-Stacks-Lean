/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeLogSublevels
import OriginalExhaustedHeatTrialSources

/-! # Heat on the actual open sublevel -/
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

/-- Produce the same compact trial and sharp bound with its Hermitian
action from the open logarithm and slab estimates. -/
def nativeLogHeatTrialContract {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) : Prop :=
  IsSolutionOn S →
  ∀ (k : ℝ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (s c K V M₀ B : ℝ), s < c → s ∈ D.regular →
    0 ≤ K → 0 ≤ V → 0 ≤ M₀ → 0 ≤ B →
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure 𝓘(ℝ, E) M (g t)
    (∀ t ∈ Ioc s c, (∫ x, k t x ∂μ t) = 1) →
    (∀ t ∈ Ioo s c, ∀ x, k t x ^ 2 ≤ M₀) →
    (∀ t ∈ Ioc s c, ∀ x, -K ≤ metricScalarAt (g t) x) →
    (∀ t ∈ Ioo s c, IsFiniteMeasure (μ t) ∧ (μ t).real univ ≤ V) →
    slabLogLaplacian S s (c - s) →
    (∀ a T : ℝ, s < a → 0 < T → a + T < c →
      ∃ L : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, exceptionalSlabBounds S a T L) →
    nativeLogGeometry S s c →
    ∀ (h : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (u : ℝ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (U : Set ℝ), HasCompactSupport h →
    IsOpen U → U ⊆ D.regular → Ioc s c ⊆ U →
    ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc s c ×ˢ (univ : Set M)) →
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (U ×ˢ (univ : Set M)) →
    (∀ x, u s x = h x) → (∀ t ∈ Ioc s c, ∀ x, |u t x| ≤ B) →
    (∀ t ∈ U, ∀ x, HasDerivAt (fun r => u r x) (ΔG (g t) (u t) x) t) →
    nativeAmbientHeatAction S s c K V B u ∧
    nativeCompactHeatTrial S k s c h u ∧
    ∀ t ∈ Ioc s c, ∀ x, 2 * (t - s) * normGradSqFun (g t) (u t) x + u t x ^ 2 ≤ B ^ 2

/-- Use the constructed regular levels with the original solution and row. -/
theorem native_log_heat_trial {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) : nativeLogHeatTrialContract S := by
  intro hS k s c K V M₀ B hsc hs hk hv hm hb g μ hmass hM hr hV hl he hG
  exact native_exhausted_heat_trial S hS k s c K V M₀ B hsc hs hk hv hm hb
    hmass hM hr hV hl he (native_log_sublevels S s c hG)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_log_heat_trial))

end DifferentialGeometry.PDE.RicciFlow
end
