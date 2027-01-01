/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeFrozenPotential
import OriginalMixedTraceLimitSources

/-! # The affine potential and the joint action -/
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

/-- Joint action from the potential and the actual terminal metric on W. -/
def nativePotentialTraceActionContract {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D)
    (a T : ℝ) (ν : ℝ → Measure M) (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ) : Prop :=
  IsSolutionOn S → nativeFixedPoleHeat a T ν P →
  ∀ (s B : ℝ) (W : TopologicalSpace.Opens M) (h : SmoothRiemannianMetric 𝓘(ℝ, E) W)
      (φ v : ℝ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : M → ℝ) (τ : ℝ → M → ℝ),
    let n : ℝ := Module.finrank ℂ E
    let g := S.family.metric
    let E₀ := fun x => (T - s) * v s x + φ s x - ψ x + B * (T - s) ^ 2
    let μ := fun r => riemannianVolumeMeasure 𝓘(ℝ, E) M (g r)
    a ≤ s → s < T → 0 ≤ B → nativeAffinePotentialPath S s T φ v →
    (∀ b ∈ Ioo s T, nativeForcingSlab S s b T ∧ nativeForcingHeat S s b T P) →
    (∀ r ∈ Ioo s T, (∀ x, -B ≤ metricScalarAt (g r) x) ∧
      IsFiniteMeasure (μ r) ∧ (∀ᵐ x ∂μ r, x ∈ (W : Set M)) ∧
        ∃ K : ℝ, ν r ≤ ENNReal.ofReal K • μ r) →
    CanonicalKahler.Hermitian h → nativeTerminalMetricLimit S T W h →
    (∀ r ∈ D.regular, ∀ x : W, τ r x = nativeMixedTrace ((g r).restrictOpen W) h x) →
    (∀ᵐ x ∂ν s, x ∈ (W : Set M)) →
    (∀ x ∈ (W : Set M), Tendsto (fun b => φ b x) (𝓝[<] T) (𝓝 (ψ x))) →
    (∀ r ∈ Ioo s T, Integrable (τ r) (μ r)) ∧ nativeJointTraceBound s T n B ν E₀ τ

/-- Apply the potential identities before taking the regular metric limit.
All source integrations are in the original physical spaces. -/
theorem native_potential_trace_action {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D)
    (a T : ℝ) (ν : ℝ → Measure M) (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ) :
    nativePotentialTraceActionContract S a T ν P := by
  intro hS hν s B W h φ v ψ τ n g E₀ μ hs hst hB hp hg hk hh hm he hW hl
  obtain ⟨hf, ⟨L, hL⟩, ht⟩ := native_frozen_potential S hS s T B φ v hst hB hp
  refine native_metric_trace_action S a T ν P hS hν s B W h
    (nativeFrozenPotential φ v) E₀ τ hs hst hB hg
    (fun r hr => ⟨(hp.2.1 r hr).1, hk r hr⟩) hh hm he hf
    ⟨L, fun b hb => Eventually.of_forall (hL b hb)⟩ ?_
  filter_upwards [hW] with x hx
  exact ht x (ψ x) (hl x hx)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_potential_trace_action))

end DifferentialGeometry.PDE.RicciFlow
end
