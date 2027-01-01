/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeAdjointClocks
import OriginalAdjointGluingSources

/-! # Whole source interval for the prescribed completed density on the original family -/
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

open DifferentialGeometry.Analysis.Laplacian.MetricExtension
local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- A single smooth adjoint density on the entire open source interval
for each completed pole, with the original time orientation. -/
def nativeCompletedDensityContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) {X : Type*} [MetricSpace X] (G : Set X) : Prop :=
  IsSolutionOn S → ∀ (α a T K K₀ m : ℝ), α < a → a < T →
     nativeVarianceGeometry S α T →
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure II M (g t)
    0 ≤ K → 0 < K₀ → 0 ≤ m → (∀ t ∈ Ico a T, ∀ x, -K ≤ metricScalarAt (g t) x) →
    IsFiniteMeasure (μ a) →
    ∀ (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ) (J : ℝ → G → (M →ᵇ ℝ) → ℝ)
      (k : ∀ t, X → Lp ℝ 2 (μ t)),
      (∀ s ∈ Ico a T, nativeHeatRowFamily (μ s) (Subtype.val : G → X)
        (K₀ / (T - s) ^ m) (T - s) (J s) (k s)) →
      (∀ s ∈ Ico a T, ∀ b ∈ Ioo s T, nativeForcingSlab S s b T ∧ nativeForcingHeat S s b T P) →
      ∀ z : X, nativeFixedPoleHeat a T (fun r => nativeRowMeasure (μ r) (k r z)) P →
      ∃ f : ℝ → M → ℝ,
        ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ) ∞ (fun p : ℝ × M => f p.1 p.2)
          (Ioo a T ×ˢ univ) ∧
        ∀ r ∈ Ioo a T, ContMDiff II 𝓘(ℝ) ∞ (f r) ∧ f r =ᵐ[μ r] k r z ∧
          (∀ w : M → ℝ, Continuous w → w =ᵐ[μ r] k r z → w = f r) ∧
          (∫ x, f r x ∂μ r) = 1 ∧
          ∀ x, (0 ≤ f r x ∧ f r x ≤ K₀ / (T - r) ^ m) ∧
            HasDerivAt (fun s => f s x)
              (metricScalarAt (g r) x * f r x - laplacian (LeviCivita (g r)) (g r) (f r) x) r

/-- The completed source family has one intrinsic representative on the
whole open time interval, with the increasing-time conjugate equation. -/
theorem native_completed_density {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) {X : Type*} [MetricSpace X] (G : Set X) :
    nativeCompletedDensityContract S G := by
  intro hS α a T K K₀ m hα ha hg g μ hk h₀ hm hK hμ P J k hrow ht z hν
  refine native_adjoint_clocks g a T ha (fun r => k r z) (fun r => K₀ / (T - r) ^ m) ?_
  intro c hc
  exact native_completed_intrinsic S G hS α a c T K K₀ m hc.1 hα hc.2 hg
    hk h₀ hm hK hμ P J k hrow ht z hν

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_completed_density))

end DifferentialGeometry.PDE.RicciFlow
end
