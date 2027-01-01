/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCutoffVariance
import OriginalPointedLimitSources

/-! # Pointed variance for cutoff data -/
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

/-- The proper scalar assumptions include only compact initial traces.
Each completed row integrates both moments and the trace bound. -/
def nativePointedCutoffContract {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D)
    {G X : Type*} [MetricSpace X] (j : G → M) (i : G → X) : Prop :=
  IsSolutionOn S → DenseRange i → ∀ s T : ℝ, s < T → s ∈ D.regular →
    nativeVarianceGeometry S s T →
    (∀ b ∈ Ioo s T, slabLogLaplacian S s (b - s) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Ioc s b, ∀ x, -C ≤ metricScalarAt (S.family.metric r) x) →
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M (S.family.metric s)
    IsFiniteMeasure μ →
    ∀ (A : ℝ → ℝ) (L : ℝ → M → (M →ᵇ ℝ) →ₗ[ℝ] ℝ) (u : (M →ᵇ ℝ) → ℝ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯),
      (∀ r ∈ Ioo s T, 0 ≤ A r ∧ ∀ z, nativeHeatFunctional μ (A r) (L r z)) →
      (∀ f, nativeInteriorHeat S s T (u f)) →
      (∀ f, ∀ r ∈ Ioo s T, ∀ z, u f r z = L r z f) →
      (∀ f : M →ᵇ ℝ, HasCompactSupport f → ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f →
        (∀ x, u f s x = f x) ∧ ContinuousOn (fun p : ℝ × M => u f p.1 p.2)
          (Ico s T ×ˢ (univ : Set M))) →
      ∀ (F : G → (M →ᵇ ℝ) → ℝ) (K : ℝ) (k : X → Lp ℝ 2 μ),
        (∀ y f, Tendsto (fun r => u f r (j y)) (𝓝[<] T) (𝓝 (F y f))) →
        nativeHeatRowFamily μ i K (T - s) F k →
        ∀ f τ, nativeSlopeCore (S.family.metric s) f τ →
          ∀ z, let ν := nativeRowMeasure μ (k z)
               ((∫ x, f x ^ 2 ∂ν) - (∫ x, f x ∂ν) ^ 2) / (2 * (T - s)) ≤ ∫ x, τ x ∂ν

/-- Use the source volume bound of each completed row at fixed gap.
The compact estimates come from the same scalar heat paths. -/
theorem native_pointed_cutoff {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D)
    {G X : Type*} [MetricSpace X] (j : G → M) (i : G → X) :
    nativePointedCutoffContract S j i := by
  intro hS hi s T hs hs' hg hsl μ hμ A L u hL hu he h0 F K k ht hk f τ hf z
  have h := native_row_measure μ i K (T - s) F k hk z
  have hp := native_pointed_compact S j i hS hi s T hs hs' hg hsl hμ A L u hL hu he h0
    F K k ht hk
  exact native_cutoff_variance (S.family.metric s) (nativeRowMeasure μ (k z)) K (T - s)
    (by have := h.1; infer_instance) h.2.2.1 (fun a ha => hp a ha z) f τ hf

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_pointed_cutoff))

end DifferentialGeometry.PDE.RicciFlow
end
