/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeHermitianTrace
import OriginalSharpSmoothingSources

/-! # Pointed estimate with the actual complex trace -/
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
def nativePointedHermitianContract {D : RealTimeInterval}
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
        ∀ (W : TopologicalSpace.Opens M) (b : ℝ), s < b → b < T →
          nativeOpenLogSlab S W b (b - s) → (∀ᵐ x ∂μ, x ∈ (W : Set M)) →
        ∀ (f τ : M → ℝ) (B : ℝ), 0 ≤ B → (∀ x ∈ (W : Set M), |f x| ≤ B) →
          Integrable τ μ → (∀ᵐ x ∂μ, 0 ≤ τ x) →
          ∀ h : SmoothRiemannianMetric 𝓘(ℝ, E) W,
          let g := (S.family.metric s).restrictOpen W
          (∀ x v w, g.inner x (ComplexManifold.canonicalRealTangentJ x v)
            (ComplexManifold.canonicalRealTangentJ x w) = g.inner x v w) →
          (∀ x v w, h.inner x (ComplexManifold.canonicalRealTangentJ x v)
            (ComplexManifold.canonicalRealTangentJ x w) = h.inner x v w) →
          (∀ x : W, τ x =
            MixedTrace.complexTrace g (ComplexManifold.canonicalFundamentalForm h) x) →
          (∀ x y : W, edist (f x) (f y) ≤ riemannianEDistOf h x y) →
          ∀ z, let ν := nativeRowMeasure μ (k z)
               ((∫ x, f x ^ 2 ∂ν) - (∫ x, f x ∂ν) ^ 2) / (2 * (T - s)) ≤ ∫ x, τ x ∂ν

/-- The sharp trace majorant is the actual mixed complex trace on W.
Its values off W play no role in the differential comparison. -/
theorem native_pointed_hermitian {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D)
    {G X : Type*} [MetricSpace X] (j : G → M) (i : G → X) :
    nativePointedHermitianContract S j i := by
  intro hS hi s T hs hs' hg hsl μ hμ A L u hL hu he h0 F K k ht hk W b hb hb' hw hW
    f τ B hB hf hi' hn h g hgs hh hτ hd
  have htr := native_hermitian_trace g h hgs hh
  refine native_pointed_lipschitz S j i hS hi s T hs hs' hg hsl hμ A L u hL hu he h0 F K k ht hk
    W b hb hb' hw hW f τ B hB hf hi' hn h ?_ ?_ hd
  · intro x
    rw [hτ x]
    exact (htr x).1
  intro x v
  rw [hτ x]
  exact (htr x).2 v

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_pointed_hermitian))

end DifferentialGeometry.PDE.RicciFlow
end
