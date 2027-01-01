/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeKahlerBumps
import OriginalRegularConcentrationSources

/-! # Kähler regular concentration at physical source clocks -/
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

/-- The source clock determines its volume and density family. No estimate
for the Laplacian or concentration is included in the source data. -/
def nativeRegularClock {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D)
    {X : Type*} [MetricSpace X] (G : Set X) (j : G → M) (s T : ℝ)
    (k : X → Lp ℝ 2 (riemannianVolumeMeasure 𝓘(ℝ, E) M (S.family.metric s))) : Prop :=
  s < T ∧ s ∈ D.regular ∧ nativeVarianceGeometry S s T ∧
    (∀ b ∈ Ioo s T, slabLogLaplacian S s (b - s) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Ioc s b, ∀ x, -C ≤ metricScalarAt (S.family.metric r) x) ∧
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M (S.family.metric s)
    IsFiniteMeasure μ ∧
    ∃ (A : ℝ → ℝ) (L : ℝ → M → (M →ᵇ ℝ) →ₗ[ℝ] ℝ) (u : (M →ᵇ ℝ) → ℝ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯),
      (∀ r ∈ Ioo s T, 0 ≤ A r ∧ ∀ z, nativeHeatFunctional μ (A r) (L r z)) ∧
      (∀ f, nativeInteriorHeat S s T (u f)) ∧
      (∀ f, ∀ r ∈ Ioo s T, ∀ z, u f r z = L r z f) ∧
      (∀ f : M →ᵇ ℝ, HasCompactSupport f → ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f →
        (∀ x, u f s x = f x) ∧ ContinuousOn (fun p : ℝ × M => u f p.1 p.2)
          (Ico s T ×ˢ (univ : Set M))) ∧
      ∃ (F : G → (M →ᵇ ℝ) → ℝ) (K : ℝ),
        (∀ y f, Tendsto (fun r => u f r (j y)) (𝓝[<] T) (𝓝 (F y f))) ∧
        nativeHeatRowFamily μ (Subtype.val : G → X) K (T - s) F k

/-- The same classes, volumes and distance tests as in the finite comparison. -/
def nativeKahlerConcentrationContract {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D)
    {X : Type*} [MetricSpace X] (G : Set X) (j : G → M) : Prop :=
  IsSolutionOn S →
  ∀ (T R B : ℝ) (W : TopologicalSpace.Opens M) (h : SmoothRiemannianMetric 𝓘(ℝ, E) W),
    let μ := fun r => riemannianVolumeMeasure 𝓘(ℝ, E) M (S.family.metric r)
    ∀ (k : ∀ r, X → Lp ℝ 2 (μ r)) (f : X → M → ℝ),
      let ν := fun z r => nativeRowMeasure (μ r) (k r z)
      0 < R → 0 ≤ B → (∀ z, j z ∈ (W : Set M)) →
      (∀ᶠ t in 𝓝[<] T, CanonicalKahlerPotential.IsKahler (S.family.metric t)) →
      nativeTerminalMetricLimit S T W h →
      (∀ q ∈ Ioo 0 R, nativeRegularClock S G j (T - q) T (k (T - q))) →
      (∀ x ∈ G, ∀ z : G, ContinuousAt (f x) (j z) ∧ f x (j z) = dist x z) →
      (∀ x ∈ G, ∀ q ∈ Ioo 0 R, AEStronglyMeasurable (f x) (μ (T - q)) ∧
        ∀ᵐ y ∂μ (T - q), |f x y| ≤ B) →
      ∀ x ∈ G, ∀ z ∈ G,
        Tendsto (fun q => ∫ y, f x y ∂ν z (T - q)) (𝓝[>] 0) (𝓝 (dist x z))

/-- First fix the compact trial, then shrink the lag. Its moving
Laplacian is controlled by the zeroth order regular metric limit. -/
theorem native_kahler_concentration {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D)
    {X : Type*} [MetricSpace X] (G : Set X) (j : G → M) :
    nativeKahlerConcentrationContract S G j := by
  intro hS T R B W h μ k f ν hR hB hj hg hm hc hf hb
  refine native_distance_concentration S G j μ k T R B W f hR hB W.isOpen hj
    (native_kahler_bumps S T W h hg hm) ?_ hf hb
  intro q hq
  obtain ⟨hs, hs', hv, hsl, hμ, A, L, u, hL, hu, he, h0, F, K, ht, hk⟩ := hc q hq
  exact native_regular_bump S j (Subtype.val : G → X) hS (T - q) T hs hs' hv hsl hμ
    A L u hL hu he h0 F K (k (T - q)) ht hk

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_kahler_concentration))

end DifferentialGeometry.PDE.RicciFlow
end
