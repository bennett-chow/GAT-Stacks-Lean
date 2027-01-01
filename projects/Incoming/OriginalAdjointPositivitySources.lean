/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeAdjointPositivity
import OriginalAdjointClocksSources

/-! # Strict positivity of the prescribed completed density on the original family -/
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

/-- The prescribed completed density is positive at every point and every
proper time on the original preconnected regular locus. -/
def nativePositiveCompletedDensityContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) {X : Type*} [MetricSpace X] (G : Set X) : Prop :=
  PreconnectedSpace M → IsSolutionOn S → ∀ (α a T K K₀ m : ℝ), α < a → a < T →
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
          ∀ x, (0 < f r x ∧ f r x ≤ K₀ / (T - r) ^ m) ∧
            HasDerivAt (fun s => f s x)
              (metricScalarAt (g r) x * f r x - laplacian (LeviCivita (g r)) (g r) (f r) x) r

/-- Unit mass supplies a positive witness for each slice of the
completed density. Annulus comparison fills the regular locus. -/
theorem native_positive_completed_density {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) {X : Type*} [MetricSpace X] (G : Set X) :
    nativePositiveCompletedDensityContract S G := by
  intro hconn hS α a T K K₀ m hα ha hg g μ hk h₀ hm hK hμ P J k hrow ht z hν
  obtain ⟨f, hf, he⟩ := native_completed_density S G hS α a T K K₀ m hα ha hg
    hk h₀ hm hK hμ P J k hrow ht z hν
  have hn (r : ℝ) (hr : r ∈ Ioo a T) (x : M) := ((he r hr).2.2.2.2 x).1.1
  have hex (r : ℝ) (hr : r ∈ Ioo a T) : ∃ x, 0 < f r x := by
    by_contra! h
    have hz : f r = fun _ => 0 := funext fun x => le_antisymm (h x) (hn r hr x)
    have hm' := (he r hr).2.2.2.1
    rw [hz, integral_zero] at hm'
    exact zero_ne_one hm'
  have hpos := native_adjoint_positivity g hconn D hS.smoothMetric a T
    (fun _ h => hg.1 ⟨hα.trans h.1, h.2⟩) f hf hn hex
    (fun r hr x => ((he r hr).2.2.2.2 x).2)
  refine ⟨f, hf, ?_⟩
  intro r hr
  obtain ⟨hs, heq, hu, hmass, hpt⟩ := he r hr
  exact ⟨hs, heq, hu, hmass, fun x => ⟨⟨hpos r hr x, (hpt x).1.2⟩, (hpt x).2⟩⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms
  native_positive_completed_density))

end DifferentialGeometry.PDE.RicciFlow
end
