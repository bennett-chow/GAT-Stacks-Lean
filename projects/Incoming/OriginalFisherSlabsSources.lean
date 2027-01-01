/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeFisherSlabs
import OriginalAdjointPositivitySources

/-! # Fisher control of the prescribed completed density -/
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

/-- Apply the proper-slab estimates to the actual family at any fixed pole. -/
def nativeCompletedFisherContract {D : RealTimeInterval}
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
      ∃ ρ : ℝ → C^∞⟮II, M; ℝ⟯, nativeFisherFamily S a T K K₀ m ρ ∧
        ∀ r ∈ Ioo a T, ⇑(ρ r) =ᵐ[μ r] k r z ∧
          ∀ w : M → ℝ, Continuous w → w =ᵐ[μ r] k r z → w = ⇑(ρ r)

/-- The same density on all interior windows carries the Fisher control
and the weighted spatial cutoffs. -/
theorem native_completed_fisher {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) {X : Type*} [MetricSpace X] (G : Set X) :
    nativeCompletedFisherContract S G := by
  intro hconn hS α a T K K₀ m hα ha hg g μ hk h₀ hm hK hμ P J k hrow ht z hν
  obtain ⟨f, hf, he⟩ := native_positive_completed_density S G hconn hS α a T K K₀ m hα ha hg
    hk h₀ hm hK hμ P J k hrow ht z hν
  have hv (r : ℝ) (hr : r ∈ Ioo a T) :
      IsFiniteMeasure (μ r) ∧ ∀ x, -K ≤ metricScalarAt (g r) x := by
    obtain ⟨c, hrc, hc⟩ := exists_between hr.2
    obtain ⟨_, _, _, _, _, _, _, _, hfin, _⟩ := (hg.2 r c (hα.trans hr.1) hrc hc).1
    exact ⟨(hfin r ⟨le_rfl, hrc.le⟩).1, hK r ⟨hr.1.le, hr.2⟩⟩
  obtain ⟨ρ, hρ, hh⟩ := native_fisher_slabs S hS a T K K₀ m hk h₀ hm
    (fun _ h => hg.1 ⟨hα.trans h.1, h.2⟩) hv
    (fun s c hs hsc hc => (hg.2 s c (hα.trans hs) hsc hc).2.1) f hf
    (fun r hr => ⟨(he r hr).1, (he r hr).2.2.2⟩)
  refine ⟨ρ, hh, ?_⟩
  intro r hr
  rw [hρ r hr]
  exact ⟨(he r hr).2.1, (he r hr).2.2.1⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_completed_fisher))

end DifferentialGeometry.PDE.RicciFlow
end
