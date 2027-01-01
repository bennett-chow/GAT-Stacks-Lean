/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeJointPartials
import OriginalPhysicalRowProductSources

/-! # Product derivatives of completed densities on the original family -/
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

/-- The physical density at the given pole and all its spatial partials
have product representatives in the same chart. -/
def nativeCompletedChartGradientContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) {X : Type*} [MetricSpace X] (G : Set X) : Prop :=
  IsSolutionOn S → ∀ (α a c T K K₀ m : ℝ), a < c →
    α < a → c < T → nativeVarianceGeometry S α T →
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
      let τ := timeMeasure (c - a)
      ∀ (β : M) (O : Set Eucl), IsOpen O → IsCompact (closure O) →
        closure O ⊆ Chart.chartTargetEuclid (I := II) β →
        let κ := scalarHeatChartInverse (I := II) β
        let ν := (volume : Measure Eucl).restrict O
        let σ := τ.prod ν
        let F := fun r y => k (c - r) z (κ y)
        ∃ (U : Lp ℝ 2 σ) (D : Fin (Module.finrank ℝ E) → Lp ℝ 2 σ),
          (∀ᵐ r ∂τ, (fun y => U (r, y)) =ᵐ[ν] F r) ∧
          (∀ᵐ r ∂τ, ∀ i, DeGiorgi.HasWeakPartialDeriv i (fun y => D i (r, y)) (F r) O) ∧
          ∀ i, HasProductWeakDerivative σ (Ioo 0 (c - a) ×ˢ O) (D i) U (some i)

/-- Combine the actual physical path with the chart action on precisely the
same scalar. No measurable choice is needed for the original witnesses. -/
theorem native_completed_chart_gradient {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) {X : Type*} [MetricSpace X] (G : Set X) :
    nativeCompletedChartGradientContract S G := by
  intro hS α a c T K K₀ m ha hα hc hg g μ hk h₀ hm hK hμ P J k hrow ht z hν τ β O ho hco hs κ ν σ F
  obtain ⟨L, hi, _, _, hact⟩ := native_completed_chart_action S G hS α a c T K K₀ m
    ha hα hc hg hk h₀ hm hK hμ P J k hrow ht z hν
  obtain ⟨_, _, _, hpath⟩ := native_completed_chart_path S G hS α a c T K K₀ m
    ha hα hc hg hk h₀ hm hK hμ P J k hrow ht z hν
  obtain ⟨u, hu⟩ := hpath β O ho hco hs
  obtain ⟨N, _, hh⟩ := hact β O ho hco hs
  exact native_joint_partials O ho hco (c - a) (sub_pos.mpr ha) u F (fun r => N * L r)
    (hi.const_mul N) hu (hh.mono fun _ hx => hx.2)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_completed_chart_gradient))

end DifferentialGeometry.PDE.RicciFlow
end
