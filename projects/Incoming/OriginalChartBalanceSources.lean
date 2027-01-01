/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeChartBalance
import OriginalReverseTestingSources

/-! # The completed density in the original moving chart on the original family -/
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

/-- The same joint partials give the flux for every interior spacetime test. -/
def nativeCompletedChartBalanceContract {D : RealTimeInterval}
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
          (∀ i, HasProductWeakDerivative σ (Ioo 0 (c - a) ×ˢ O) (D i) U (some i)) ∧
          ∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
            tsupport φ ⊆ Ioo 0 (c - a) ×ˢ O →
            (∫ r, ((∫ y in O, densityOnEuclid (g (c - r)) β y * U (r, y) *
                fderiv ℝ φ (r, y) (1, 0)) -
              (∫ y in O, ∑ i, ∑ j, weightedInvGramOnEuclid (g (c - r)) β i j y * D i (r, y) *
                fderiv ℝ (fun z => φ (r, z)) y (EuclideanSpace.single j 1))) ∂τ) = 0

/-- For the chosen pole, the H¹ witness, joint partials and weak time
identity all refer to the original physical density at c minus r. -/
theorem native_completed_chart_balance {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) {X : Type*} [MetricSpace X] (G : Set X) :
    nativeCompletedChartBalanceContract S G := by
  intro hS α a c T K K₀ m ha hα hc hg g μ hk h₀ hm hK hμ P J k hrow ht z hν τ β O ho hco hs κ ν σ F
  obtain ⟨U, W, hu, hw, hd⟩ := native_completed_chart_gradient S G hS α a c T K K₀ m
    ha hα hc hg hk h₀ hm hK hμ P J k hrow ht z hν β O ho hco hs
  obtain ⟨_, _, _, _, hh⟩ := native_completed_gradient S G hS α a c T K K₀ m
    ha hα hc hg hk h₀ hm hK hμ P J k hrow ht z hν
  have hp (s : ℝ) (h : s ∈ Icc a c) : ∀ᵐ x ∂μ s, 0 ≤ k s z x :=
    ((hrow s ⟨h.1, h.2.trans_lt hc⟩).1 z).1.mono fun _ hx => hx.1
  have he := native_completed_reverse_testing S hS a c T ha hc (fun s => k s z) P hp hν ht
  refine ⟨U, W, hu, hw, hd, native_chart_balance (fun r => g (c - r)) (c - a)
    (sub_pos.mpr ha) (fun r => k (c - r) z) ?_ ?_ β O ho hco hs U W hu hw⟩
  · filter_upwards [hh] with r ⟨v, hv, _⟩
    exact ⟨v, hv⟩
  · intro φ hφ hφc hleft hright
    exact (he φ hφ hφc).2.trans (by simp only [hleft, hright, integral_zero, sub_self])

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_completed_chart_balance))

end DifferentialGeometry.PDE.RicciFlow
end
