/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeChartAction
import OriginalScalarActionClosureSources

/-! # Moving chart estimates for the prescribed completed row -/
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

/-- The majorant precedes the chart, and the exceptional set precedes spatial testing. -/
def nativeCompletedChartActionContract {D : RealTimeInterval}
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
      ∃ L : ℝ → ℝ, Integrable L τ ∧ (∀ r, 0 ≤ L r) ∧
        2 * (∫ r, L r ∂τ) ≤ (K₀ / (T - c) ^ m) * Real.exp (K * (c - a)) ∧
        ∀ (β : M) (O : Set Eucl), IsOpen O → IsCompact (closure O) →
          closure O ⊆ Chart.chartTargetEuclid (I := II) β →
          let κ := scalarHeatChartInverse (I := II) β
          let ν := (volume : Measure Eucl).restrict O
          ∃ N : ℝ, 1 ≤ N ∧ ∀ᵐ r ∂τ,
            let f := fun y => k (c - r) z (κ y)
            MemLp f 2 ν ∧ ∀ i : Fin (Module.finrank ℝ E), ∃ w : Lp ℝ 2 ν,
              DeGiorgi.HasWeakPartialDeriv i w f O ∧ ‖w‖ ^ 2 ≤ N * L r

/-- First fix the integrable bound from the original row. For each chart pass
to the actual weak derivatives on a single full set of times. -/
theorem native_completed_chart_action {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) {X : Type*} [MetricSpace X] (G : Set X) :
    nativeCompletedChartActionContract S G := by
  intro hS α a c T K K₀ m ha hα hc hg g μ hk h₀ hm hK hμ P J k hrow ht z hν τ
  obtain ⟨L, hi, hn, hb, hL⟩ := native_completed_gradient S G hS α a c T K K₀ m ha hα hc
    hg hk h₀ hm hK hμ P J k hrow ht z hν
  refine ⟨L, hi, hn, hb, ?_⟩
  intro β O ho hco hs κ ν
  have hr : Icc a c ⊆ D.regular :=
    fun _ h => hg.1 ⟨hα.trans_le h.1, h.2.trans_lt hc⟩
  obtain ⟨N, hN, he⟩ := native_chart_action S hS a c hr β O ho hco hs
  refine ⟨N, hN, ?_⟩
  have hmem : ∀ᵐ r ∂τ, r ∈ Icc (0 : ℝ) (c - a) := ae_restrict_mem measurableSet_Icc
  filter_upwards [hmem, hL] with r hr' h'
  obtain ⟨v, hv, _, he'⟩ := h'
  have hu := he (c - r) ⟨le_sub_comm.mpr hr'.2, sub_le_self _ hr'.1⟩ v
  dsimp only at hu
  rw [hv] at hu
  refine ⟨hu.1, fun i => ?_⟩
  obtain ⟨w, hw, hbound⟩ := hu.2 i
  exact ⟨w, hw, hbound.trans (mul_le_mul_of_nonneg_left he' (zero_le_one.trans hN))⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_completed_chart_action))

end DifferentialGeometry.PDE.RicciFlow
end
