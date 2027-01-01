/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeInteriorChartLift
import OriginalConservativeProductSources

/-! # Lifting the completed density on each interior chart on the original family -/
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

/-- Retain the conservative equation and identify the scalar and all partials
of its solution with one lift on each smaller chart. -/
def nativeCompletedInteriorLiftContract {D : RealTimeInterval}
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
          (∀ᵐ r ∂τ, ∀ i, DeGiorgi.HasWeakPartialDeriv i (fun y => D i (r, y))
            (fun y => U (r, y)) O) ∧
          (∀ i, HasProductWeakDerivative σ (Ioo 0 (c - a) ×ˢ O) (D i) U (some i)) ∧
          (∀ (V : Set Eucl) (ho : IsOpen V) (hc : IsCompact (closure V))
            (hs : closure V ⊆ Chart.chartTargetEuclid (I := II) β), closure V ⊆ O →
            let Q := (chartRestrictionLp (g a) β ho.measurableSet hc hs 2).comp
              (scalarH1ToL2 (g a))
            let P₁ := fun i => scalarChartPartial (g a) β ho hc hs i
            let σ₀ := τ.prod (volume.restrict V)
            ∃ w : Lp (TensorH1Compl (g a) 0 0) 2 τ,
              (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
                (Q.compLpL 2 τ w) =ᵐ[σ₀] U) ∧
              ∀ i, Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
                ((P₁ i).compLpL 2 τ w) =ᵐ[σ₀] D i) ∧
          ∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
            tsupport φ ⊆ Ioo 0 (c - a) ×ˢ O →
            let B := fun p : ℝ × Eucl => densityOnEuclid (g (c - p.1)) β p.2 * U p *
              fderiv ℝ φ p (1, 0)
            let C := fun j (p : ℝ × Eucl) =>
              (∑ i, weightedInvGramOnEuclid (g (c - p.1)) β i j p.2 * D i p) *
                fderiv ℝ φ p (0, EuclideanSpace.single j 1)
            Integrable B σ ∧ (∀ j, Integrable (C j) σ) ∧
              (∫ p, B p ∂σ) = ∑ j, ∫ p, C j p ∂σ

set_option maxHeartbeats 500000 in
-- The two bundled restrictions at the concrete reference metric exceed the default.
/-- The reference metric is used only for the lift. The weighted coefficients
continue to use the metric at the original moving clock. -/
theorem native_completed_interior_lift {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) {X : Type*} [MetricSpace X] (G : Set X) :
    nativeCompletedInteriorLiftContract S G := by
  intro hS α a c T K K₀ m ha hα hc hg g μ hk h₀ hm hK hμ P J k hrow ht z hν τ β O ho hco hs κ ν σ F
  obtain ⟨U, W, hu, hw, hd, he⟩ := native_completed_conservative_pde S G hS α a c T K K₀ m
    ha hα hc hg hk h₀ hm hK hμ P J k hrow ht z hν β O ho hco hs
  refine ⟨U, W, hu, hw, hd, ?_, he⟩
  intro V hV hv hvs hvo Q P₁ σ₀
  obtain ⟨_, _, hl⟩ := native_interior_chart_lift (g a) β O ho hco hs V hV hv hvs hvo
  obtain ⟨w, _, hw₀, hw₁⟩ := hl 0 (c - a) (sub_pos.mpr ha) U W hd
  exact ⟨w, hw₀, hw₁⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_completed_interior_lift))

end DifferentialGeometry.PDE.RicciFlow
end
