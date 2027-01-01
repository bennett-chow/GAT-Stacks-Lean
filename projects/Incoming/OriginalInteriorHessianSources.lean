/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeInteriorHessian
import OriginalVolumeRemovalSources

/-! # Strong interior equation of the prescribed completed density on the original family -/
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

/-- The prescribed completed density has weak second spatial partials and a
weak time derivative satisfying the strong equation on smaller cylinders. -/
def nativeCompletedHessianContract {D : RealTimeInterval}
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
        ∀ l u : ℝ, 0 < l → l < u → u < c - a →
        ∀ V : Set Eucl, IsOpen V → closure V ⊆ O →
        let σ₀ := (volume.restrict (Icc l u)).prod (volume.restrict V)
        let κ := scalarHeatChartInverse (I := II) β
        let ν := (volume : Measure Eucl).restrict O
        let σ := τ.prod ν
        let F := fun r y => k (c - r) z (κ y)
        let ρ := fun p : ℝ × Eucl => densityOnEuclid (g (c - p.1)) β p.2
        let A := fun i j (p : ℝ × Eucl) => weightedInvGramOnEuclid (g (c - p.1)) β i j p.2
        let R := fun p : ℝ × Eucl => metricScalarAt (g (c - p.1)) (κ p.2)
        ∃ (U H₀ : Lp ℝ 2 σ) (D : Fin (Module.finrank ℝ E) → Lp ℝ 2 σ),
          (∀ᵐ r ∂τ, (fun y => U (r, y)) =ᵐ[ν] F r) ∧
          (∀ i, HasProductWeakDerivative σ (Ioo 0 (c - a) ×ˢ O) (D i) U (some i)) ∧
          (H₀ =ᵐ[σ] fun p => -R p * U p) ∧
          ∃ (B : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Lp ℝ 2 σ₀) (L : Lp ℝ 2 σ₀),
            (∀ i j, HasProductWeakDerivative σ₀ (Ioo l u ×ˢ V) (B i j) (D i) (some j)) ∧
            HasProductWeakDerivative σ₀ (Ioo l u ×ˢ V) L U none ∧
            L =ᵐ[σ₀] fun p => (ρ p)⁻¹ * (∑ i, ∑ j, (A i j p * B i j p +
              fderiv ℝ (fun y => A i j (p.1, y)) p.2 (EuclideanSpace.single j 1) * D i p))
                + -R p * U p

open private reversedInterval reversed_metric_smooth from
  RicciFlow.Geometry.Flow.RicciFlow.NativeReversedScalarChartNormalization

/-- The product derivatives of the same completed row satisfy the
reversed equation with reaction term minus the scalar curvature times U. -/
theorem native_completed_hessian {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) {X : Type*} [MetricSpace X] (G : Set X) :
    nativeCompletedHessianContract S G := by
  intro hS α a c T K K₀ m ha hα hc hg g μ hk h₀ hm hK hμ P J k hrow ht z hν τ β O ho hco hs
    l u hl hlu hu' V hV hVO σ₀ κ ν σ F ρ A R
  obtain ⟨U, H₀, W, hu, hd, hsr, hw, _⟩ := native_completed_curvature_source S G hS α a c T K K₀ m
    ha hα hc hg hk h₀ hm hK hμ P J k hrow ht z hν β O ho hco hs
  have hrev := reversed_metric_smooth S hS c
  have hr : Icc 0 (c - a) ⊆ (reversedInterval D c).regular := by
    intro r h
    exact hg.1 ⟨hα.trans_le (le_sub_comm.mpr h.2), (sub_le_self c h.1).trans_lt hc⟩
  obtain ⟨_, _, hh⟩ := native_interior_hessian _ _ hrev 0 (c - a) hr β O ho hco hs
    l u hl hlu hu' V hV hVO
  obtain ⟨B, L, _, hb, hL, he⟩ := hh U H₀ W hd hw
  refine ⟨U, H₀, W, hu, hd, hsr, B, L, hb, hL, ?_⟩
  have hle : σ₀ ≤ σ := Measure.prod_mono
    (Measure.restrict_mono (Icc_subset_Icc hl.le hu'.le) le_rfl)
    (Measure.restrict_mono (subset_closure.trans hVO) le_rfl)
  filter_upwards [he, ae_mono hle hsr] with p h hp
  exact h.trans (congrArg (_ + ·) hp)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_completed_hessian))

end DifferentialGeometry.PDE.RicciFlow
end
