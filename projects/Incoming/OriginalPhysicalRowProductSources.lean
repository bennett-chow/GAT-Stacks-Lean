/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativePhysicalRowProduct
import OriginalChartActionSources

/-! # Measurable chart paths on the original family -/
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

/-- One physical product is chosen before any chart.
The time path in each chart realizes the prescribed pullback. -/
def nativeCompletedChartPathContract {D : RealTimeInterval}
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
      let B := K₀ / (T - c) ^ m
      ∃ W : Lp ℝ 2 (τ.prod (μ a)), (∀ᵐ p ∂τ.prod (μ a), W p ∈ Icc 0 B) ∧
        (∀ᵐ r ∂τ, (fun x => W (r, x)) =ᵐ[μ a] (k (c - r) z : M → ℝ)) ∧
        ∀ (β : M) (O : Set Eucl), IsOpen O → IsCompact (closure O) →
          closure O ⊆ Chart.chartTargetEuclid (I := II) β →
          let κ := scalarHeatChartInverse (I := II) β
          let ν := (volume : Measure Eucl).restrict O
          ∃ u : Lp (Lp ℝ 2 ν) 2 τ,
            ∀ᵐ r ∂τ, (u r : Eucl → ℝ) =ᵐ[ν] fun y => k (c - r) z (κ y)

/-- Use the same reference product as in the weak equation. Pass to the
chart only after the physical scalar has been identified. -/
theorem native_completed_chart_path {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) {X : Type*} [MetricSpace X] (G : Set X) :
    nativeCompletedChartPathContract S G := by
  intro hS α a c T K K₀ m ha hα hc hg g μ hk h₀ hm hK hμ P J k hrow ht z hν τ B
  let ν := fun t => nativeRowMeasure (μ t) (k t z)
  have hd (s : ℝ) (hs : s ∈ Ico a T) :
      ν s ≤ ENNReal.ofReal (K₀ / (T - s) ^ m) • μ s := by
    rw [← withDensity_const]
    exact withDensity_mono (((hrow s hs).1 z).1.mono fun _ hx => ENNReal.ofReal_le_ofReal hx.2)
  obtain ⟨v, U, _, hv, hu, _⟩ := native_completed_product S hS a T K K₀ m ν P hk h₀.le hm hμ
    (fun t h => hK t (Ioo_subset_Ico_self h)) hν ht hd c ⟨ha, hc⟩
  have hr : Icc a c ⊆ D.regular :=
    fun _ h => hg.1 ⟨hα.trans_le h.1, h.2.trans_lt hc⟩
  have hgap := sub_pos.mpr hc
  have hB : 0 ≤ B := div_nonneg h₀.le (Real.rpow_nonneg hgap.le _)
  have hb (s : ℝ) (hs : s ∈ Icc a c) :
      (∀ᵐ x ∂μ s, 0 ≤ k s z x ∧ k s z x ≤ B) ∧ (∫ x, k s z x ∂μ s) = 1 := by
    have hle : K₀ / (T - s) ^ m ≤ B := div_le_div_of_nonneg_left h₀.le
      (Real.rpow_pos_of_pos hgap _) (Real.rpow_le_rpow hgap.le (sub_le_sub_left hs.2 T) hm)
    have hh := (hrow s ⟨hs.1, hs.2.trans_lt hc⟩).1 z
    exact ⟨hh.1.mono fun _ hx => ⟨hx.1, hx.2.trans hle⟩, hh.2.1⟩
  obtain ⟨W, hw, he⟩ := (native_physical_row_product S hS a c B ha hr hB hμ (fun s => k s z)
    v U hb (fun r h => (hv r h).2.2) hu).2
  refine ⟨W, hw, he, ?_⟩
  intro β O ho hco hs κ σ
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let : SecondCountableTopology (Lp ℝ 2 (μ a)) := Lp.SecondCountableTopology
  let R := chartRestrictionLp (g a) β ho.measurableSet hco hs 2
  let V := Lp.curry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) W
  refine ⟨R.compLpL 2 τ V, ?_⟩
  filter_upwards [R.coeFn_compLpL V, Lp.curry_coeFn (𝕜 := ℝ) (by norm_num) W,
    he] with r hr' hv' he'
  rw [hr']
  exact (chartRestrictionLp_coeFn (g a) β ho.measurableSet hco hs 2 (V r)).trans
    (ae_chartInverse_of_ae (g a) β ho.measurableSet hco hs (hv'.trans he'))

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_completed_chart_path))

end DifferentialGeometry.PDE.RicciFlow
end
