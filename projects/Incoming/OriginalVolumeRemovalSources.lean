/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeVolumeRemoval
import OriginalInteriorChartLiftSources

/-! # Curvature source of the prescribed completed density on the original family -/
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

/-- In reverse time the physical density has source minus scalar curvature
times the density. Both weak formulations use the same witnesses. -/
def nativeCompletedCurvatureSourceContract {D : RealTimeInterval}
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
        let ρ := fun p : ℝ × Eucl => densityOnEuclid (g (c - p.1)) β p.2
        let A := fun i j (p : ℝ × Eucl) => weightedInvGramOnEuclid (g (c - p.1)) β i j p.2
        let R := fun p : ℝ × Eucl => metricScalarAt (g (c - p.1)) (κ p.2)
        ∃ (U H₀ : Lp ℝ 2 σ) (D : Fin (Module.finrank ℝ E) → Lp ℝ 2 σ),
          (∀ᵐ r ∂τ, (fun y => U (r, y)) =ᵐ[ν] F r) ∧
          (∀ i, HasProductWeakDerivative σ (Ioo 0 (c - a) ×ˢ O) (D i) U (some i)) ∧
          (H₀ =ᵐ[σ] fun p => -R p * U p) ∧
          (∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
            tsupport φ ⊆ Ioo 0 (c - a) ×ˢ O →
            (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂σ) =
              (∑ i, ∑ j, ∫ p, A i j p * D i p *
                fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂σ) -
                ∫ p, (ρ p * H₀ p + fderiv ℝ ρ p (1, 0) * U p) * φ p ∂σ) ∧
          ∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
            tsupport φ ⊆ Ioo 0 (c - a) ×ˢ O →
            (∫ p, U p * fderiv ℝ φ p (1, 0) ∂σ) =
              (∑ i, ∑ j, ∫ p, A i j p * D i p *
                fderiv ℝ (fun z => φ z / ρ z) p (0, EuclideanSpace.single j 1) ∂σ) -
                ∫ p, H₀ p * φ p ∂σ

open private chart_density_smooth chart_weighted_smooth from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryChartEquation
open private reversedInterval reversed_metric_smooth reversed_chart_density_derivative
  chart_scalar_continuous from
  RicciFlow.Geometry.Flow.RicciFlow.NativeReversedScalarChartNormalization
open private compact_product_memLp_top from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryInteriorRegularity
open private product_measure_ae_interior coefficient_test_integrable from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap

/-- Reversed volume has positive scalar curvature sign. Consequently the
normalized weak equation of the physical density has source minus R times U. -/
theorem native_completed_curvature_source {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) {X : Type*} [MetricSpace X] (G : Set X) :
    nativeCompletedCurvatureSourceContract S G := by
  intro hS α a c T K K₀ m ha hα hc hg g μ hk h₀ hm hK hμ P J k hrow ht z hν τ β O ho hco hs κ ν σ F
    ρ A R
  obtain ⟨U, W, hu, _, hd, he⟩ := native_completed_conservative_pde S G hS α a c T K K₀ m
    ha hα hc hg hk h₀ hm hK hμ P J k hrow ht z hν β O ho hco hs
  have hrev := reversed_metric_smooth S hS c
  have hr : Icc 0 (c - a) ⊆ (reversedInterval D c).regular := by
    intro r h
    exact hg.1 ⟨hα.trans_le (le_sub_comm.mpr h.2), (sub_le_self c h.1).trans_lt hc⟩
  have hR : MemLp R ∞ σ := compact_product_memLp_top ho.measurableSet hco
    ((chart_scalar_continuous hrev β hs).mono (Set.prod_mono hr Subset.rfl))
  have hF : MemLp (fun p => -R p * U p) 2 σ := hR.neg.fun_mul (Lp.memLp U)
  let L := hF.toLp _
  have hL : L =ᵐ[σ] fun p => -R p * U p := hF.coeFn_toLp
  let Ω := Ioo 0 (c - a) ×ˢ O
  have hsub := Set.prod_mono (Ioo_subset_Icc_self.trans hr) (subset_closure.trans hs)
  have hρ : ContDiffOn ℝ ∞ ρ Ω :=
    (chart_density_smooth hrev β (subset_closure.trans hs)).mono
      (Set.prod_mono (Ioo_subset_Icc_self.trans hr) Subset.rfl)
  have htρ (p : ℝ × Eucl) (hp : p ∈ Ω) : fderiv ℝ ρ p (1, 0) = R p * ρ p := by
    have hh := (hρ.differentiableOn (by simp) p hp).differentiableAt
      ((isOpen_Ioo.prod ho).mem_nhds hp)
    have h := hh.hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
    exact h.unique (reversed_chart_density_derivative S hS c p.1 (hsub hp).1 β (hsub hp).2)
  suffices hw : ∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω →
      (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂σ) =
        (∑ i, ∑ j, ∫ p, A i j p * W i p * fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂σ) -
          ∫ p, (ρ p * L p + fderiv ℝ ρ p (1, 0) * U p) * φ p ∂σ by
    exact ⟨U, L, W, hu, hd, hL, hw, native_volume_removal _ _ hrev 0 (c - a) hr
      β O ho hco hs U L W hw⟩
  intro φ hp hpc hps
  have hz : (∫ p, (ρ p * L p + fderiv ℝ ρ p (1, 0) * U p) * φ p ∂σ) = 0 := by
    refine (integral_congr_ae (g := fun _ => (0 : ℝ)) ?_).trans (integral_zero _ _)
    filter_upwards [hL, product_measure_ae_interior (a := 0) (b := c - a) ho.measurableSet]
      with p h hp'
    rw [h, htρ p hp']
    ring
  rw [hz, sub_zero]
  refine (he φ hp hpc hps).2.2.trans ?_
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [Finset.sum_mul]
  apply integral_finsetSum
  intro i _
  have hA : ContinuousOn (A i j) Ω :=
    (chart_weighted_smooth hrev β hs i j).continuousOn.mono
      (Set.prod_mono (Ioo_subset_Icc_self.trans hr) subset_closure)
  exact coefficient_test_integrable (isOpen_Ioo.prod ho)
    ((Lp.memLp (W i)).locallyIntegrable (by norm_num)) hA
    ((hp.continuous_fderiv (by simp)).clm_apply continuous_const)
    (hpc.fderiv_apply ℝ _) ((tsupport_fderiv_apply_subset ℝ _).trans hps)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms
  native_completed_curvature_source))

end DifferentialGeometry.PDE.RicciFlow
end
