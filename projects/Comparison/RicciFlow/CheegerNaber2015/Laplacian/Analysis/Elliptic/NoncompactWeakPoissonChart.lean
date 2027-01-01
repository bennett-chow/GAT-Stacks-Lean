/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.NoncompactChartIntegral
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.NoncompactChartSobolev
import DifferentialGeometry.Analysis.Integration.L2.CompactSupport

/-! Coordinate flux of the same intrinsic weak Poisson solution. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology BigOperators
namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.MetricExtension DeGiorgi
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "V" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- The actual intrinsic weak Poisson equation becomes the divergence equation
for the metric's own density-weighted inverse coefficients. -/
theorem HasWeakRiemannianGradLp.hasWeakDiv_chart_poisson
    {g : SmoothRiemannianMetric I M} {u F : M → ℝ} {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (hF : MemLp F 2 (riemannianVolumeMeasure I M g))
    {D : Set M}
    (hweak : ∀ f : compactlySupportedSmoothFunctions I M,
      tsupport (f.val : M → ℝ) ⊆ D →
      (∫ x, g.inner x (G x) (gradFun g f.val x) ∂riemannianVolumeMeasure I M g) =
        ∫ x, F x * f.val x ∂riemannianVolumeMeasure I M g)
    (a : M) {Ω : Set V} (hΩT : Ω ⊆ Chart.chartTargetEuclid (I := I) a)
    (hΩD : ∀ y ∈ Ω, (extChartAt I a).symm ((toEuclidean (E := E)).symm y) ∈ D) :
    HasWeakDiv (fun y => -(densityOnEuclid g a y * Chart.chartPushedRaw I a F y))
      (fun y => matMulE (fun i j => weightedInvGramOnEuclid g a i j y)
        (WithLp.toLp 2 (fun i => Chart.chartPushedRaw I a
          (fun x => g.inner x (G x) (chartBasisVecFiber a i x)) y))) Ω := by
  intro ψ hψ hψc hψs
  have hψT := hψs.trans hΩT
  let φ := Chart.chartPullback I a ψ
  have hφ : ContMDiff I 𝓘(ℝ) ∞ φ := Chart.chartPullback_contMDiff a hψ hψc hψT
  obtain ⟨hφc, hφT⟩ := compact_chart_pullback_support a hψc hψT
  have hφD : tsupport φ ⊆ D := by
    intro x hx
    obtain ⟨z, ⟨y, hy, rfl⟩, rfl⟩ := Chart.tsupport_chartPullback_subset a hψc hψT hx
    exact hΩD y (hψs hy)
  let f : compactlySupportedSmoothFunctions I M := ⟨⟨φ, hφ⟩, hφc⟩
  have hw := hweak f hφD
  change (∫ x, g.inner x (G x) (gradFun g φ x) ∂riemannianVolumeMeasure I M g) =
    ∫ x, F x * φ x ∂riemannianVolumeMeasure I M g at hw
  have hgradc := hasCompactSupport_grad_g g ⟨φ, hφ⟩ hφc
  have hlefti : Integrable (fun x => g.inner x (G x) (gradFun g φ x))
      (riemannianVolumeMeasure I M g) :=
    hG.pairing_integrable_compact hGn (gradG g ⟨φ, hφ⟩) hgradc
  have hlefts : tsupport (fun x => g.inner x (G x) (gradFun g φ x)) ⊆ tsupport φ := by
    apply closure_minimal _ (isClosed_tsupport φ)
    intro x hx
    by_contra hn
    have hz : gradFun g φ x = 0 := by
      by_contra hne
      exact hn (support_gradFun_subset g φ hne)
    apply hx
    change g.inner x (G x) (gradFun g φ x) = 0
    rw [hz, map_zero]
  have hleftc : HasCompactSupport (fun x => g.inner x (G x) (gradFun g φ x)) :=
    hφc.of_isClosed_subset (isClosed_tsupport _) hlefts
  let : IsLocallyFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hrighti : Integrable (fun x => F x * φ x) (riemannianVolumeMeasure I M g) :=
    hF.integrable_mul (hφ.continuous.memLp_of_hasCompactSupport (p := 2) hφc)
  have hrights : tsupport (fun x => F x * φ x) ⊆ tsupport φ := tsupport_mul_subset_right
  have hrightc : HasCompactSupport (fun x => F x * φ x) :=
    hφc.of_isClosed_subset (isClosed_tsupport _) hrights
  rw [integral_eq_euclidean_chart_of_compact_support g a hlefti hleftc
    (hlefts.trans hφT), integral_eq_euclidean_chart_of_compact_support g a hrighti
      hrightc (hrights.trans hφT)] at hw
  let L : V → ℝ := fun y => ∑ i : Fin (Module.finrank ℝ E),
    (∑ j : Fin (Module.finrank ℝ E), weightedInvGramOnEuclid g a i j y *
      Chart.chartPushedRaw I a (fun x => g.inner x (G x) (chartBasisVecFiber a j x)) y) *
        fderiv ℝ ψ y (EuclideanSpace.single i 1)
  let R : V → ℝ := fun y => densityOnEuclid g a y * Chart.chartPushedRaw I a F y * ψ y
  have hle : (∫ y in Chart.chartTargetEuclid (I := I) a,
      densityOnEuclid g a y * Chart.chartPushedRaw I a
        (fun x => g.inner x (G x) (gradFun g φ x)) y) =
      ∫ y in Chart.chartTargetEuclid (I := I) a, L y := by
    apply setIntegral_congr_fun (Chart.chartTargetEuclid_isOpen a).measurableSet
    intro y hy
    dsimp only
    rw [Chart.chartPushedRaw_apply_of_mem a _ hy]
    exact chart_pullback_pairing_flux g a hψ hψc hψT hy G
  have hre : (∫ y in Chart.chartTargetEuclid (I := I) a,
      densityOnEuclid g a y * Chart.chartPushedRaw I a (fun x => F x * φ x) y) =
      ∫ y in Chart.chartTargetEuclid (I := I) a, R y := by
    apply setIntegral_congr_fun (Chart.chartTargetEuclid_isOpen a).measurableSet
    intro y hy
    have hz := toEuclidean_symm_mem_target hy
    have hx : (extChartAt I a).symm ((toEuclidean (E := E)).symm y) ∈
        (chartAt H a).source := by
      simpa only [extChartAt_source] using (extChartAt I a).map_target hz
    dsimp only
    change _ = densityOnEuclid g a y * Chart.chartPushedRaw I a F y * ψ y
    rw [Chart.chartPushedRaw_apply_of_mem a _ hy, Chart.chartPushedRaw_apply_of_mem a F hy]
    change _ * (_ * Chart.chartPullback I a ψ _) = _
    rw [Chart.chartPullback_apply_of_mem a ψ hx, (extChartAt I a).right_inv hz,
      ContinuousLinearEquiv.apply_symm_apply, mul_assoc]
  have hlΩ : (∫ y in Chart.chartTargetEuclid (I := I) a, L y) = ∫ y in Ω, L y := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (Chart.chartTargetEuclid_isOpen a).measurableSet hΩT
    intro y hy
    have hn : y ∉ tsupport ψ := fun h => hy.2 (hψs h)
    simp only [L, fderiv_of_notMem_tsupport ℝ hn, zero_apply,
      mul_zero, Finset.sum_const_zero]
  have hrΩ : (∫ y in Chart.chartTargetEuclid (I := I) a, R y) = ∫ y in Ω, R y := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (Chart.chartTargetEuclid_isOpen a).measurableSet hΩT
    intro y hy
    have hn : y ∉ tsupport ψ := fun h => hy.2 (hψs h)
    simp only [R, image_eq_zero_of_notMem_tsupport hn, mul_zero]
  rw [hle, hre, hlΩ, hrΩ] at hw
  simpa only [L, R, matMulE, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
    neg_mul, integral_neg, neg_neg] using hw
end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
