/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap
import RicciFlow.Analysis.Sobolev.ScalarRelativeCompactCoreLaplacian

/-! # Native scalar Green identity in actual chart coordinates -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology InnerProductSpace ENNReal
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- Physical Laplacian pairing equals the actual chart flux for every completed H1 input. -/
def nativeScalarChartGreenContract (q h : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q h C) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) : Prop :=
  ∀ (φ : Eucl → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
    let ψ := Chart.chartPullback I α φ
    ∃ hψ : ContMDiff I 𝓘(ℝ) ∞ ψ, ∃ _hcψ : HasCompactSupport ψ,
    ∃ hΔ : MemLp (ΔG h ⟨ψ, hψ⟩) 2 (riemannianVolumeMeasure I M h),
      tsupport ψ ⊆ (chartAt H α).source ∧
      ∀ v : TensorH1Compl q 0 0,
        let flux := fun y => ∑ i, ∑ j, weightedInvGramOnEuclid h α i j y *
          scalarChartPartial q α hO hOc hOs i v y * fderiv ℝ φ y (EuclideanSpace.single j 1)
        Integrable flux (volume.restrict O) ∧
        ⟪scalarH1ToL2 h (scalarH1MetricEquiv q h hb v), hΔ.toLp (ΔG h ⟨ψ, hψ⟩)⟫_ℝ =
          -(∫ y in O, flux y)

open private chartPullback_support from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap
open private scalarChartPartial_metric chart_gradient_pairing native_energy_supported_chart
  chart_pullback_zero_off_domain from RicciFlow.Analysis.Sobolev.ScalarWeakBoundarySpatialBootstrap

/-- Green conversion for the actual transported completion and compact chart test. -/
theorem native_scalar_chart_green (q h : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q h C) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) :
    nativeScalarChartGreenContract q h hb α hO hOc hOs := by
  intro φ hφ hφc hφs ψ
  have ht : tsupport φ ⊆ Chart.chartTargetEuclid (I := I) α :=
    hφs.trans (subset_closure.trans hOs)
  have hψ : ContMDiff I 𝓘(ℝ) ∞ ψ := Chart.chartPullback_contMDiff α hφ hφc ht
  obtain ⟨hcψ, hsψ⟩ := chartPullback_support α hφc ht
  obtain ⟨hΔ, hgreen⟩ := scalarMinimalEnergy_compact_laplacian h ⟨ψ, hψ⟩ hcψ
  refine ⟨hψ, hcψ, hΔ, hsψ, ?_⟩
  intro v flux
  let w := scalarH1MetricEquiv q h hb v
  let b := smoothToTensorH1Compl h 0 0
    (⟨SmoothCcTensor.ofScalar h ψ hψ hcψ⟩ : SmoothCcTensorH1 h 0 0)
  have hbψ : scalarH1ToL2 h b =ᵐ[riemannianVolumeMeasure I M h] ψ := by
    rw [scalarH1ToL2_smoothToTensorH1Compl]
    simpa only [SmoothCcTensor.scalar0_ofScalar] using
      (SmoothCcTensor.memLp_scalar0 h (SmoothCcTensor.ofScalar h ψ hψ hcψ) 2).coeFn_toLp
  have hz : ∀ᵐ x ∂riemannianVolumeMeasure I M h,
      x ∉ ((chartAt H α).source ∩ (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O) →
        scalarH1ToL2 h b x = 0 := by
    filter_upwards [hbψ] with x hx hn
    exact hx.trans (chart_pullback_zero_off_domain α hφs x hn)
  have hpart (j) : (scalarChartPartial h α hO hOc hOs j b : Eucl → ℝ)
      =ᵐ[volume.restrict O] fun y => fderiv ℝ φ y (EuclideanSpace.single j 1) := by
    rw [scalarChartPartial_apply_core]
    simpa only [SmoothCcTensor.scalar0_ofScalar, ψ,
      Chart.chartPushedRaw_chartPullback α ht] using
      scalarChartPartialCore_coeFn h α hO hOc hOs j
        (⟨SmoothCcTensor.ofScalar h ψ hψ hcψ⟩ : SmoothCcTensorH1 h 0 0)
  have heq : (fun y => ∑ i, ∑ j, weightedInvGramOnEuclid h α i j y *
      scalarChartPartial h α hO hOc hOs i b y *
      scalarChartPartial h α hO hOc hOs j w y) =ᵐ[volume.restrict O] flux := by
    filter_upwards [ae_all_iff.mpr hpart, ae_restrict_mem hO.measurableSet] with y hy hyO
    simp only [hy, w, scalarChartPartial_metric q h hb, flux]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [weightedInvGramOnEuclid_symm_of_mem h α j i (hOs (subset_closure hyO))]
    ring
  have he := (native_energy_supported_chart h α hO hOc hOs b w hz).trans
    (integral_congr_ae heq)
  refine ⟨(chart_gradient_pairing h α hO hOc hOs b w).1.congr heq, ?_⟩
  have hg := hgreen w
  change scalarMinimalEnergy h b w = -⟪hΔ.toLp (ΔG h ⟨ψ, hψ⟩), scalarH1ToL2 h w⟫_ℝ at hg
  rw [real_inner_comm] at hg
  change ⟪scalarH1ToL2 h w, hΔ.toLp (ΔG h ⟨ψ, hψ⟩)⟫_ℝ = _
  linarith only [he, hg]

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
