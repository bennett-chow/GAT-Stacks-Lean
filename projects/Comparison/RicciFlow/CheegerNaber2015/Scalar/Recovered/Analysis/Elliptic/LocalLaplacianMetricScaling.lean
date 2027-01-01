/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Elliptic.LaplacianMeasureMetricScaling

/-! Local uniqueness identifies actual Laplacians for positively scaled metrics. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual compact smooth tests determine the local measure scaling when
the functions agree on the comparison domain and the metric is scaled. -/
theorem signedMeasure_restrict_smul_of_metric_scaling
    (g : SmoothRiemannianMetric I M) {c : ℝ} (hc : 0 < c)
    (f h : M → ℝ) {U : Set M} (hU : IsOpen U) (hfh : EqOn h f U)
    {σ τ : SignedMeasure M}
    (hσ : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      tsupport (φ : M → ℝ) ⊆ U →
      (∫ x, f x * ΔG g φ x ∂riemannianVolumeMeasure I M g) = ∫ᵛ x, φ x ∂<•σ)
    (hτ : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      tsupport (φ : M → ℝ) ⊆ U →
      (∫ x, h x * ΔG (scaleMetric c hc g) φ x
        ∂riemannianVolumeMeasure I M (scaleMetric c hc g)) = ∫ᵛ x, φ x ∂<•τ) :
    τ.restrict U = ((Real.sqrt c) ^ Module.finrank ℝ E * c⁻¹) • σ.restrict U := by
  rw [← VectorMeasure.restrict_smul]
  apply signedMeasure_restrict_eq_of_integral_eq_smooth_supported (I := I) hU
  intro φ hφ hs
  rw [← hτ φ hφ hs, ← signedMeasure_laplacian_scaleMetric g hc f σ hσ φ hφ hs]
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hx : x ∈ U
  · rw [hfh hx]
  · have hz : ΔG (scaleMetric c hc g) φ x = 0 := by
      change ΔG (scaleMetric c hc g) ⟨(φ : M → ℝ), φ.contMDiff⟩ x = 0
      rw [← laplacian_levi_eq (scaleMetric c hc g) φ.contMDiff x,
        laplacian_congr_of_eventuallyEq (LeviCivita (scaleMetric c hc g))
          (scaleMetric c hc g) φ.contMDiff.contMDiffAt contMDiffAt_const
          (notMem_tsupport_iff_eventuallyEq.mp (fun ht => hx (hs ht))), laplacian_const]
    rw [hz, mul_zero, mul_zero]
end DifferentialGeometry
