/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Elliptic.LocalLaplacianScaling
import DifferentialGeometry.Geometry.Operator.Scaling
import DifferentialGeometry.Geometry.Connection.LeviCivita.Scaling
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling

/-! Native distributional Laplacian measures under actual positive metric scaling. -/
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

/-- A native finite representative of the original local Laplacian becomes
the stated scalar multiple under metric scaling. The actual scaled volume and
scaled Levi-Civita Laplacian occur in the conclusion. -/
theorem signedMeasure_laplacian_scaleMetric
    (g : SmoothRiemannianMetric I M) {c : ℝ} (hc : 0 < c)
    (f : M → ℝ) {U : Set M} (σ : SignedMeasure M)
    (hσ : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      tsupport (φ : M → ℝ) ⊆ U →
      (∫ x, f x * ΔG g φ x ∂riemannianVolumeMeasure I M g) = ∫ᵛ x, φ x ∂<•σ) :
    ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      tsupport (φ : M → ℝ) ⊆ U →
      (∫ x, f x * ΔG (scaleMetric c hc g) φ x
        ∂riemannianVolumeMeasure I M (scaleMetric c hc g)) =
      ∫ᵛ x, φ x ∂<•(((Real.sqrt c) ^ Module.finrank ℝ E * c⁻¹) • σ) := by
  intro φ hφ hs
  have hconn : LeviCivita (scaleMetric c hc g) = LeviCivita g := lcConn_scaleMetric c hc g
  have hΔ (x : M) : ΔG (scaleMetric c hc g) φ x = c⁻¹ * ΔG g φ x := by
    change ΔG (scaleMetric c hc g) ⟨(φ : M → ℝ), φ.contMDiff⟩ x =
      c⁻¹ * ΔG g ⟨(φ : M → ℝ), φ.contMDiff⟩ x
    rw [← laplacian_levi_eq (scaleMetric c hc g) φ.contMDiff x,
      ← laplacian_levi_eq g φ.contMDiff x, hconn,
      laplacian_scaleMetric c hc (LeviCivita g) g
        ((gradientFun_contMDiffAt g φ.contMDiff.contMDiffAt).mdifferentiableAt (by simp))]
  rw [volume_scaleMetric, integral_smul_measure, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg c), smul_eq_mul,
    VectorMeasure.integral_smul_vectorMeasure, smul_eq_mul]
  have heq : (fun x => f x * ΔG (scaleMetric c hc g) φ x) =
      (fun x => c⁻¹ * (f x * ΔG g φ x)) := by
    funext x
    rw [hΔ]
    ring
  rw [heq, integral_const_mul, hσ φ hφ hs]
  ring
end DifferentialGeometry
