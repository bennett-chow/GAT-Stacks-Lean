/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.LocalHarmonicDistribution
import Mathlib.MeasureTheory.VectorMeasure.Integral

/-! Constructing the native Laplacian of a locally proportional function. -/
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

/-- A local multiple of a function has the explicitly scaled native Laplacian
representative. No candidate representative for the new function is required. -/
theorem signedMeasure_laplacian_of_eqOn_mul
    (g : SmoothRiemannianMetric I M) (f h : M → ℝ) (c : ℝ)
    {U : Set M} (hfh : EqOn h (fun x => c * f x) U) (σ : SignedMeasure M)
    (hσ : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      tsupport (φ : M → ℝ) ⊆ U →
      (∫ x, f x * ΔG g φ x ∂riemannianVolumeMeasure I M g) = ∫ᵛ x, φ x ∂<•σ) :
    ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      tsupport (φ : M → ℝ) ⊆ U →
      (∫ x, h x * ΔG g φ x ∂riemannianVolumeMeasure I M g) = ∫ᵛ x, φ x ∂<•(c • σ) := by
  intro φ hc hs
  rw [VectorMeasure.integral_smul_vectorMeasure, smul_eq_mul, ← hσ φ hc hs,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hx : x ∈ U
  · rw [hfh hx, mul_assoc]
  · have hz : ΔG g φ x = 0 := by
      change ΔG g ⟨(φ : M → ℝ), φ.contMDiff⟩ x = 0
      rw [← laplacian_levi_eq (I := I) g φ.contMDiff x,
        laplacian_congr_of_eventuallyEq (LeviCivita g) g φ.contMDiff.contMDiffAt
          contMDiffAt_const (notMem_tsupport_iff_eventuallyEq.mp (fun ht => hx (hs ht))),
        laplacian_const]
    rw [hz, mul_zero, mul_zero, mul_zero]
end DifferentialGeometry
