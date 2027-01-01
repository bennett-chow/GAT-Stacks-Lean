/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Integration.LocalSignedMeasureExt
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.LocalHarmonicDistribution

/-! Local uniqueness identifies the scaling of actual distributional Laplacian measures. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Locally proportional functions have proportionally scaled actual signed
distributional Laplacians. Equality is obtained from smooth test identities;
the measures themselves are not assumed proportional. -/
theorem signedMeasure_restrict_smul_of_local_laplacian
    (g : SmoothRiemannianMetric I M) (f h : M → ℝ) (c : ℝ)
    {U : Set M} (hU : IsOpen U) (hfh : EqOn h (fun x => c * f x) U)
    {σ τ : SignedMeasure M}
    (hσ : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      tsupport (φ : M → ℝ) ⊆ U →
      (∫ x, f x * ΔG g φ x ∂riemannianVolumeMeasure I M g) = ∫ᵛ x, φ x ∂<•σ)
    (hτ : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      tsupport (φ : M → ℝ) ⊆ U →
      (∫ x, h x * ΔG g φ x ∂riemannianVolumeMeasure I M g) = ∫ᵛ x, φ x ∂<•τ) :
    τ.restrict U = c • σ.restrict U := by
  rw [← VectorMeasure.restrict_smul]
  apply signedMeasure_restrict_eq_of_integral_eq_smooth_supported (I := I) hU
  intro φ hφ hs
  rw [← hτ φ hφ hs, VectorMeasure.integral_smul_vectorMeasure, smul_eq_mul,
    ← hσ φ hφ hs, ← integral_const_mul]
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

/-- The preceding identity scales total variation on every measurable subset
of the original open domain, including subsets containing singular mass. -/
theorem variation_apply_eq_smul_of_local_laplacian
    (g : SmoothRiemannianMetric I M) (f h : M → ℝ) {c : ℝ} (hc : 0 ≤ c)
    {U : Set M} (hU : IsOpen U) (hfh : EqOn h (fun x => c * f x) U)
    {σ τ : SignedMeasure M}
    (hσ : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      tsupport (φ : M → ℝ) ⊆ U →
      (∫ x, f x * ΔG g φ x ∂riemannianVolumeMeasure I M g) = ∫ᵛ x, φ x ∂<•σ)
    (hτ : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      tsupport (φ : M → ℝ) ⊆ U →
      (∫ x, h x * ΔG g φ x ∂riemannianVolumeMeasure I M g) = ∫ᵛ x, φ x ∂<•τ)
    {S : Set M} (hS : MeasurableSet S) (hSU : S ⊆ U) :
    τ.variation S = ENNReal.ofReal c * σ.variation S := by
  have he := congrArg (fun s : SignedMeasure M => s.variation S)
    (signedMeasure_restrict_smul_of_local_laplacian g f h c hU hfh hσ hτ)
  have hn : (‖c‖₊ : ℝ≥0∞) = ENNReal.ofReal c := by
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg hc]
  simpa only [VectorMeasure.variation_restrict hU.measurableSet,
    VectorMeasure.variation_smul, Measure.smul_apply, Measure.restrict_apply hS,
    Set.inter_eq_left.mpr hSU, ENNReal.smul_def, smul_eq_mul, hn] using he
end DifferentialGeometry
