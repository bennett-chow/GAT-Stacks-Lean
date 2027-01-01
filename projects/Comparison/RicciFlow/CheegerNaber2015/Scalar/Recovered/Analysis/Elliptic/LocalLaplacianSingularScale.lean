/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.MeasureTheory.VariationSingularScale
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Elliptic.LocalLaplacianScaling
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Singular-scale invariance from actual local distributional identities and weights. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Positive local scaling of the actual functions preserves their singular
scale. Variation measures are identified by their distributional Laplacian
tests, and weighted masses use the same original Riemannian volume. Different
indices may have different positive factors. No identity of the measures is
assumed, and no estimate at the infimum is used. -/
theorem variationSingularScale_eq_of_local_laplacian_scaling
    {J : Type*} (g : SmoothRiemannianMetric I M)
    (f h : J → M → ℝ) (c : J → ℝ) (hc : ∀ j, 0 < c j)
    {U : Set M} (hU : IsOpen U) (hfh : ∀ j, EqOn (h j) (fun x => c j * f j x) U)
    (σ τ : J → SignedMeasure M)
    (hσ : ∀ j, ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      tsupport (φ : M → ℝ) ⊆ U →
      (∫ x, f j x * ΔG g φ x ∂riemannianVolumeMeasure I M g) = ∫ᵛ x, φ x ∂<•σ j)
    (hτ : ∀ j, ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      tsupport (φ : M → ℝ) ⊆ U →
      (∫ x, h j x * ΔG g φ x ∂riemannianVolumeMeasure I M g) = ∫ᵛ x, φ x ∂<•τ j)
    (B : ℝ → Set M) (δ R : ℝ)
    (hB : ∀ r, 0 ≤ r → r < R → MeasurableSet (B r) ∧ B r ⊆ U) :
    variationSingularScale B (fun j => (τ j).variation)
      (fun j => (riemannianVolumeMeasure I M g).withDensity
        (fun x => ENNReal.ofReal (h j x))) δ R =
    variationSingularScale B (fun j => (σ j).variation)
      (fun j => (riemannianVolumeMeasure I M g).withDensity
        (fun x => ENNReal.ofReal (f j x))) δ R := by
  let μ := riemannianVolumeMeasure I M g
  have hmass (r : ℝ) (hr : 0 ≤ r) (hrR : r < R) (j : J) :
      (μ.withDensity (fun x => ENNReal.ofReal (h j x))) (B r) =
        ENNReal.ofReal (c j) * (μ.withDensity (fun x => ENNReal.ofReal (f j x))) (B r) := by
    simp only [withDensity_apply _ (hB r hr hrR).1]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (hB r hr hrR).1] with x hx
    rw [hfh j ((hB r hr hrR).2 hx), ENNReal.ofReal_mul (hc j).le]
  have hvar (r : ℝ) (hr : 0 ≤ r) (hrR : r < R) (j : J) :
      (τ j).variation (B r) = ENNReal.ofReal (c j) * (σ j).variation (B r) :=
    variation_apply_eq_smul_of_local_laplacian g (f j) (h j) (hc j).le hU (hfh j)
      (hσ j) (hτ j) (hB r hr hrR).1 (hB r hr hrR).2
  have heq (r : ℝ) (hr : 0 ≤ r) (hrR : r < R) (j : J) :
      ENNReal.ofReal (r ^ 2) * (τ j).variation (B r) ≤
        ENNReal.ofReal δ * (μ.withDensity (fun x => ENNReal.ofReal (h j x))) (B r) ↔
      ENNReal.ofReal (r ^ 2) * (σ j).variation (B r) ≤
        ENNReal.ofReal δ * (μ.withDensity (fun x => ENNReal.ofReal (f j x))) (B r) := by
    rw [hvar r hr hrR j, hmass r hr hrR j,
      mul_left_comm (ENNReal.ofReal (r ^ 2)) (ENNReal.ofReal (c j)),
      mul_left_comm (ENNReal.ofReal δ) (ENNReal.ofReal (c j))]
    exact ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_ne_zero_iff.mpr (hc j))
      ENNReal.ofReal_ne_top
  unfold variationSingularScale
  congr 1
  ext s
  constructor
  · rintro ⟨hs, hh⟩
    exact ⟨hs, fun r hsr hrR j => (heq r (hs.trans hsr) hrR j).mp (hh r hsr hrR j)⟩
  · rintro ⟨hs, hh⟩
    exact ⟨hs, fun r hsr hrR j => (heq r (hs.trans hsr) hrR j).mpr (hh r hsr hrR j)⟩
end DifferentialGeometry
