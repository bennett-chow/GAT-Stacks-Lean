/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Integration.LocalSignedMeasureExt
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.LocalizedLaplacianVariation

/-! Compatibility of actual signed cutoff Laplacians on their common regions. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Two actual cutoff Laplacian measures of the same function agree on every
open set where their cutoffs agree, in particular where both cutoffs equal one. -/
theorem signedMeasure_restrict_eq_of_cutoff_laplacian
    (g : SmoothRiemannianMetric I M) (u : M → ℝ) (η θ : C^∞⟮I, M; ℝ⟯)
    {σ τ : SignedMeasure M} {U : Set M} (hU : IsOpen U)
    (hηθ : EqOn (η : M → ℝ) (θ : M → ℝ) U)
    (hσ : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      (∫ᵛ x, φ x ∂<•σ) = ∫ x, u x * ΔG g (η * φ) x ∂riemannianVolumeMeasure I M g)
    (hτ : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      (∫ᵛ x, φ x ∂<•τ) = ∫ x, u x * ΔG g (θ * φ) x ∂riemannianVolumeMeasure I M g) :
    σ.restrict U = τ.restrict U := by
  apply signedMeasure_restrict_eq_of_integral_eq_smooth_supported (I := I) hU
  intro φ hφ hs
  have hp : η * φ = θ * φ := by
    ext x
    change η x * φ x = θ x * φ x
    by_cases hx : x ∈ U
    · rw [hηθ hx]
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))]
      simp only [mul_zero]
  rw [hσ φ hφ, hτ φ hφ, hp]
end DifferentialGeometry
