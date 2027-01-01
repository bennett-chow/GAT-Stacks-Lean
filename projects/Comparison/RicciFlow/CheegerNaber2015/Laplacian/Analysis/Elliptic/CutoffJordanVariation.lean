/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Integration.LocalJordanComparison
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.CutoffLaplacianCompatibility

/-! The actual entire-domain variation is controlled by compact cutoff representatives. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff
namespace DifferentialGeometry
open Geometry.Operator Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Any finite cutoff Laplacian bounds the variation of the actual whole-domain
Jordan pair on an open set where the cutoff equals one. -/
theorem jordan_variation_restrict_eq_and_le_cutoff_laplacian
    (g : SmoothRiemannianMetric I M) (q : M → ℝ)
    {P N : Measure M} [P.Regular] [N.Regular] (hPN : P ⟂ₘ N)
    (hpair : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      (∫ x, q x * ΔG g φ x ∂riemannianVolumeMeasure I M g) =
        (∫ x, φ x ∂P) - ∫ x, φ x ∂N)
    (η : C^∞⟮I, M; ℝ⟯) {A : Set M} (hA : IsOpen A)
    (hη : EqOn (η : M → ℝ) (fun _ => 1) A) {σ : SignedMeasure M}
    (hσ : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      (∫ᵛ x, φ x ∂<•σ) = ∫ x, q x * ΔG g (η * φ) x ∂riemannianVolumeMeasure I M g) :
    (P + N).restrict A = σ.variation.restrict A ∧ (P + N) A ≤ σ.variation univ := by
  have he : (P + N).restrict A = σ.variation.restrict A := by
    apply jordan_sum_restrict_eq_signed_variation_of_integral_eq (I := I) hPN hA
    intro φ hφ hs
    have hp : η * φ = φ := by
      ext x
      change η x * φ x = φ x
      by_cases hx : x ∈ A
      · rw [hη hx, one_mul]
      · rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), mul_zero]
    rw [← hpair φ hφ, hσ φ hφ, hp]
  refine ⟨he, ?_⟩
  have hm := congrArg (fun μ : Measure M => μ univ) he
  simp only [Measure.restrict_apply_univ] at hm
  rw [hm]
  exact measure_mono (subset_univ _)
end DifferentialGeometry
