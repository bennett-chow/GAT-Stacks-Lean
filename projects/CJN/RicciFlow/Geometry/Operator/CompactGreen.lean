/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green.Identities
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification

/-! Compact-test Green identities for the actual unbundled Levi-Civita Laplacian. -/

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.Operator
open DifferentialGeometry Geometry.Connection Geometry.Operator Integral.Measure
  Integral.DivergenceTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [SigmaCompactSpace M] in
/-- The raw Laplacian of a smooth scalar function is continuous. -/
theorem laplacian_continuous (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    Continuous (laplacian (LeviCivita g) g f) := by
  have he : laplacian (LeviCivita g) g f = ΔG g ⟨f, hf⟩ := funext (laplacian_levi_eq g hf)
  rw [he]
  exact (Δ_g_contMDiff g ⟨f, hf⟩).continuous

omit [SigmaCompactSpace M] in
/-- The Laplacian does not destroy compact support. -/
theorem laplacian_hasCompactSupport (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f) :
    HasCompactSupport (laplacian (LeviCivita g) g f) := by
  have he : laplacian (LeviCivita g) g f = ΔG g ⟨f, hf⟩ := funext (laplacian_levi_eq g hf)
  rw [he]
  exact hasCompactSupport_divergence_g g (hasCompactSupport_grad_g g ⟨f, hf⟩ hc)

/-- Green's second identity with one compactly supported test function.
Both real integrals are justified by continuity and compact support. -/
theorem integral_compact_mul_laplacian (g : SmoothRiemannianMetric I M)
    {φ f : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hc : HasCompactSupport φ) :
    (∫ y, φ y * laplacian (LeviCivita g) g f y ∂riemannianVolumeMeasure I M g) =
      ∫ y, f y * laplacian (LeviCivita g) g φ y ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hleft : Integrable (fun y => φ y * laplacian (LeviCivita g) g f y) μ :=
    (hφ.continuous.mul (laplacian_continuous g hf)).integrable_of_hasCompactSupport hc.mul_right
  have hright : Integrable (fun y => f y * laplacian (LeviCivita g) g φ y) μ :=
    (hf.continuous.mul (laplacian_continuous g hφ)).integrable_of_hasCompactSupport
      (laplacian_hasCompactSupport g hφ hc).mul_left
  have hgreen := green_second_identity_of_hasCompactSupport g hφ hf (Or.inl hc)
  have heq : (fun y => φ y * ΔG g ⟨f, hf⟩ y - f y * ΔG g ⟨φ, hφ⟩ y) =
      (fun y => φ y * laplacian (LeviCivita g) g f y -
        f y * laplacian (LeviCivita g) g φ y) := by
    funext y
    rw [laplacian_levi_eq g hf, laplacian_levi_eq g hφ]
  rw [heq] at hgreen
  rw [integral_sub hleft hright] at hgreen
  exact sub_eq_zero.mp hgreen

end RicciFlow.Geometry.Operator
