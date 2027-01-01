/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green.Identities
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification
import DifferentialGeometry.Geometry.Operator.LaplacianRegularity
import DifferentialGeometry.Geometry.Operator.CutoffSupport

/-! # Actual Green identity with only the first scalar compactly supported -/
noncomputable section
open Bundle Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Integration.ByParts
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual first Green identity only needs compact support of its test
factor. The second smooth function may be unbounded on a noncompact manifold. -/
theorem integral_gradient_pairing_eq_neg_laplacian_of_compact_left
    (g : SmoothRiemannianMetric I M) {f h : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (hfc : HasCompactSupport f) :
    (∫ x, g.inner x (gradientFun g f x) (gradientFun g h x)
      ∂riemannianVolumeMeasure I M g) =
      -∫ x, f x * laplacian (LeviCivita g) g h x ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hlc : HasCompactSupport (laplacian (LeviCivita g) g f) := by
    apply hfc.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport f)
    intro x hx
    by_contra hxf
    exact hx ((laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita g) g
      (notMem_tsupport_iff_eventuallyEq.mp hxf)).1)
  have hfi : Integrable (fun x => f x * laplacian (LeviCivita g) g h x) μ :=
    (hf.continuous.mul (contMDiff_laplacian_leviCivita g hh).continuous)
      |>.integrable_of_hasCompactSupport hfc.mul_right
  have hhi : Integrable (fun x => h x * laplacian (LeviCivita g) g f x) μ :=
    (hh.continuous.mul (contMDiff_laplacian_leviCivita g hf).continuous)
      |>.integrable_of_hasCompactSupport hlc.mul_left
  have hsecond := green_second_identity_of_hasCompactSupport g hf hh (Or.inl hfc)
  simp_rw [← laplacian_levi_eq g hh, ← laplacian_levi_eq g hf] at hsecond
  rw [integral_sub hfi hhi] at hsecond
  have hfirst : (∫ x, g.inner x (gradientFun g h x) (gradientFun g f x) ∂μ) =
      -∫ x, h x * ΔG g ⟨f, hf⟩ x ∂μ :=
    green_first_integral_inner_grad_eq_neg_integral_smul_laplacian g hh hf hfc
  simp_rw [g.symm _ (gradientFun g h _) (gradientFun g f _),
    ← laplacian_levi_eq g hf] at hfirst
  dsimp only [μ] at hfirst
  linarith only [hfirst, hsecond]

end RicciFlow.Analysis.Integration.ByParts
