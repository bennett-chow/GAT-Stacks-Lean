/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.SecondMoment
import RicciFlow.Geometry.Hodge.ScalarEnergy
import RicciFlow.Geometry.Hodge.FrameDerivative

/-! # Scalar variance as the actual Hodge energy inequality

This changes neither the metric nor its mean. The reciprocal-volume term is
retained explicitly, so the result applies directly to coefficientwise mean-zero
Hodge estimates without assuming a lower volume bound.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Integral.Measure Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- An actual scalar Poincare estimate gives precisely the second-moment inequality
consumed by the all-degree Hodge coercivity theorem, with the same constant. -/
theorem integralSmooth_sq_le_of_scalar_variance
    (g : SmoothRiemannianMetric I M) (P : ℝ) (f : C^∞⟮I, M; ℝ⟯)
    (hgap : let μ := riemannianVolumeMeasure I M g
      (∫ x, ‖f x - ⨍ y, f y ∂μ‖ ^ 2 ∂μ) ≤ P * ∫ x, normGradSqFun g f x ∂μ) :
    integralSmooth g (f ^ 2) ≤
      P * l2Pairing g 1 (exteriorDerivative (zeroFormLinearEquiv.symm f))
        (exteriorDerivative (zeroFormLinearEquiv.symm f)) +
      ((riemannianVolumeMeasure I M g).real Set.univ)⁻¹ * (integralSmooth g f) ^ 2 := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hfm : MemLp (fun x => f x) 2 μ := by
    obtain ⟨B, hB⟩ := (isCompact_univ.image f.contMDiff.continuous).isBounded.exists_norm_le
    exact MemLp.of_bound f.contMDiff.continuous.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun x => hB _ (Set.mem_image_of_mem f (Set.mem_univ x)))
  have hm := integral_norm_sq_eq_variance_add_integral_sq hfm
  simp only [Real.norm_eq_abs, sq_abs] at hm
  rw [l2Pairing_exteriorDerivative_scalar_self]
  change (∫ x, f x ^ 2 ∂μ) ≤ _
  rw [hm]
  simpa only [Real.norm_eq_abs, sq_abs, integralSmooth_apply, μ] using
    add_le_add hgap (le_refl ((μ.real Set.univ)⁻¹ * (integralSmooth g f) ^ 2))

end DifferentialGeometry.Geometry.Hodge.Frame
