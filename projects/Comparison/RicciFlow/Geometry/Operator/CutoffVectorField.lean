/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.WeightedDivergence
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
import Mathlib.Geometry.Manifold.ContMDiffMap
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Smooth compact cutoffs of vector fields

The cutoff is a genuine smooth tangent section. Exact weighted divergence and
continuity-residual identities retain both error terms. Quadratic action can
only decrease for cutoffs in [0,1], for any smooth measuring metric.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Multiply a smooth tangent section by a smooth scalar function. -/
def multiplySmoothVectorField (χ : C^∞⟮I, M; ℝ⟯)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ where
  toFun x := χ x • v x
  contMDiff_toFun := χ.contMDiff.smul_section v.contMDiff

/-- The cutoff field has the stated pointwise value. -/
theorem multiplySmoothVectorField_apply (χ : C^∞⟮I, M; ℝ⟯)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    multiplySmoothVectorField χ v x = χ x • v x := rfl

/-- A compactly supported scalar cutoff makes the actual field compactly supported. -/
theorem isCompact_tsupport_multiplySmoothVectorField
    (χ : C^∞⟮I, M; ℝ⟯) (hχ : HasCompactSupport (χ : M → ℝ))
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    IsCompact (tsupport (multiplySmoothVectorField χ v : (x : M) → TangentSpace I x)) := by
  have hs : HasCompactSupport (fun x : M => χ x • (v x : E)) := hχ.smul_right
  exact hs
end DifferentialGeometry.Geometry.Operator

noncomputable section
open Bundle
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Exact weighted divergence of the actual cutoff field. -/
theorem weightedDivergence_multiplySmoothVectorField
    (g : SmoothRiemannianMetric I M) (m : M → ℝ)
    (χ : C^∞⟮I, M; ℝ⟯)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    weightedDivergence g m (multiplySmoothVectorField χ v) x =
      χ x * weightedDivergence g m v x + mvfderiv I χ x (v x) :=
  weightedDivergence_smul g m (χ.contMDiff.mdifferentiable (by simp) x) v.mdifferentiableAt

/-- Exact change of the continuity residual, retaining both cutoff errors. -/
theorem continuityResidual_multiplySmoothVectorField
    (g : SmoothRiemannianMetric I M) (m : M → ℝ)
    (χ : C^∞⟮I, M; ℝ⟯)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {ρ : ℝ → M → ℝ}
    (hρ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => ρ p.1 p.2))
    (s : ℝ) (x : M) :
    continuityResidual g m (multiplySmoothVectorField χ v) ρ s x =
      continuityResidual g m v ρ s x +
        (χ x - 1) * weightedDivergence g m (ρ s • (v : (y : M) → TangentSpace I y)) x +
        ρ s x * mvfderiv I χ x (v x) := by
  have hρs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (ρ s) :=
    hρ.comp (contMDiff_const.prodMk contMDiff_id)
  have hρx := hρs.mdifferentiable (by simp) x
  unfold continuityResidual
  rw [weightedDivergence_smul g m hρx (multiplySmoothVectorField χ v).mdifferentiableAt,
    weightedDivergence_smul g m hρx v.mdifferentiableAt,
    weightedDivergence_multiplySmoothVectorField, multiplySmoothVectorField_apply, map_smul]
  simp only [smul_eq_mul]
  ring
end DifferentialGeometry.Geometry.Operator

noncomputable section
open Bundle
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The measuring metric sees the square of the cutoff. -/
theorem metric_energy_multiplySmoothVectorField
    (h : SmoothRiemannianMetric I M) (χ : C^∞⟮I, M; ℝ⟯)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    h.inner x (multiplySmoothVectorField χ v x)
      (multiplySmoothVectorField χ v x) = (χ x)^2 * h.inner x (v x) (v x) :=
  h.metric_inner_smul_self x (χ x) (v x)

/-- A cutoff in [0,1] cannot increase the quadratic action density. -/
theorem metric_energy_multiplySmoothVectorField_le
    (h : SmoothRiemannianMetric I M) (χ : C^∞⟮I, M; ℝ⟯)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (x : M) (hχ0 : 0 ≤ χ x) (hχ1 : χ x ≤ 1) :
    h.inner x (multiplySmoothVectorField χ v x)
      (multiplySmoothVectorField χ v x) ≤ h.inner x (v x) (v x) := by
  rw [metric_energy_multiplySmoothVectorField]
  have hc : (χ x)^2 ≤ 1 := by nlinarith
  simpa using mul_le_mul_of_nonneg_right hc (metric_inner_self_nonneg h x (v x))
end DifferentialGeometry.Geometry.Operator

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M]

/-- Nonnegative weighted action does not increase, including infinite budgets. -/
theorem lintegral_energy_multiplySmoothVectorField_le
    (h : SmoothRiemannianMetric I M) (χ : C^∞⟮I, M; ℝ⟯)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hχ0 : ∀ x, 0 ≤ χ x) (hχ1 : ∀ x, χ x ≤ 1)
    (μ : Measure M) (w : M → ℝ≥0∞) :
    (∫⁻ x, w x * ENNReal.ofReal (h.inner x (multiplySmoothVectorField χ v x)
      (multiplySmoothVectorField χ v x)) ∂μ) ≤
    ∫⁻ x, w x * ENNReal.ofReal (h.inner x (v x) (v x)) ∂μ := by
  apply lintegral_mono
  intro x
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal
    (metric_energy_multiplySmoothVectorField_le h χ v x (hχ0 x) (hχ1 x))) (w x)
end DifferentialGeometry.Geometry.Operator

