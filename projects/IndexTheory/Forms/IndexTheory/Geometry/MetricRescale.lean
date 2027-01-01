import DifferentialGeometry.Geometry.Metric.Scaling
import DifferentialGeometry.Geometry.Metric.Pullback.Basic
import DifferentialGeometry.Topology.Manifold.Diffeomorph.Preimage
import DifferentialGeometry.Topology.Manifold.OpenSubtype
import Mathlib.Tactic

/-! # Actual metric rescaling on Euclidean open sets -/
set_option autoImplicit false
noncomputable section
open Set TopologicalSpace Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Restricting a linear diffeomorphism to an open inverse image retains its
actual constant differential. -/
theorem mfderiv_preimage_continuousLinearEquiv (e : E ≃L[ℝ] E) (U : Opens E)
    (x : (⟨e ⁻¹' U, U.isOpen.preimage e.continuous⟩ : Opens E)) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E)
      (DifferentialGeometry.Manifold.Diffeomorph.preimage e.toDiffeomorph U) x =
      (e : E →L[ℝ] E) := by
  erw [← DifferentialGeometry.mfderiv_subtypeVal_comp]
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E)
    (fun y : (⟨e ⁻¹' U, U.isOpen.preimage e.continuous⟩ : Opens E) => e (y : E)) x = _
  erw [DifferentialGeometry.mfderiv_restrict_open, mfderiv_eq_fderiv]
  exact e.toContinuousLinearMap.fderiv

variable [FiniteDimensional ℝ E]

/-- The metric `R⁻² D_R* g` on the actual inverse image of an open metric domain. -/
def rescaleMetricOnOpen (U : Opens E) (g : SmoothRiemannianMetric 𝓘(ℝ, E) U)
    (R : ℝ) (hR : 0 < R) :
    SmoothRiemannianMetric 𝓘(ℝ, E)
      (⟨(fun x : E => R • x) ⁻¹' U,
        U.isOpen.preimage (continuous_const.smul continuous_id)⟩ : Opens E) :=
  scaleMetric (R ^ 2)⁻¹ (inv_pos.mpr (sq_pos_of_pos hR))
    (DifferentialGeometry.Diffeomorph.pullbackMetric g
      (DifferentialGeometry.Manifold.Diffeomorph.preimage
        (ContinuousLinearEquiv.smulLeft (Units.mk0 R hR.ne')).toDiffeomorph U))

/-- The coefficients of the actual rescaled metric are exactly the original
coefficients at `R • x`; the two differential factors cancel the metric factor. -/
theorem rescaleMetricOnOpen_inner (U : Opens E)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) U) (R : ℝ) (hR : 0 < R)
    (x : (⟨(fun x : E => R • x) ⁻¹' U,
      U.isOpen.preimage (continuous_const.smul continuous_id)⟩ : Opens E)) (v w : E) :
    (rescaleMetricOnOpen U g R hR).inner x v w =
      g.inner ⟨R • x.val, x.property⟩ v w := by
  unfold rescaleMetricOnOpen
  erw [scaleMetric_inner, DifferentialGeometry.Diffeomorph.pullbackMetric_inner,
    mfderiv_preimage_continuousLinearEquiv]
  let B : E →L[ℝ] E →L[ℝ] ℝ := g.inner ⟨R • x.val, x.property⟩
  change (R ^ 2)⁻¹ * B (R • v) (R • w) = B v w
  simp only [map_smul, smul_apply, smul_eq_mul]
  field_simp

end IndexTheory
