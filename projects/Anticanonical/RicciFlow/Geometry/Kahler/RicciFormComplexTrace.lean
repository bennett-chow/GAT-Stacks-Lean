/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Kahler.StaticIdentities
import RicciFlow.Geometry.Kahler.RicciForm
import RicciFlow.Geometry.Kahler.ChernWeilTrace

/-! # The Ricci form as the imaginary complex curvature trace -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.Kahler
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] IsManifold.complexToReal

omit [FiniteDimensional ℂ E] in
private theorem map_complex_smul (R : E →ₗ[ℝ] E)
    (hI : ∀ v, R (Complex.I • v) = Complex.I • R v) (z : ℂ) (v : E) :
    R (z • v) = z • R v := by
  have hr (r : ℝ) (w : E) : R ((r : ℂ) • w) = (r : ℂ) • R w := by
    simpa only [Complex.coe_smul] using R.map_smul r w
  rw [← Complex.re_add_im z]
  simp only [add_smul, mul_smul, map_add, hr, hI]

variable [T2Space M]

/-- Curvature as a genuine complex-linear endomorphism, constructed from parallel `J`. -/
def complexCurvatureEndomorphism (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hJ : IsComplexParallel g) (x : M) (X Y : TangentSpace 𝓘(ℝ, E) x) : E →ₗ[ℂ] E where
  toFun := riemannOp (LeviCivita g) x X Y
  map_add' := (riemannOp (LeviCivita g) x X Y).map_add
  map_smul' z v := map_complex_smul (E := E) (riemannOp (LeviCivita g) x X Y).toLinearMap
    (fun w => riemannOp_complexStructureL_of_isComplexParallel hJ x X Y w) z v

@[simp] theorem complexCurvatureEndomorphism_apply
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hJ : IsComplexParallel g)
    (x : M) (X Y v : TangentSpace 𝓘(ℝ, E) x) :
    complexCurvatureEndomorphism g hJ x X Y v = riemannOp (LeviCivita g) x X Y v := rfl

/-- The actual Ricci form is minus the imaginary part of the actual complex curvature trace. -/
theorem ricciForm_eq_neg_im_complexCurvatureTrace
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} (hg : IsHermitian g)
    (hJ : IsComplexParallel g) (x : M) (X Y : TangentSpace 𝓘(ℝ, E) x) :
    ricciForm g x X Y = -(LinearMap.trace ℂ E
      (complexCurvatureEndomorphism g hJ x X Y)).im := by
  have he : ((Complex.I • complexCurvatureEndomorphism g hJ x X Y).restrictScalars ℝ) =
      (complexStructure E).toLinearMap ∘ₗ (riemannOp (LeviCivita g) x X Y).toLinearMap := by
    ext v
    rfl
  rw [ricciForm_eq_half_trace_complexStructure_comp_riemannOp hg hJ]
  erw [← he, trace_I_restrictScalars (V := E)]
  ring

end RicciFlow.Geometry.Kahler
