/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.IntegrationByParts
import DifferentialGeometry.Geometry.Connection.ChartFrame.ChartLieBracket

/-!
# Directional integration by parts for the frame Gaffney argument

The derivative is the actual derivative of a smooth scalar function along a
smooth tangent field. Its commutator is the actual Lie-bracket action. Compact
Riemannian integration gives the derivative's adjoint, including the divergence
term. Applying this twice gives the mixed-derivative identity needed in the
coefficient Gaffney calculation, with only first derivatives of the functions,
the bracket, and the divergences on the final right-hand side.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Hodge.Frame
open Integral.Measure Integral.DivergenceTheorem Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual smooth directional derivative along a smooth tangent field. -/
def directionalDerivative (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (f : C^∞⟮I, M; ℝ⟯) : C^∞⟮I, M; ℝ⟯ :=
  ⟨tangentSectionAction X f, tangentSectionAction_contMDiff X f.contMDiff⟩

omit [FiniteDimensional ℝ E] in
@[simp] theorem directionalDerivative_apply
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    directionalDerivative X f x = mfderiv I 𝓘(ℝ) f x (X x) := rfl

omit [FiniteDimensional ℝ E] in
/-- Commuting actual scalar directional derivatives gives the Lie-bracket action. -/
theorem directionalDerivative_commutator [I.Boundaryless]
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    directionalDerivative X (directionalDerivative Y f) x -
        directionalDerivative Y (directionalDerivative X f) x =
      mvfderiv I f x (VectorField.mlieBracket I X Y x) := by
  exact (DifferentialGeometry.Geometry.Connection.mvfderiv_apply_mlieBracket
    (X.contMDiff.mdifferentiable (by simp) x)
    (Y.contMDiff.mdifferentiable (by simp) x)
    (f.contMDiff.contMDiffAt.of_le (by simp))
    (by rw [(isOpen_extChartAt_target (I := I) x).interior_eq]
        exact (extChartAt I x).map_source (mem_extChartAt_source x))).symm

variable [T2Space M] [CompactSpace M]

private theorem integrable_smooth (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) : Integrable f (riemannianVolumeMeasure I M g) :=
  Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
    f.contMDiff.continuous (HasCompactSupport.of_compactSpace _)

/-- Actual Riemannian integration as a linear functional on smooth scalar functions. -/
def integralSmooth (g : SmoothRiemannianMetric I M) : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] ℝ where
  toFun f := ∫ x, f x ∂(riemannianVolumeMeasure I M g)
  map_add' f h := integral_add (integrable_smooth g f) (integrable_smooth g h)
  map_smul' c f := by
    change (∫ x, c * f x ∂_) = c * ∫ x, f x ∂_
    exact integral_const_mul c _

@[simp] theorem integralSmooth_apply (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) : integralSmooth g f =
      ∫ x, f x ∂(riemannianVolumeMeasure I M g) := rfl

/-- The actual geometric divergence, bundled as a smooth scalar function. -/
def divergence (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) [I.Boundaryless] : C^∞⟮I, M; ℝ⟯ :=
  ⟨divergenceG g X, divergence_g_contMDiff g X⟩

/-- Integration by parts along a tangent field, including its actual divergence. -/
theorem integralSmooth_derivative_mul [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (f h : C^∞⟮I, M; ℝ⟯) :
    integralSmooth g (directionalDerivative X f * h) =
      -integralSmooth g (f * directionalDerivative X h) -
        integralSmooth g (f * h * divergence g X) := by
  have hi := integral_tangentSectionAction_mul_add_eq_neg g f.contMDiff h.contMDiff X
    (HasCompactSupport.of_compactSpace _)
  change integralSmooth g (directionalDerivative X f * h +
    f * directionalDerivative X h) = -integralSmooth g (f * h * divergence g X) at hi
  rw [map_add] at hi
  linarith

/-- The cross-derivative cancellation before replacing the commutator by its bracket. -/
theorem integralSmooth_cross_derivatives [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (f h : C^∞⟮I, M; ℝ⟯) :
    integralSmooth g (directionalDerivative X f * directionalDerivative Y h -
        directionalDerivative Y f * directionalDerivative X h) =
      integralSmooth g (f *
        (directionalDerivative Y (directionalDerivative X h) -
          directionalDerivative X (directionalDerivative Y h)) +
        f * directionalDerivative X h * divergence g Y -
        f * directionalDerivative Y h * divergence g X) := by
  rw [map_sub, integralSmooth_derivative_mul, integralSmooth_derivative_mul]
  rw [mul_sub, map_sub, map_add, map_sub]
  ring

/-- The cross-derivative identity with no derivative of the bracket or divergence. -/
theorem integralSmooth_cross_derivatives_eq_bracket [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (f h : C^∞⟮I, M; ℝ⟯) :
    integralSmooth g (directionalDerivative X f * directionalDerivative Y h -
        directionalDerivative Y f * directionalDerivative X h) =
      ∫ x, -f x * mvfderiv I h x (VectorField.mlieBracket I X Y x) +
        f x * directionalDerivative X h x * divergence g Y x -
        f x * directionalDerivative Y h x * divergence g X x
        ∂(riemannianVolumeMeasure I M g) := by
  rw [integralSmooth_cross_derivatives]
  apply integral_congr_ae
  filter_upwards [] with x
  change f x * (directionalDerivative Y (directionalDerivative X h) x -
    directionalDerivative X (directionalDerivative Y h) x) +
      f x * directionalDerivative X h x * divergence g Y x -
      f x * directionalDerivative Y h x * divergence g X x = _
  rw [← directionalDerivative_commutator]
  ring

end DifferentialGeometry.Geometry.Hodge.Frame
