/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.PlaneComposition
import RicciFlow.Geometry.Operator.WeightedDivergence
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Plane coefficient divergence and calibration errors

The actual product and chain rules express the variance-two Gaussian
drift defect as two directional errors and one weighted score error.
This pointwise algebra does not assume a weighted measure or its domains.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
/-- Three calibration errors give the divergence defect of an actual plane coefficient. -/
theorem weightedDivergence_plane_comp_error
    (g : SmoothRiemannianMetric I M) (m : M → ℝ)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {X Y : M → ℝ} (hX : ContMDiff I 𝓘(ℝ) ∞ X)
    (hY : ContMDiff I 𝓘(ℝ) ∞ Y)
    {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (a b : ℝ) (x : M) :
    weightedDivergence g m (fun y => F (X y, Y y) • V y) x -
      (a * deriv (fun u => F (u, Y x)) (X x) +
        b * deriv (fun u => F (X x, u)) (Y x) -
        (a * X x + b * Y x) / 2 * F (X x, Y x)) =
      deriv (fun u => F (u, Y x)) (X x) * (mvfderiv I X x (V x) - a) +
        deriv (fun u => F (X x, u)) (Y x) * (mvfderiv I Y x (V x) - b) +
        F (X x, Y x) * (weightedDivergence g m V x + (a * X x + b * Y x) / 2) := by
  have hw : ContMDiff I 𝓘(ℝ) ∞ (fun y => F (X y, Y y)) :=
    hF.contMDiff.comp (hX.prodMk_space hY)
  have hd := weightedDivergence_smul g m
    (hw.mdifferentiable (by simp) x) V.mdifferentiableAt
  change weightedDivergence g m (fun y => F (X y, Y y) • V y) x = _ at hd
  rw [hd, mvfderiv_plane_comp_apply (hX.mdifferentiable (by simp) x)
    (hY.mdifferentiable (by simp) x) (hF.differentiable (by simp) _) (V x)]
  ring
end DifferentialGeometry.Geometry.Operator
