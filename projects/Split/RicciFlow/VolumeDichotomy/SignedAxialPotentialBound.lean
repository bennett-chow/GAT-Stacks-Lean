/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialPotentialBridge

/-! # The bounded Gaussian potential error in signed-ray -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- The actual unit potential-horizontal axial field has uniformly bounded
potential acceleration whenever the original curvature is bounded. Multiplying
by T⁻¹ yields exactly the Gaussian error scale in signed-ray. -/
theorem axial_acceleration_potential_abs_le_curvature
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (ν n : SmoothTangentField (I := I) (M := M)) (x : M)
    (hp : 0 < normGradSqFun g f x)
    (hν : (fun y => ν y) =ᶠ[𝓝 x] potentialUnitNormal g f)
    (hh : (fun y => g.inner y (n y) (ν y)) =ᶠ[𝓝 x] fun _ => 0)
    (hu : g.inner x (n x) (n x) = 1) {R : ℝ}
    (hRm : Real.sqrt (normSq0S g x 4 (metricRm04 g x)) ≤ R) :
    |g.inner x (gradFun g f x) (projectedEvolutionFieldDerivative g n n x)| ≤ 4*R+1/2 := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  rw [unit_axial_acceleration_potential_pairing_of_normal_germ hn ν n x hp hν hh hu]
  have hric := ricciTensor_abs_le_dim_mul_rmNorm_of_unit g x (n x) (n x) hu hu
  rw [hdim] at hric
  norm_num at hric
  change |ricciTensor g x (n x) (n x)| ≤
    4 * Real.sqrt (normSq0S g x 4 (metricRm04 g x)) at hric
  have hric' : |ricciTensor g x (n x) (n x)| ≤ 4*R := by linarith
  have hb := abs_sub (ricciTensor g x (n x) (n x)) (1/2 : ℝ)
  norm_num at hb
  linarith

end RicciFlow.VolumeDichotomy
