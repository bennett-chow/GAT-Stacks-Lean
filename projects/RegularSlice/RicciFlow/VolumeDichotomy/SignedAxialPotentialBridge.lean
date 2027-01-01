/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialRicci

/-! # Potential tangency of the actual axial eigenfield -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [T2Space M] [SigmaCompactSpace M] in
/-- Local horizontality in a genuine potential-normal representative implies
true tangency to the potential level, throughout a neighborhood. -/
theorem axial_potential_tangency_of_normal_germ
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (ν n : SmoothTangentField (I := I) (M := M)) (x : M)
    (hp : 0 < normGradSqFun g f x)
    (hν : (fun y => ν y) =ᶠ[𝓝 x] potentialUnitNormal g f)
    (hh : (fun y => g.inner y (n y) (ν y)) =ᶠ[𝓝 x] fun _ => 0) :
    (fun y => g.inner y (n y) (gradFun g f y)) =ᶠ[𝓝 x] fun _ => 0 := by
  have hpos : ∀ᶠ y in 𝓝 x, 0 < normGradSqFun g f y :=
    (normGradSqFun_continuous g f.contMDiff).continuousAt.eventually (isOpen_Ioi.mem_nhds hp)
  filter_upwards [hν, hh, hpos] with y hy hhy hpy
  have he : (Real.sqrt (normGradSqFun g f y))⁻¹ * g.inner y (n y) (gradFun g f y) = 0 := by
    simpa only [hy, potentialUnitNormal, map_smul, smul_apply, smul_eq_mul] using hhy
  exact (mul_eq_zero.mp he).resolve_left (inv_ne_zero (Real.sqrt_pos.mpr hpy).ne')

/-- The genuine potential-horizontal unit eigenfield has the precise
soliton acceleration pairing needed for the T⁻¹ signed-ray error. -/
theorem unit_axial_acceleration_potential_pairing_of_normal_germ
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f)
    (ν n : SmoothTangentField (I := I) (M := M)) (x : M)
    (hp : 0 < normGradSqFun g f x)
    (hν : (fun y => ν y) =ᶠ[𝓝 x] potentialUnitNormal g f)
    (hh : (fun y => g.inner y (n y) (ν y)) =ᶠ[𝓝 x] fun _ => 0)
    (hu : g.inner x (n x) (n x) = 1) :
    g.inner x (gradFun g f x) (projectedEvolutionFieldDerivative g n n x) =
      ricciTensor g x (n x) (n x) - 1/2 := by
  exact normalized_axial_acceleration_potential_pairing hn n x hu
    (axial_potential_tangency_of_normal_germ g f ν n x hp hν hh)

end RicciFlow.VolumeDichotomy
