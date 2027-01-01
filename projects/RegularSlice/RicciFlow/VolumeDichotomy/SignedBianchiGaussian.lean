/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedBianchiBlocks

/-! # Exact cancellation of the Gaussian derivative against the actual lower block -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] in
/-- The potential gradient slot vanishes for the actual centered lower block,
using the genuine potential normal. This is the exact Gaussian cancellation,
not an assumed weighted divergence equation. -/
theorem bianchiCenteredLowerTensor_potential_first
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (ν n : SmoothTangentField (I := I) (M := M)) (w b : C^∞⟮I, M; ℝ⟯)
    (x : M) (hp : 0 < normGradSqFun g f x)
    (hν : ν x = potentialUnitNormal g f x)
    (hu : g.inner x (ν x) (ν x) = 1) (hh : g.inner x (n x) (ν x) = 0)
    (V : TangentSpace I x) :
    bianchiCenteredLowerTensor g ν n w b x ![gradFun g f x,V] = 0 := by
  let A := bianchiCenteredLowerTensor g ν n w b x
  have hz : A ![ν x,V] = 0 :=
    bianchiCenteredLowerTensor_normal_first g ν n w b x hu hh V
  have hup (W : TangentSpace I x) : Function.update ![0,V] (0 : Fin 2) W = ![W,V] := by
    ext i
    fin_cases i <;> simp
  have hs : A ![(Real.sqrt (normGradSqFun g f x))⁻¹ • gradFun g f x,V] =
      (Real.sqrt (normGradSqFun g f x))⁻¹ * A ![gradFun g f x,V] := by
    simpa only [hup, smul_eq_mul] using
      A.map_update_smul ![0,V] (0 : Fin 2) (Real.sqrt (normGradSqFun g f x))⁻¹
        (gradFun g f x)
  rw [hν, potentialUnitNormal, hs] at hz
  exact (mul_eq_zero.mp hz).resolve_left (inv_ne_zero (Real.sqrt_pos.mpr hp).ne')

end RicciFlow.VolumeDichotomy
