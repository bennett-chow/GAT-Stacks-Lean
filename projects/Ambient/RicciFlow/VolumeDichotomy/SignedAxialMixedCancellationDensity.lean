/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialMixedCancellationResidual
import RicciFlow.VolumeDichotomy.SignedAxialRayDensity

/-! # Pointwise residual in the actual compact signed-ray density -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- Adding the genuine signed-core mixed derivative to the genuine signed-ray
density leaves precisely the actual C0 test, the O(b) horizontal residual,
and the explicit radial/axial/D0 errors. Derivatives of the multiplier are
kept as their own exact flux term. -/
theorem axial_mixed_signed_ray_density_identity (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (ν n : SmoothTangentField (I := I) (M := M))
    (w b om ζ m : C^∞⟮I, M; ℝ⟯) (k T : ℝ) (x : M)
    (basis : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (basis i) (basis j) = if i = j then 1 else 0)
    (hν : g.inner x (ν x) (ν x) = 1)
    (hn : (fun y => g.inner y (n y) (n y)) =ᶠ[𝓝 x] fun _ => 1)
    (hνn : g.inner x (ν x) (n x) = 0) (hw : w x ≠ 0) (hden : w x - b x / 2 ≠ 0)
    (hω : (om : M → ℝ) =ᶠ[𝓝 x] fun y => 4 * (w y) ^ 2 - k * b y / w y)
    (hζ : (ζ : M → ℝ) =ᶠ[𝓝 x] fun y => 8 * w y / (w y - b y / 2)) :
    axialRayDensity g f n b (m*om : C^∞⟮I, M; ℝ⟯) T x +
      4*m x*g.inner x (gradFun g w x) (gradFun g b x)*gaussianWeight (f : M → ℝ) T x =
      (m x*(om x*(b x +
        LinearMap.trace ℝ (TangentSpace I x)
          ((metricCov g (fun y => n y) x).toLinearMap *
            (metricCov g (fun y => n y) x).toLinearMap) - (axialDivergence g n x)^2) +
        axialMixedRayResidual g ν n w b ζ k x) +
        om x*g.inner x (gradFun g m x) (axialYanoFlux g n x))*
          gaussianWeight (f : M → ℝ) T x := by
  have h := axial_mixed_ray_first_order_eq_residual g ν n w b om ζ k x basis hON
    hν hn hνn hw hden hω hζ
  have hm : gradFun g (m*om : C^∞⟮I, M; ℝ⟯) x =
      m x • gradFun g om x + om x • gradFun g m x :=
    gradientFun_mul g (m.contMDiff.mdifferentiableAt (by simp))
      (om.contMDiff.mdifferentiableAt (by simp))
  unfold axialRayDensity
  rw [hm]
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    ContMDiffMap.coe_mul, Pi.mul_apply]
  unfold axialMixedRayFirstOrder at h
  linear_combination (m x*gaussianWeight (f : M → ℝ) T x)*h

end RicciFlow.VolumeDichotomy
