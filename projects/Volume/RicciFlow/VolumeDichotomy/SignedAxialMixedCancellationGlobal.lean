/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialMixedCancellationDensity
import RicciFlow.VolumeDichotomy.SignedAxialGlobalRay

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

/-- The pointwise mixed residual belongs to the actual invariant global
signed-ray density. Thus it is compatible with the previously constructed
nonorientable-line flux and compact Gaussian testing. -/
theorem axial_mixed_global_signed_ray_density_identity [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M)
    (f r : C^∞⟮I, M; ℝ⟯) (X ν n : SmoothTangentField (I := I) (M := M))
    (w b om ζ m : C^∞⟮I, M; ℝ⟯) (k T : ℝ) (x : M)
    (basis : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (basis i) (basis j) = if i = j then 1 else 0)
    (hν : g.inner x (ν x) (ν x) = 1)
    (hn : (fun y => g.inner y (n y) (n y)) =ᶠ[𝓝 x] fun _ => 1)
    (hνn : g.inner x (ν x) (n x) = 0) (hw : w x ≠ 0) (hden : w x - b x / 2 ≠ 0)
    (hω : (om : M → ℝ) =ᶠ[𝓝 x] fun y => 4 * (w y) ^ 2 - k * b y / w y)
    (hζ : (ζ : M → ℝ) =ᶠ[𝓝 x] fun y => 8 * w y / (w y - b y / 2))
    (hX : (fun y => X y) =ᶠ[𝓝 x] fun y => axialYanoFlux g n y)
    (hr : r x = ricciTensor g x (n x) (n x)) :
    axialGlobalRayDensity g f X r b (m*om : C^∞⟮I, M; ℝ⟯) T x +
      4*m x*g.inner x (gradFun g w x) (gradFun g b x)*gaussianWeight (f : M → ℝ) T x =
      (m x*(om x*(b x +
        LinearMap.trace ℝ (TangentSpace I x)
          ((metricCov g (fun y => n y) x).toLinearMap *
            (metricCov g (fun y => n y) x).toLinearMap) - (axialDivergence g n x)^2) +
        axialMixedRayResidual g ν n w b ζ k x) +
        om x*g.inner x (gradFun g m x) (axialYanoFlux g n x))*
          gaussianWeight (f : M → ℝ) T x := by
  rw [axialGlobalRayDensity_eq_local g f X n r b (m*om : C^∞⟮I, M; ℝ⟯) T x hX hr]
  exact axial_mixed_signed_ray_density_identity g f ν n w b om ζ m k T x basis hON
    hν hn hνn hw hden hω hζ

end RicciFlow.VolumeDichotomy
