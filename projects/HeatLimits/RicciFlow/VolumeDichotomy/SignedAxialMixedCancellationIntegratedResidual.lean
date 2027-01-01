/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialMixedCancellationIntegral

/-! # Pointwise residual in the actual compact signed-ray density -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Exact geometric mixed density after the horizontal cancellation. -/
def axialMixedPhysicalDensity (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (ν n : SmoothTangentField (I := I) (M := M))
    (w b om ζ m : C^∞⟮I, M; ℝ⟯) (k T : ℝ) (x : M) : ℝ :=
  (m x*(om x*(b x + LinearMap.trace ℝ (TangentSpace I x)
      ((metricCov g (fun y => n y) x).toLinearMap *
        (metricCov g (fun y => n y) x).toLinearMap) - (axialDivergence g n x)^2) +
      axialMixedRayResidual g ν n w b ζ k x) +
      om x*g.inner x (gradFun g m x) (axialYanoFlux g n x))*
        gaussianWeight (f : M → ℝ) T x

/-- The physical residual is genuinely integrable and its exact compact
identity follows from the original Gaussian ray testing. Every geometric
premise refers to the same actual local fields on the test support. -/
theorem integral_axialMixedPhysicalDensity_eq_error [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (ν n : SmoothTangentField (I := I) (M := M))
    (w b om ζ m : C^∞⟮I, M; ℝ⟯) (k T : ℝ)
    (hm : HasCompactSupport (m : M → ℝ))
    (hgeom : ∀ x ∈ tsupport (m : M → ℝ),
      g.inner x (ν x) (ν x) = 1 ∧
      ((fun y => g.inner y (n y) (n y)) =ᶠ[𝓝 x] fun _ => 1) ∧
      g.inner x (ν x) (n x) = 0 ∧ w x ≠ 0 ∧ w x - b x / 2 ≠ 0 ∧
      ((om : M → ℝ) =ᶠ[𝓝 x] fun y => 4 * (w y) ^ 2 - k * b y / w y) ∧
      ((ζ : M → ℝ) =ᶠ[𝓝 x] fun y => 8 * w y / (w y - b y / 2))) :
    Integrable (axialMixedPhysicalDensity g f ν n w b om ζ m k T)
      (riemannianVolumeMeasure (I := I) (M := M) g) ∧
    (∫ x, axialMixedPhysicalDensity g f ν n w b om ζ m k T x
      ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
      (∫ x, axialRayError g f n b (m * om : C^∞⟮I, M; ℝ⟯) T x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) +
      ∫ x, 4*m x*g.inner x (gradFun g w x) (gradFun g b x)*
        gaussianWeight (f : M → ℝ) T x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  have heq : axialMixedPhysicalDensity g f ν n w b om ζ m k T =
      axialMixedCompactDensity g f n w b om m T := by
    funext x
    by_cases hx : x ∈ tsupport (m : M → ℝ)
    · obtain ⟨hν, hn, hνn, hw, hd, hom, hζ⟩ := hgeom x hx
      have ho (i j) : g.inner x (smoothOrthoFrameBasis g x i)
          (smoothOrthoFrameBasis g x j) = if i = j then 1 else 0 := by
        simpa only [smoothOrthoFrameBasis_apply] using
          smoothOrthoFrame_orthonormal_at_center g x i j
      exact (axial_mixed_signed_ray_density_identity g f ν n w b om ζ m k T x
        (smoothOrthoFrameBasis g x) ho hν hn hνn hw hd hom hζ).symm
    · have hmx := image_eq_zero_of_notMem_tsupport hx
      have hgm : gradFun g m x = 0 := by
        by_contra hg
        exact hx (support_gradFun_subset g (m : M → ℝ) hg)
      have hgprod : gradFun g (fun y => m y*om y) x = 0 := by
        have hh := gradientFun_mul g (x := x) (m.contMDiff.mdifferentiableAt (by simp))
          (om.contMDiff.mdifferentiableAt (by simp))
        change gradFun g (fun y => m y*om y) x =
          m x • gradFun g om x+om x • gradFun g m x at hh
        rw [hh,hmx,hgm]
        simp
      unfold axialMixedPhysicalDensity axialMixedCompactDensity axialRayDensity
      simp only [ContMDiffMap.coe_mul,Pi.mul_apply]
      change (m x*(om x*(_)+_)+om x*g.inner x (gradFun g m x) _)*_ =
        ((m x*om x)*_+g.inner x (gradFun g (fun y => m y*om y) x) _)*_+_
      rw [hmx,hgm,hgprod]
      simp
  rw [heq]
  exact integral_axialMixedCompactDensity_eq_error g f n w b om m T hm

end RicciFlow.VolumeDichotomy
