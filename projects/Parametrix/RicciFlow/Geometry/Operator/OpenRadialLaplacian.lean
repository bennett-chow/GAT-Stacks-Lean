/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.EuclideanNormLaplacian
import DifferentialGeometry.Geometry.Operator.DivergenceMetricChange
import DifferentialGeometry.Geometry.Operator.Restriction

/-! # Squared-radius Laplacian from the actual Gauss metric identity -/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold
open scoped Topology ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
namespace RicciFlow.Geometry.Operator
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] (U : TopologicalSpace.Opens F)
private local instance : LocallyCompactSpace U := U.isOpen.locallyCompactSpace

/-- Gauss' radial metric identity determines the actual squared-radius gradient. -/
theorem gradient_norm_sq_of_radial_metric
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) U) (x : U)
    (hGauss : ∀ w : F, h.inner x (x : F) w = ⟪(x : F), w⟫_ℝ) :
    gradientFun h (fun z : U => ‖(z : F)‖ ^ 2) x = (2 : ℝ) • (x : F) := by
  apply SmoothRiemannianMetric.eq_of_inner_eq_gen h
  intro w
  rw [inner_gradientFun]
  have hd := mvfderiv_restrictOpen U (fun z : F => ‖z‖ ^ 2) x w
    ((contDiff_norm_sq ℝ (n := ∞)).contMDiff.mdifferentiableAt (by simp))
  erw [hd, mvfderiv_model_apply_eq_fderiv, fderiv_norm_sq_apply]
  let Hx : F →L[ℝ] F →L[ℝ] ℝ := h.inner x
  let K : F →L[ℝ] ℝ := innerSL ℝ (x : F)
  change ((2 : ℕ) • K) (show F from w) = Hx ((2 : ℝ) • (x : F)) (show F from w)
  simp only [two_smul, map_add]
  exact congrArg₂ (fun a b : ℝ => a + b) (hGauss (show F from w)).symm
    (hGauss (show F from w)).symm

/-- The restricted Euclidean metric retains the exact 2 dim squared-radius Laplacian. -/
theorem open_euclidean_laplacian_norm_sq (x : U) :
    laplacian (LeviCivita ((euclideanMetric (E := F)).restrictOpen U))
      ((euclideanMetric (E := F)).restrictOpen U) (fun z : U => ‖(z : F)‖ ^ 2) x =
      2 * (Module.finrank ℝ F : ℝ) := by
  exact (laplacian_restrictOpen (euclideanMetric (E := F)) U (fun z : F => ‖z‖ ^ 2)
    (contDiff_norm_sq ℝ).contMDiff x).trans (euclidean_laplacian_norm_sq (x : F))

/-- For an actual smooth radial metric, the entire correction to 2 dim is
exactly twice the radial derivative of its canonical logarithmic volume density. -/
theorem laplacian_norm_sq_of_radial_metric
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) U)
    (hGauss : ∀ x : U, ∀ w : F, h.inner x (x : F) w = ⟪(x : F), w⟫_ℝ) (x : U) :
    laplacian (LeviCivita h) h (fun z : U => ‖(z : F)‖ ^ 2) x =
      2 * (Module.finrank ℝ F : ℝ) + 2 *
        mvfderiv 𝓘(ℝ, F) (fun z => Real.log
          (riemannianVolumeDensity ((euclideanMetric (E := F)).restrictOpen U) h z))
          x (x : F) := by
  let q := (euclideanMetric (E := F)).restrictOpen U
  let f := fun z : U => ‖(z : F)‖ ^ 2
  have hf : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ f :=
    (contDiff_norm_sq ℝ).contMDiff.comp (contMDiff_subtype_val (I := 𝓘(ℝ, F)) (U := U))
  have hgrad : gradientFun h f = gradientFun q f := by
    funext z
    rw [gradient_norm_sq_of_radial_metric U h z (hGauss z),
      gradient_norm_sq_of_radial_metric U q z (fun _ => rfl)]
  have hh := laplacian_eq_divergence_add_volumeDensity_drift q h hf x
  rw [hgrad] at hh
  change laplacian (LeviCivita h) h f x =
    laplacian (LeviCivita q) q f x + _ at hh
  rw [open_euclidean_laplacian_norm_sq U x] at hh
  rw [hh, ← inner_gradientFun h f x,
    gradient_norm_sq_of_radial_metric U h x (hGauss x)]
  change 2 * (Module.finrank ℝ F : ℝ) +
    h.inner x ((2 : ℝ) • (x : F)) (gradientFun h _ x) = _
  change 2 * (Module.finrank ℝ F : ℝ) +
    h.inner x ((2 : ℝ) • (show TangentSpace 𝓘(ℝ, F) x from (x : F)))
      (gradientFun h _ x) = _
  rw [map_smul, smul_apply, smul_eq_mul, h.symm x _ _, inner_gradientFun]

end RicciFlow.Geometry.Operator
