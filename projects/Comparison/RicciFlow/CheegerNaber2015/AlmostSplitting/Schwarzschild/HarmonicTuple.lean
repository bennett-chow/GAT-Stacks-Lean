/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.ModeHessian
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.PolarDensity
import DifferentialGeometry.Geometry.Operator.Pullback
import DifferentialGeometry.Geometry.Operator.LaplacianRegularity

/-! # Global harmonicity of the original centered Schwarzschild tuple -/

noncomputable section

open Manifold Set
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.Schwarzschild

def cartComponent (m : ℝ) (e : Direction) (a : Fin 3) (x : chartDomain) :=
  cartTuple m e x a

theorem contMDiff_cartComponent {m : ℝ} (hm : 0 < m) (e : Direction) (a : Fin 3) :
    ContMDiff 𝓘(ℝ, Model) 𝓘(ℝ, ℝ) ∞ (cartComponent m e a) :=
  (EuclideanSpace.proj a : E3 →L[ℝ] ℝ).contMDiff.comp (contMDiff_cartTuple hm e)

def smoothCartComponent {m : ℝ} (hm : 0 < m) (e : Direction) (a : Fin 3) :
    C^∞⟮𝓘(ℝ, Model), chartDomain; ℝ⟯ := ⟨_,contMDiff_cartComponent hm e a⟩

namespace Polar

theorem axial_chartMap {m : ℝ} (w : regular m) :
    ‖polarL (chartMap m w).val‖ = Real.exp (w.val 4) := by
  change ‖Real.exp (w.val 4) • directionMap w.val‖ = _
  rw [norm_smul,directionMap_norm w.property,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),mul_one]

theorem component_comp_chartMap {m : ℝ} (hm : 0 < m) (e : Direction) (a : Fin 3) :
    cartComponent m e a ∘ chartMap m = smoothMode hm (m * e.val a) a := by
  funext w
  change cartTuple m e (chartMap m w) a = _
  rw [cartTuple_eq,ambientTuple,polar_radius hm,axial_chartMap w,Real.log_exp]
  change amplitude m (w.val 0) *
    ((Real.exp (w.val 4))⁻¹ * (Real.exp (w.val 4) * sph a w.val)) -
    (m * (1/2 - (w.val 4)^2 + primitive m (w.val 0))) * e.val a = mode m (m * e.val a) a w.val
  rw [inv_mul_cancel_left₀ (Real.exp_pos _).ne']
  unfold mode
  ring

def pushedBasis {m : ℝ} (hm : 0 < m) (w : regular m) :
    Module.Basis (Fin 5) ℝ (TangentSpace 𝓘(ℝ, Model) (chartMap m w)) :=
  (coordinateBasis w).map
    ((chartMap_isLocalDiffeomorph hm).mfderivToContinuousLinearEquiv (by simp) w).toLinearEquiv

theorem pushedBasis_apply {m : ℝ} (hm : 0 < m) (w : regular m) (i : Fin 5) :
    pushedBasis hm w i = mfderiv 𝓘(ℝ, Coordinates) 𝓘(ℝ, Model) (chartMap m) w (field m i w) := by
  rw [pushedBasis,Module.Basis.map_apply,coordinateBasis_apply]
  exact DFunLike.congr_fun ((chartMap_isLocalDiffeomorph hm).mfderivToContinuousLinearEquiv_coe
    (x := w) (by simp)) _

theorem pushed_inverse {m : ℝ} (hm : 0 < m) (w : regular m) :
    MetricInverseInBasis (metric m hm) (chartMap m w) (pushedBasis hm w)
      (fun i j => if i = j then (coeff w i)⁻¹ else 0) := by
  intro i j
  have h := coordinate_inverse hm w i j
  simp_rw [coordinateBasis_apply] at h
  simp_rw [pushedBasis_apply]
  exact h

theorem hessFun_component_pushed {m : ℝ} (hm : 0 < m) (e : Direction) (a : Fin 3)
    (w : regular m) (i j : Fin 5) :
    hessFun (metric m hm) (cartComponent m e a) (chartMap m w) (pushedBasis hm w i)
        (pushedBasis hm w j) =
      modeHess m (m * e.val a) (w.val 0) (lat w.val) (sph a w.val) (mer a w.val)
        (az a w.val) i j := by
  let : LocallyCompactSpace (regular m) := (regular m).isOpen.locallyCompactSpace
  rw [pushedBasis_apply,pushedBasis_apply]
  have h := hessFun_localPull (metric m hm) (chartMap m) (chartMap_isLocalDiffeomorph hm)
    (smoothCartComponent hm e a) w (field m i w) (field m j w)
  change hessFun (polarMetric hm) (cartComponent m e a ∘ chartMap m) w _ _ = _ at h
  erw [← h]
  rw [component_comp_chartMap hm,hessFun_smoothMode]

theorem laplacian_component_chartMap {m : ℝ} (hm : 0 < m) (e : Direction) (a : Fin 3)
    (w : regular m) :
    laplacian (LeviCivita (metric m hm)) (metric m hm) (cartComponent m e a)
      (chartMap m w) = 0 := by
  rw [lap_eq_hess_on _ isOpen_univ (contMDiff_cartComponent hm e a).contMDiffOn (mem_univ _),
    metricTracePair0SAt_eq_sum_basis _ _ _ (pushed_inverse hm w)]
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  have ht (i j : Fin 5) := hessTensorAt_apply (metric m hm) (cartComponent m e a) (chartMap m w)
    (pushedBasis hm w i) (pushedBasis hm w j)
  simp_rw [ht,hessFun_component_pushed]
  simpa only [coeff,div_eq_inv_mul] using
    (trace_modeHess (r := w.val 0) hm w.property.1 (lat_pos w) (lat_sq w) (m*e.val a)
      (sph a w.val) (mer a w.val) (az a w.val))

end Polar

/-- The original smooth corrected tuple is globally harmonic at every point
of the complete Cartesian manifold. -/
theorem laplacian_cartComponent {m : ℝ} (hm : 0 < m) (e : Direction) (a : Fin 3) (x : chartDomain) :
    laplacian (LeviCivita (metric m hm)) (metric m hm) (cartComponent m e a) x = 0 := by
  have h := (contMDiff_laplacian_leviCivita (metric m hm)
    (contMDiff_cartComponent hm e a)).continuous
  exact congrFun ((Polar.denseRange_chartMap hm).equalizer h continuous_const
    (funext (Polar.laplacian_component_chartMap hm e a))) x

end DifferentialGeometry.Schwarzschild
