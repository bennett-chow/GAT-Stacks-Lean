/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.HarmonicTuple
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.PointwiseBounds

/-! # Gradient pairings and intrinsic Hessian energies of the corrected modes -/

noncomputable section

open Manifold
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.Schwarzschild.Polar

def modeGram (m c c' r t A B C A' B' C' : ℝ) :=
  let d := primitiveSlope m r
  radialFactor m r * (A - c*d) * (A' - c'*d) + (amplitude m r/r)^2 * (B*B' + C*C') + 4*c*c'*t^2

theorem gram_contract {m r z L : ℝ} (hm : 0 < m) (hr : m < r) (hL : 0 < L)
    (hu : L ^ 2 = 1 - z ^ 2) (c c' t A B C A' B' C' : ℝ) :
    (∑ i, firstFormula m c r t L A B C i * firstFormula m c' r t L A' B' C' i / diag m i r z) =
      modeGram m c c' r t A B C A' B' C' := by
  have hr₀ := (hm.trans hr).ne'
  have hd := (sub_pos.mpr hr).ne'
  norm_num [sum_coordinates,firstFormula,diag,modeGram,radialFactor]
  rw [← hu]
  field_simp [hr₀,hd,hL.ne']
  ring

def modeEnergy (m c r A B C : ℝ) :=
  let p := m/(2*r^2)
  let d := primitiveSlope m r
  let f := radialFactor m r
  let radial := f*(2/3*(1-m^2/r^2)) + m/r^2*d/2
  let angular := f*d/r
  (p*A - c*radial)^2 + (p*A - c*(m/r^2*d/2))^2 +
    2*(-p*A - c*angular)^2 + (2*c)^2 + 2*f*p^2*(B ^ 2 + C ^ 2)

theorem energy_contract {m r z L : ℝ} (hm : 0 < m) (hr : m < r) (hL : 0 < L)
    (hu : L ^ 2 = 1 - z ^ 2) (c A B C : ℝ) :
    (∑ i, ∑ j, modeHess m c r L A B C i j ^ 2 / (diag m i r z * diag m j r z)) =
      modeEnergy m c r A B C := by
  have hr₀ := (hm.trans hr).ne'
  have hd := (sub_pos.mpr hr).ne'
  norm_num [sum_coordinates,modeHess,diag,modeEnergy,radialFactor]
  rw [← hu]
  field_simp [hr₀,hd,hL.ne']
  ring

theorem cartComponent_energy_chartMap {m : ℝ} (hm : 0 < m) (e : Direction) (a : Fin 3)
    (w : regular m) :
    normSq0S (metric m hm) (chartMap m w) 2
        (hessTensorAt (metric m hm) (cartComponent m e a) (chartMap m w)) =
      modeEnergy m (m * e.val a) (w.val 0) (sph a w.val) (mer a w.val) (az a w.val) := by
  rw [normSq0S_two_eq_coord _ _ _ _ (pushed_inverse hm w)]
  have ht (i j : Fin 5) :
      hessTensorAt (metric m hm) (cartComponent m e a) (chartMap m w)
        (fun t : Fin 2 => if t = 0 then pushedBasis hm w i else pushedBasis hm w j) =
        modeHess m (m * e.val a) (w.val 0) (lat w.val) (sph a w.val) (mer a w.val)
          (az a w.val) i j := (hessTensorAt_apply _ _ _ _ _).trans
            (hessFun_component_pushed hm e a w i j)
  simp_rw [ht]
  simp only [ite_mul,mul_ite,zero_mul,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [← energy_contract hm (show m < w.val 0 from w.property.1) (lat_pos w) (lat_sq w)]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [coeff,div_eq_mul_inv,mul_inv_rev]
  ring

theorem cartComponent_gram_chartMap {m : ℝ} (hm : 0 < m) (e : Direction) (a b : Fin 3)
    (w : regular m) :
    (metric m hm).inner (chartMap m w) (gradFun (metric m hm) (cartComponent m e a) (chartMap m w))
      (gradFun (metric m hm) (cartComponent m e b) (chartMap m w)) =
      modeGram m (m * e.val a) (m * e.val b) (w.val 0) (w.val 4) (sph a w.val) (mer a w.val)
        (az a w.val) (sph b w.val) (mer b w.val) (az b w.val) := by
  let : LocallyCompactSpace (regular m) := (regular m).isOpen.locallyCompactSpace
  let D := (chartMap_isLocalDiffeomorph hm).mfderivToContinuousLinearEquiv (by simp) w
  have hD (v) : D v = mfderiv 𝓘(ℝ, Coordinates) 𝓘(ℝ, Model) (chartMap m) w v :=
    DFunLike.congr_fun ((chartMap_isLocalDiffeomorph hm).mfderivToContinuousLinearEquiv_coe
      (x := w) (by simp)) _
  have hg (i : Fin 3) :
      D (gradFun (polarMetric hm) (smoothMode hm (m*e.val i) i) w) =
        gradFun (metric m hm) (cartComponent m e i) (chartMap m w) := by
    rw [← component_comp_chartMap hm]
    have h := gradientFun_localPull (metric m hm) (chartMap m) (chartMap_isLocalDiffeomorph hm)
      (cartComponent m e i) w ((contMDiff_cartComponent hm e i).mdifferentiableAt (by simp))
    change gradFun (polarMetric hm) (cartComponent m e i ∘ chartMap m) w =
      D.symm (gradFun (metric m hm) (cartComponent m e i) (chartMap m w)) at h
    rw [h,D.apply_symm_apply]
  rw [← hg a,← hg b,hD,hD,← localPullMetric_inner]
  change (polarMetric hm).inner w _ _ = _
  rw [gradient_pairing_coordinate]
  have hp (j k) := partial_mode hm (m*e.val j) j k w
  change ∑ i, partialField (fun y : regular m => mode m (m*e.val a) a y.val) i w *
    partialField (fun y : regular m => mode m (m*e.val b) b y.val) i w / coeff w i = _
  simp_rw [hp]
  exact gram_contract hm w.property.1 (lat_pos w) (lat_sq w) _ _ _ _ _ _ _ _ _

end DifferentialGeometry.Schwarzschild.Polar
