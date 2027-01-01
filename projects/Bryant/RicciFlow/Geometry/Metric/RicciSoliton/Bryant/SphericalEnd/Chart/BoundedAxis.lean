/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Topology.Manifold.InverseFunction
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace


/-! # Bounded smooth reparametrization of the axial line -/
noncomputable section
open Set Filter Manifold MeasureTheory
open scoped ContDiff Manifold Topology Interval
namespace BryantBlueprint

/-- A global smooth locally diffeomorphic axial coordinate with bounded range
that preserves a prescribed compact interval pointwise. Integrate a positive
smooth speed which equals one in the interval and `1/(1+t²)` outside a compact set. -/
theorem exists_strictMono_bounded_axial_reparametrization (A : ℝ) (hA : 0 ≤ A) :
    ∃ B : ℝ, ∃ β : ℝ → ℝ, A < B ∧ IsLocalDiffeomorph 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ β ∧
      StrictMono β ∧ EqOn β id (Icc (-A) A) ∧ ∀ t, |β t| < B := by
  let χ : ContDiffBump (0 : ℝ) := ⟨A+1,A+2,by linarith,by linarith⟩
  let w := fun t : ℝ => (1 + t^2)⁻¹
  let v := fun t : ℝ => w t + χ t * (1 - w t)
  have hw : ContDiff ℝ ∞ w := (contDiff_const.add (contDiff_id.pow 2)).inv
    (fun t : ℝ => ne_of_gt (by positivity : 0 < 1 + t ^ 2))
  have hwpos (t : ℝ) : 0 < w t := by dsimp [w]; positivity
  have hwle (t : ℝ) : w t ≤ 1 := (inv_le_one₀ (by positivity : 0 < 1 + t ^ 2)).mpr
    (by nlinarith only [sq_nonneg t])
  have hvpos (t : ℝ) : 0 < v t :=
    add_pos_of_pos_of_nonneg (hwpos t) (mul_nonneg χ.nonneg (sub_nonneg.mpr (hwle t)))
  have hv : ContDiff ℝ ∞ v := hw.add (χ.contDiff.mul (contDiff_const.sub hw))
  have hvi : Integrable v := integrable_inv_one_add_sq.add
    ((χ.continuous.mul (continuous_const.sub hw.continuous)).integrable_of_hasCompactSupport
      χ.hasCompactSupport.mul_right)
  let β := fun t : ℝ => ∫ u in 0..t, v u
  have hd (t : ℝ) : HasDerivAt β (v t) t := intervalIntegral.integral_hasDerivAt_right
    (hv.continuous.intervalIntegrable 0 t) (hv.continuous.stronglyMeasurableAtFilter volume (𝓝 t))
    hv.continuous.continuousAt
  have hβ : ContDiff ℝ ∞ β := contDiff_infty_iff_deriv.mpr
    ⟨fun t => (hd t).differentiableAt, (funext (fun t => (hd t).deriv)) ▸ hv⟩
  let C := ∫ t, ‖v t‖
  refine ⟨max A C + 1,β,by linarith [le_max_left A C],?_,?_,?_,fun t => ?_⟩
  · intro t
    apply DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
      isOpen_univ (mem_univ t) hβ.contMDiff.contMDiffOn
    rw [mfderiv_eq_fderiv,(hd t).hasFDerivAt.fderiv]
    let L := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (v t)
    have hbij : Function.Bijective L := by
      constructor
      · intro x y hxy
        change x * v t = y * v t at hxy
        exact mul_right_cancel₀ (hvpos t).ne' hxy
      · intro y
        refine ⟨y / v t,?_⟩
        change y / v t * v t = y
        exact div_mul_cancel₀ _ (hvpos t).ne'
    exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hbij.1)
      (LinearMap.range_eq_top.mpr hbij.2), rfl⟩
  · exact strictMono_of_deriv_pos (fun t => (hd t).deriv.symm ▸ hvpos t)
  · intro t ht
    have h0 : (0 : ℝ) ∈ Icc (-A) A := ⟨by linarith,hA⟩
    have hI (s : ℝ) (hs : s ∈ uIcc 0 t) : v s = 1 := by
      have hst := uIcc_subset_Icc h0 ht hs
      have hχ := χ.one_of_mem_closedBall (x := s) (by
        change dist s 0 ≤ A + 1
        rw [Real.dist_0_eq_abs]
        exact (abs_le.mpr hst).trans (by linarith))
      dsimp only [v]
      rw [hχ,one_mul]
      ring
    change (∫ u in 0..t, v u) = t
    rw [intervalIntegral.integral_congr hI,intervalIntegral.integral_const]
    simp
  · have hle : |β t| ≤ C := intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
      (setIntegral_le_integral hvi.norm (.of_forall (fun _ => norm_nonneg _)))
    linarith [le_max_right A C]

/-- A bounded smooth local diffeomorphism that fixes the prescribed interval. -/
theorem exists_bounded_axial_reparametrization (A : ℝ) (hA : 0 ≤ A) :
    ∃ B : ℝ, ∃ β : ℝ → ℝ, A < B ∧ IsLocalDiffeomorph 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ β ∧
      EqOn β id (Icc (-A) A) ∧ ∀ t, |β t| < B := by
  obtain ⟨B, β, hB, hβ, _, hfix, hbound⟩ := exists_strictMono_bounded_axial_reparametrization A hA
  exact ⟨B, β, hB, hβ, hfix, hbound⟩

end BryantBlueprint
