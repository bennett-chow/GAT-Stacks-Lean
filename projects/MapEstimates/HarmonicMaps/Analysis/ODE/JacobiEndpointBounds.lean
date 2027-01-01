/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
/-
The reservation applies only to original additions. Adapted DifferentialGeometry
material at revision 10ddf1ae376ca4679fbeca5631e37de9f1a32342 remains under
Apache License 2.0. See LICENSES/DifferentialGeometry-Apache-2.0.txt and
LICENSES/DifferentialGeometry-NOTICE.txt. No upstream source is relicensed.
-/
import DifferentialGeometry.Analysis.ODE.IndexForm.Positivity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import DifferentialGeometry.Analysis.ODE.IndexForm.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Module

import DifferentialGeometry.Analysis.Calculus.Displacement

/-!
# Quantitative Jacobi endpoint and two-endpoint interpolation bounds

The actual Jacobi ODE and one-ended Poincare give the endpoint pairing lower
bound; index comparison gives its upper bound. A separate elementary ODE
argument controls the whole field by its two endpoint norms for a short
curvature coefficient. It uses first-order remainders and absorption at an
actual maximum, without an assumed endpoint norm estimate.

The endpoint pairing argument adapts DifferentialGeometry
Analysis/ODE/IndexForm/Positivity.lean. The geometric application retains the
actual field and speed. Source: Chapter4 radial Hessian comparison and the
short-geodesic interpolation passage in V136.
-/

section
section
noncomputable section

open Set MeasureTheory
open scoped RealInnerProductSpace

namespace DifferentialGeometry.Analysis.ODE

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Endpoint energy for derivative-within data. The scalar variance proof avoids
adding global Lipschitz, absolute-continuity or completeness hypotheses. -/
private theorem endpoint_norm_sq_le_integral_velocity_sq
    {y v : ℝ → F}
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y (v t) (Icc 0 1) t)
    (hv : ContinuousOn v (Icc (0 : ℝ) 1)) (hy0 : y 0 = 0) :
    ‖y 1‖ ^ 2 ≤ ∫ t in (0 : ℝ)..1, ‖v t‖ ^ 2 := by
  have hyc : ContinuousOn y (Icc (0 : ℝ) 1) :=
    fun t ht => (hy t ht).continuousWithinAt
  have hvint : IntervalIntegrable (fun t => ‖v t‖ ^ 2) volume 0 1 :=
    (hv.norm.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hcint : IntervalIntegrable (fun t => (⟪v t, y 1⟫ : ℝ)) volume 0 1 :=
    (hv.inner continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  have hcross : (∫ t in (0 : ℝ)..1, (⟪v t, y 1⟫ : ℝ)) = ‖y 1‖ ^ 2 := by
    calc
      _ = ⟪y 1, y 1⟫ - ⟪y 0, y 1⟫ := by
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
          (hyc.inner continuousOn_const) _ hcint
        intro t ht
        have hd : HasDerivAt y (v t) t :=
          (hy t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
        simpa only [inner_zero_right, add_zero, zero_add] using
          hd.inner ℝ (hasDerivAt_const t (y 1))
      _ = _ := by rw [hy0, inner_zero_left, sub_zero, real_inner_self_eq_norm_sq]
  have hvariance : 0 ≤ ∫ t in (0 : ℝ)..1, ‖v t - y 1‖ ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one
      (fun t => sq_nonneg ‖v t - y 1‖)
  have hvariance_eq :
      (∫ t in (0 : ℝ)..1, ‖v t - y 1‖ ^ 2) =
        (∫ t in (0 : ℝ)..1, ‖v t‖ ^ 2) - ‖y 1‖ ^ 2 := by
    calc
      _ = ∫ t in (0 : ℝ)..1,
          ‖v t‖ ^ 2 - 2 * ⟪v t, y 1⟫ + ‖y 1‖ ^ 2 :=
        intervalIntegral.integral_congr (fun t _ => norm_sub_sq_real (v t) (y 1))
      _ = _ := by
        rw [intervalIntegral.integral_add (hvint.sub (hcint.const_mul 2))
            intervalIntegrable_const,
          intervalIntegral.integral_sub hvint (hcint.const_mul 2),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, hcross]
        simp only [sub_zero, one_smul]
        ring
  rw [hvariance_eq] at hvariance
  exact sub_nonneg.mp hvariance

/-- A Jacobi field vanishing at the left endpoint has a quantitative endpoint
pairing bound whenever its actual curvature quadratic form is bounded above.
The coefficient is nonnegative up to the one-ended Poincare threshold. -/
theorem IsJacobiFieldOn.inner_velocity_position_at_one_lower_bound
    {R : ℝ → F →L[ℝ] F} {y v : ℝ → F} {κ : ℝ}
    (hsol : IsJacobiFieldOn R 0 1 y v) (hy0 : y 0 = 0)
    (hκ0 : 0 ≤ κ) (hκ : κ ≤ (Real.pi / 2) ^ 2)
    (hupper : ∀ t ∈ Ioo (0 : ℝ) 1,
      ⟪R t (y t), y t⟫ ≤ κ * ‖y t‖ ^ 2) :
    (1 - 4 * κ / Real.pi ^ 2) * ‖y 1‖ ^ 2 ≤ ⟪v 1, y 1⟫ := by
  have hyint : IntervalIntegrable (fun t => ‖y t‖ ^ 2) volume 0 1 :=
    (hsol.contOn_fst.norm.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hvint : IntervalIntegrable (fun t => ‖v t‖ ^ 2) volume 0 1 :=
    (hsol.contOn_snd.norm.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hlower : ContinuousOn (fun t => ‖v t‖ ^ 2 - κ * ‖y t‖ ^ 2)
      (Icc (0 : ℝ) 1) :=
    (hsol.contOn_snd.norm.pow 2).sub ((hsol.contOn_fst.norm.pow 2).const_mul κ)
  have hmono : (∫ t in (0 : ℝ)..1, ‖v t‖ ^ 2 - κ * ‖y t‖ ^ 2) ≤
      ⟪v 1, y 1⟫ - ⟪v 0, y 0⟫ := by
    apply intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le zero_le_one
      (hsol.contOn_snd.inner hsol.contOn_fst)
      (fun t ht => (hsol.hasDerivAt_inner hsol.deriv_fst ht).hasDerivWithinAt)
      hlower.integrableOn_Icc
    intro t ht
    unfold indexIntegrand
    simp only [real_inner_self_eq_norm_sq]
    exact sub_le_sub_left (hupper t ht) _
  rw [hy0, inner_zero_right, sub_zero,
    intervalIntegral.integral_sub hvint (hyint.const_mul κ),
    intervalIntegral.integral_const_mul] at hmono
  have hp : (Real.pi / 2) ^ 2 * (∫ t in (0 : ℝ)..1, ‖y t‖ ^ 2) ≤
      ∫ t in (0 : ℝ)..1, ‖v t‖ ^ 2 := by
    simpa only [sub_zero, one_pow, one_mul, real_inner_self_eq_norm_sq] using
      DifferentialGeometry.Analysis.poincare_interval_of_eq_zero_left zero_le_one
        hsol.deriv_fst hsol.contOn_snd hy0
  have he := endpoint_norm_sq_le_integral_velocity_sq hsol.deriv_fst hsol.contOn_snd hy0
  let a : ℝ := (Real.pi / 2) ^ 2
  have ha : 0 < a := by dsimp only [a]; positivity
  have hcoeff : 0 ≤ 1 - κ / a :=
    sub_nonneg.mpr ((div_le_one ha).mpr hκ)
  have hweighted : κ * (∫ t in (0 : ℝ)..1, ‖y t‖ ^ 2) ≤
      (κ / a) * (∫ t in (0 : ℝ)..1, ‖v t‖ ^ 2) := by
    calc
      _ = (κ / a) * (a * (∫ t in (0 : ℝ)..1, ‖y t‖ ^ 2)) := by
        field_simp [ha.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (div_nonneg hκ0 ha.le)
  have hresult : (1 - κ / a) * ‖y 1‖ ^ 2 ≤ ⟪v 1, y 1⟫ := by
    calc
      _ ≤ (1 - κ / a) * (∫ t in (0 : ℝ)..1, ‖v t‖ ^ 2) :=
        mul_le_mul_of_nonneg_left he hcoeff
      _ = (∫ t in (0 : ℝ)..1, ‖v t‖ ^ 2) -
          (κ / a) * (∫ t in (0 : ℝ)..1, ‖v t‖ ^ 2) := by ring
      _ ≤ (∫ t in (0 : ℝ)..1, ‖v t‖ ^ 2) -
          κ * (∫ t in (0 : ℝ)..1, ‖y t‖ ^ 2) := sub_le_sub_left hweighted _
      _ ≤ _ := hmono
  have hratio : κ / a = 4 * κ / Real.pi ^ 2 := by
    dsimp only [a]
    ring
  rw [hratio] at hresult
  exact hresult

end DifferentialGeometry.Analysis.ODE
end

end

section
noncomputable section
open Set MeasureTheory
open scoped RealInnerProductSpace

namespace DifferentialGeometry.Analysis.ODE

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private theorem indexForm_nonneg_of_upper_bound
    {R : ℝ → F →L[ℝ] F} {y v : ℝ → F} {κ : ℝ}
    (hR : ContinuousOn R (Icc (0 : ℝ) 1))
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y (v t) (Icc 0 1) t)
    (hv : ContinuousOn v (Icc (0 : ℝ) 1)) (hy0 : y 0 = 0)
    (hκ : κ ≤ (Real.pi / 2) ^ 2)
    (hupper : ∀ t ∈ Ioo (0 : ℝ) 1, ⟪R t (y t), y t⟫ ≤ κ * ‖y t‖ ^ 2) :
    0 ≤ indexForm R 0 1 y v y v := by
  have hyc : ContinuousOn y (Icc (0 : ℝ) 1) :=
    fun t ht => (hy t ht).continuousWithinAt
  have hyint : IntervalIntegrable (fun t => ‖y t‖ ^ 2) volume 0 1 :=
    (hyc.norm.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hvint : IntervalIntegrable (fun t => ‖v t‖ ^ 2) volume 0 1 :=
    (hv.norm.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hint : IntervalIntegrable (indexIntegrand R y v y v) volume 0 1 :=
    (contOn_indexIntegrand hR hyc hv hyc hv).intervalIntegrable_of_Icc zero_le_one
  have hp : (Real.pi / 2) ^ 2 * (∫ t in (0 : ℝ)..1, ‖y t‖ ^ 2) ≤
      ∫ t in (0 : ℝ)..1, ‖v t‖ ^ 2 := by
    simpa only [sub_zero, one_pow, one_mul, real_inner_self_eq_norm_sq] using
      DifferentialGeometry.Analysis.poincare_interval_of_eq_zero_left zero_le_one hy hv hy0
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..1, ‖y t‖ ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one (fun t => sq_nonneg ‖y t‖)
  have hbase : 0 ≤ (∫ t in (0 : ℝ)..1, ‖v t‖ ^ 2) -
      κ * ∫ t in (0 : ℝ)..1, ‖y t‖ ^ 2 :=
    sub_nonneg.mpr ((mul_le_mul_of_nonneg_right hκ hnonneg).trans hp)
  apply hbase.trans
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub hvint (hyint.const_mul κ)]
  exact intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (hvint.sub (hyint.const_mul κ)) hint (fun t ht => by
      simp only [indexIntegrand, real_inner_self_eq_norm_sq]
      exact sub_le_sub_left (hupper t ht) _)

/-- Upper endpoint estimate for an actual Jacobi field with continuous symmetric
curvature operator and two-sided quadratic bounds. The Poincare cap derives the
nonnegative difference index; no minimality premise is required. -/
theorem IsJacobiFieldOn.inner_velocity_position_at_one_upper_bound
    {R : ℝ → F →L[ℝ] F} {y v : ℝ → F} {κ : ℝ}
    (hsol : IsJacobiFieldOn R 0 1 y v) (hy0 : y 0 = 0)
    (hR : ContinuousOn R (Icc (0 : ℝ) 1))
    (hRsymm : ∀ t, ∀ z w : F, ⟪R t z, w⟫ = ⟪z, R t w⟫)
    (hκ : κ ≤ (Real.pi / 2) ^ 2)
    (hupper : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ z : F, ⟪R t z, z⟫ ≤ κ * ‖z‖ ^ 2)
    (hlower : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ z : F, -(κ * ‖z‖ ^ 2) ≤ ⟪R t z, z⟫) :
    ⟪v 1, y 1⟫ ≤ (1 + κ / 3) * ‖y 1‖ ^ 2 := by
  let z : ℝ → F := fun t => t • y 1
  let w : ℝ → F := fun _ => y 1
  have hz : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt z (w t) (Icc 0 1) t := by
    intro t _
    simpa only [z, w, one_smul, id_eq] using
      ((hasDerivAt_id t).smul_const (y 1)).hasDerivWithinAt (s := Icc 0 1)
  have hw : ContinuousOn w (Icc (0 : ℝ) 1) := continuousOn_const
  have hz0 : z 0 = y 0 := by simp only [z, zero_smul, hy0]
  have hz1 : z 1 = y 1 := by simp only [z, one_smul]
  have hsub : 0 ≤ indexForm R 0 1 (z - y) (w - v) (z - y) (w - v) := by
    apply indexForm_nonneg_of_upper_bound hR
      (fun t ht => (hz t ht).sub (hsol.deriv_fst t ht)) (hw.sub hsol.contOn_snd)
      (by simp only [Pi.sub_apply, hz0, sub_self]) hκ
    intro t ht
    exact hupper t ht ((z - y) t)
  have hcomparison := hsol.indexForm_le zero_le_one hR hRsymm hz hw hz0 hz1 hsub
  have hendpoint : indexForm R 0 1 y v y v = ⟪v 1, y 1⟫ := by
    rw [hsol.indexForm_eq_sub zero_le_one hR hsol.deriv_fst hsol.contOn_snd,
      hy0, inner_zero_right, sub_zero]
  rw [hendpoint] at hcomparison
  apply hcomparison.trans
  have hzc : ContinuousOn z (Icc (0 : ℝ) 1) :=
    fun t ht => (hz t ht).continuousWithinAt
  have hint : IntervalIntegrable (indexIntegrand R z w z w) volume 0 1 :=
    (contOn_indexIntegrand hR hzc hw hzc hw).intervalIntegrable_of_Icc zero_le_one
  have hpoly : IntervalIntegrable (fun t : ℝ =>
      ‖y 1‖ ^ 2 + κ * t ^ 2 * ‖y 1‖ ^ 2) volume 0 1 := by
    exact (show Continuous (fun t : ℝ =>
      ‖y 1‖ ^ 2 + κ * t ^ 2 * ‖y 1‖ ^ 2) by fun_prop).intervalIntegrable _ _
  calc
    indexForm R 0 1 z w z w ≤
        ∫ t in (0 : ℝ)..1, ‖y 1‖ ^ 2 + κ * t ^ 2 * ‖y 1‖ ^ 2 := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hint hpoly
      intro t ht
      have h := hlower t ht (z t)
      have hnorm : ‖z t‖ ^ 2 = t ^ 2 * ‖y 1‖ ^ 2 := by
        simp only [z, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      rw [hnorm] at h
      simp only [indexIntegrand, w, real_inner_self_eq_norm_sq]
      nlinarith only [h]
    _ = (1 + κ / 3) * ‖y 1‖ ^ 2 := by
      have hconst : IntervalIntegrable (fun _ : ℝ => ‖y 1‖ ^ 2) volume 0 1 :=
        intervalIntegrable_const
      have hquad : IntervalIntegrable
          (fun t : ℝ => κ * t ^ 2 * ‖y 1‖ ^ 2) volume 0 1 :=
        (show Continuous (fun t : ℝ => κ * t ^ 2 * ‖y 1‖ ^ 2) by
          fun_prop).intervalIntegrable 0 1
      rw [intervalIntegral.integral_add hconst hquad,
        intervalIntegral.integral_const, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_const_mul, _root_.integral_pow]
      norm_num
      ring

end DifferentialGeometry.Analysis.ODE
end

end

end

section
noncomputable section
open Set

namespace DifferentialGeometry.Analysis.ODE

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem interpolation_error_le_of_velocity_lipschitz
    {y v : ℝ → F} {L : ℝ} (hL : 0 ≤ L)
    (hy : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y (v s) (Icc 0 1) s)
    (hv : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      ‖v s - v u‖ ≤ L * |s - u|)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖y t - ((1 - t) • y 0 + t • y 1)‖ ≤ L * t * (1 - t) := by
  let w : ℝ → F := fun s => y s - s • v t
  have hwd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt w (v s - v t) (Icc 0 1) s := by
    simpa only [w, one_smul, id_eq, Pi.sub_apply] using!
      (hy s hs).sub (((hasDerivAt_id s).smul_const (v t)).hasDerivWithinAt)
  have hleftsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc le_rfl ht.2
  have hrightsub : Icc t (1 : ℝ) ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc ht.1 le_rfl
  have hleft : ‖(y t - t • v t) - y 0‖ ≤ L * t ^ 2 := by
    have hd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) : ‖v s - v t‖ ≤ L * t := by
      apply (hv s (hleftsub hs) t ht).trans
      apply mul_le_mul_of_nonneg_left _ hL
      rw [abs_of_nonpos (sub_nonpos.mpr hs.2)]
      linarith [hs.1]
    have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => (hwd s (hleftsub hs)).mono hleftsub) hd
      (convex_Icc (0 : ℝ) t) (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
    simpa only [w, zero_smul, sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1,
      pow_two, mul_assoc] using hh
  have hright : ‖(y 1 - v t) - (y t - t • v t)‖ ≤ L * (1 - t) ^ 2 := by
    have hd (s : ℝ) (hs : s ∈ Icc t (1 : ℝ)) :
        ‖v s - v t‖ ≤ L * (1 - t) := by
      apply (hv s (hrightsub hs) t ht).trans
      apply mul_le_mul_of_nonneg_left _ hL
      rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
      linarith [hs.2]
    have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => (hwd s (hrightsub hs)).mono hrightsub) hd
      (convex_Icc t (1 : ℝ)) (left_mem_Icc.mpr ht.2) (right_mem_Icc.mpr ht.2)
    simpa only [w, one_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2),
      pow_two, mul_assoc] using hh
  have hid : y t - ((1 - t) • y 0 + t • y 1) =
      (1 - t) • ((y t - t • v t) - y 0) -
        t • ((y 1 - v t) - (y t - t • v t)) := by module
  calc
    _ = ‖(1 - t) • ((y t - t • v t) - y 0) -
        t • ((y 1 - v t) - (y t - t • v t))‖ := congrArg norm hid
    _ ≤ ‖(1 - t) • ((y t - t • v t) - y 0)‖ +
        ‖t • ((y 1 - v t) - (y t - t • v t))‖ := norm_sub_le _ _
    _ = (1 - t) * ‖(y t - t • v t) - y 0‖ +
        t * ‖(y 1 - v t) - (y t - t • v t)‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
        Real.norm_of_nonneg ht.1]
    _ ≤ (1 - t) * (L * t ^ 2) + t * (L * (1 - t) ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left hleft (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left hright ht.1)
    _ = L * t * (1 - t) := by ring

/-- An actual Jacobi equation on the unit interval with operator norm at most
κ≤1/2 has a dimension-free weighted two-endpoint bound. Continuity of the
operator, completeness and an inner product are not additional hypotheses. -/
theorem IsJacobiFieldOn.norm_le_two_endpoint_interpolation
    {R : ℝ → F →L[ℝ] F} {y v : ℝ → F} {κ : ℝ}
    (hsol : IsJacobiFieldOn R 0 1 y v) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 2)
    (hR : ∀ s ∈ Icc (0 : ℝ) 1, ‖R s‖ ≤ κ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖y t‖ ≤ 2 * ((1 - t) * ‖y 0‖ + t * ‖y 1‖) := by
  obtain ⟨q, hq, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) hsol.contOn_fst.norm
  let M : ℝ := ‖y q‖
  have hM0 : 0 ≤ M := norm_nonneg _
  have hmax' (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ‖y s‖ ≤ M := hmax hs
  have hacc (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ‖-(R s) (y s)‖ ≤ κ * M := by
    rw [norm_neg]
    exact ((R s).le_opNorm (y s)).trans
      (mul_le_mul (hR s hs) (hmax' s hs) (norm_nonneg _) hκ0)
  have hv (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
      (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : ‖v s - v u‖ ≤ (κ * M) * |s - u| := by
    simpa only [Real.norm_eq_abs] using
      (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hsol.deriv_snd hacc
        (convex_Icc (0 : ℝ) 1) hu hs)
  have herror (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖y s - ((1 - s) • y 0 + s • y 1)‖ ≤ κ * M * s * (1 - s) :=
    interpolation_error_le_of_velocity_lipschitz (mul_nonneg hκ0 hM0)
      hsol.deriv_fst hv hs
  have hlinear (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖(1 - s) • y 0 + s • y 1‖ ≤ (1 - s) * ‖y 0‖ + s * ‖y 1‖ := by
    simpa only [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs.2),
      Real.norm_of_nonneg hs.1] using norm_add_le ((1 - s) • y 0) (s • y 1)
  have hpoint (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖y s‖ ≤ (1 - s) * ‖y 0‖ + s * ‖y 1‖ + κ * M * s * (1 - s) := by
    calc
      _ ≤ ‖y s - ((1 - s) • y 0 + s • y 1)‖ +
          ‖(1 - s) • y 0 + s • y 1‖ := norm_le_norm_sub_add _ _
      _ ≤ κ * M * s * (1 - s) + ((1 - s) * ‖y 0‖ + s * ‖y 1‖) :=
        add_le_add (herror s hs) (hlinear s hs)
      _ = _ := add_comm _ _
  have hM : M ≤ 2 * (‖y 0‖ + ‖y 1‖) := by
    have hlin : (1 - q) * ‖y 0‖ + q * ‖y 1‖ ≤ ‖y 0‖ + ‖y 1‖ := by
      have ha := mul_le_mul_of_nonneg_right (show 1 - q ≤ 1 by linarith [hq.1])
        (norm_nonneg (y 0))
      have hb := mul_le_mul_of_nonneg_right hq.2 (norm_nonneg (y 1))
      linarith only [ha, hb]
    have hw : q * (1 - q) ≤ 1 := by nlinarith [hq.2, sq_nonneg q]
    have he : κ * M * q * (1 - q) ≤ κ * M := by
      nlinarith only [mul_le_mul_of_nonneg_left hw (mul_nonneg hκ0 hM0)]
    have hp := hpoint q hq
    change M ≤ _ at hp
    have hc := mul_le_mul_of_nonneg_right hκ hM0
    nlinarith only [hp, hlin, he, hc]
  have hweight : t * (1 - t) * (‖y 0‖ + ‖y 1‖) ≤
      (1 - t) * ‖y 0‖ + t * ‖y 1‖ := by
    nlinarith [mul_nonneg (sq_nonneg (1 - t)) (norm_nonneg (y 0)),
      mul_nonneg (sq_nonneg t) (norm_nonneg (y 1))]
  have htw : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  have herr : κ * M * t * (1 - t) ≤ (1 - t) * ‖y 0‖ + t * ‖y 1‖ := by
    calc
      _ = (κ * (t * (1 - t))) * M := by ring
      _ ≤ (κ * (t * (1 - t))) * (2 * (‖y 0‖ + ‖y 1‖)) :=
        mul_le_mul_of_nonneg_left hM (mul_nonneg hκ0 htw)
      _ = (2 * κ) * (t * (1 - t) * (‖y 0‖ + ‖y 1‖)) := by ring
      _ ≤ 1 * (t * (1 - t) * (‖y 0‖ + ‖y 1‖)) :=
        mul_le_mul_of_nonneg_right (by linarith only [hκ])
          (mul_nonneg htw (add_nonneg (norm_nonneg _) (norm_nonneg _)))
      _ = t * (1 - t) * (‖y 0‖ + ‖y 1‖) := one_mul _
      _ ≤ _ := hweight
  linarith only [hpoint t ht, herr]

end DifferentialGeometry.Analysis.ODE
end

end

/-! # Jacobi displacement from the initial velocity

The two-endpoint estimate bounds acceleration by a linear function of time.
Two integrations and absorption compare the actual endpoint to its initial
velocity. No continuity of the curvature coefficient or completeness is assumed.
-/
noncomputable section
open Set MeasureTheory
namespace DifferentialGeometry.Analysis.ODE
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A Jacobi field vanishing initially differs at time one from its initial
velocity by a controlled curvature error. -/
theorem IsJacobiFieldOn.norm_position_sub_initial_velocity_at_one_le
    {R : ℝ → F →L[ℝ] F} {y v : ℝ → F} {κ : ℝ}
    (hsol : IsJacobiFieldOn R 0 1 y v) (hy0 : y 0 = 0)
    (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 2)
    (hR : ∀ t ∈ Icc (0 : ℝ) 1, ‖R t‖ ≤ κ) :
    ‖y 1 - v 0‖ ≤ κ / (3 - κ) * ‖v 0‖ := by
  have hy (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖y t‖ ≤ 2 * t * ‖y 1‖ := by
    simpa only [hy0, norm_zero, mul_zero, zero_add, mul_assoc] using
      hsol.norm_le_two_endpoint_interpolation hκ0 hκ hR ht
  have hdv (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt v (-(R t) (y t)) t :=
    (hsol.deriv_snd t (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
  have hv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖v t - v 0‖ ≤ κ * ‖y 1‖ * t ^ 2 := by
    have hbound : ∀ᵐ s : ℝ, s ∈ Ioo 0 t →
        ‖deriv v s‖ ≤ (2 * κ * ‖y 1‖) * s ^ (1 : ℝ) := by
      apply ae_of_all
      intro s hs
      have hs1 : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans_le ht.2⟩
      rw [(hdv s hs1).deriv, norm_neg, Real.rpow_one]
      calc
        _ ≤ ‖R s‖ * ‖y s‖ := (R s).le_opNorm _
        _ ≤ κ * (2 * s * ‖y 1‖) :=
          mul_le_mul (hR s (Ioo_subset_Icc_self hs1))
            (hy s (Ioo_subset_Icc_self hs1)) (norm_nonneg _) hκ0
        _ = _ := by ring
    have h := DifferentialGeometry.Analysis.norm_sub_le_of_norm_deriv_le_rpow
      ht.1 (by norm_num : (-1 : ℝ) < 1)
      (hsol.contOn_snd.mono (Icc_subset_Icc le_rfl ht.2))
      (fun s hs => (hdv s ⟨hs.1, hs.2.trans_le ht.2⟩).differentiableAt.differentiableWithinAt)
      hbound
    norm_num only [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two] at h
    exact h.trans_eq (by ring)
  let f := fun t : ℝ => y t - t • v 0
  have hdf (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt f (v t - v 0) t := by
    simpa only [f, Pi.sub_apply, id_eq, one_smul] using!
      ((hsol.deriv_fst t (Ioo_subset_Icc_self ht)).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)).sub ((hasDerivAt_id t).smul_const (v 0))
  have hf : ContinuousOn f (Icc (0 : ℝ) 1) :=
    hsol.contOn_fst.sub (continuousOn_id.smul continuousOn_const)
  have herr : ‖y 1 - v 0‖ ≤ κ * ‖y 1‖ / 3 := by
    have hbound : ∀ᵐ s : ℝ, s ∈ Ioo 0 1 →
        ‖deriv f s‖ ≤ (κ * ‖y 1‖) * s ^ (2 : ℝ) := by
      apply ae_of_all
      intro s hs
      rw [(hdf s hs).deriv, Real.rpow_two]
      exact hv s (Ioo_subset_Icc_self hs)
    have h := DifferentialGeometry.Analysis.norm_sub_le_of_norm_deriv_le_rpow
      (show (0 : ℝ) ≤ 1 by norm_num) (by norm_num : (-1 : ℝ) < 2)
      hf
      (fun s hs => (hdf s hs).differentiableAt.differentiableWithinAt) hbound
    simpa only [f, one_smul, zero_smul, hy0, sub_zero, sub_self, Real.one_rpow,
      mul_one, show (2 : ℝ) + 1 = 3 by norm_num] using h
  have htriangle : ‖y 1‖ ≤ ‖y 1 - v 0‖ + ‖v 0‖ := norm_le_norm_sub_add _ _
  have hden : 0 < 3 - κ := by linarith
  have habsorb : (3 - κ) * ‖y 1 - v 0‖ ≤ κ * ‖v 0‖ := by
    nlinarith [mul_le_mul_of_nonneg_left htriangle hκ0]
  calc
    _ ≤ (κ * ‖v 0‖) / (3 - κ) := (le_div_iff₀ hden).2 (by nlinarith only [habsorb])
    _ = _ := by ring

end DifferentialGeometry.Analysis.ODE
end
