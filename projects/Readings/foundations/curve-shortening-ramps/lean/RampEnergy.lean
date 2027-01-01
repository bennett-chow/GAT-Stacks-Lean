/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From vertical speed to the integrated error in area comparison

A ramp is a curve with a positive component of unit tangent along an auxiliary circle.
The first estimate bounds the square of this component at any point of a single
arclength interval. The second bounds the time integral of the error majorant.
The third theorem assembles both arguments, allowing the arclength interval to vary.
An integrating factor then carries an error with a given slope bound to the last time.
The last theorem shows how the two area comparisons give that slope bound.

These are real analysis statements. The interpretation of the vertical component,
the length dissipation, the two slope inequalities and the flow are separate inputs.
-/

noncomputable section
open MeasureTheory Set

namespace RicciFlow.Poincare.RampEnergy

private theorem two_mem {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) :
    MemLp f 2 (volume.restrict (Icc a b)) := by
  apply (memLp_two_iff_integrable_sq_norm
    (hf.integrableOn_compact isCompact_Icc).aestronglyMeasurable).mpr
  exact (hf.norm.pow 2).integrableOn_compact isCompact_Icc

private theorem cs {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hf0 : ∀ s ∈ Icc a b, 0 ≤ f s) (hg0 : ∀ s ∈ Icc a b, 0 ≤ g s) :
    (∫ s in Icc a b, f s * g s) ≤
      Real.sqrt (∫ s in Icc a b, f s ^ 2) * Real.sqrt (∫ s in Icc a b, g s ^ 2) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict (Icc a b))
    (f := f) (g := g) Real.HolderConjugate.two_two
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs using hf0 s hs)
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs using hg0 s hs)
    (by simpa using two_mem hf) (by simpa using two_mem hg)
  simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using h

private theorem osc {a b x y : ℝ} {f g : ℝ → ℝ}
    (hd : ∀ s ∈ Icc a b, HasDerivAt f (g s) s) (hg : ContinuousOn g (Icc a b))
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    f x - f y ≤ ∫ s in Icc a b, |g s| := by
  have hsub := uIcc_subset_Icc hy hx
  have hi : IntervalIntegrable g volume y x := (hg.mono hsub).intervalIntegrable
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => hd s (hsub hs)) hi]
  calc
    _ ≤ ‖∫ s in y..x, g s‖ := le_abs_self _
    _ ≤ ∫ s in uIoc y x, ‖g s‖ := intervalIntegral.norm_integral_le_integral_norm_uIoc
    _ ≤ ∫ s in Icc a b, ‖g s‖ := setIntegral_mono_set
      (hg.norm.integrableOn_compact isCompact_Icc)
      (Filter.Eventually.of_forall fun s => norm_nonneg _)
      (Filter.Eventually.of_forall fun _ h => hsub (uIoc_subset_uIcc h))
    _ = _ := by simp only [Real.norm_eq_abs]

-- BEGIN READER vertical_sq_le
/-- On an arclength interval [0,L], u is the vertical component, v its derivative
and k bounds |v|. A degree-one ramp has integral of u equal to its circumference. -/
theorem vertical_sq_le {L lam : ℝ} {u v k : ℝ → ℝ} (hL : 0 < L)
    (hd : ∀ s ∈ Icc 0 L, HasDerivAt u (v s) s)
    (hv : ContinuousOn v (Icc 0 L)) (hk : ContinuousOn k (Icc 0 L))
    (hu : ∀ s ∈ Icc 0 L, u s ∈ Icc (0 : ℝ) 1)
    (hslope : ∀ s ∈ Icc 0 L, |v s| ≤ k s)
    (hturn : (∫ s in Icc 0 L, u s) = lam) {x : ℝ} (hx : x ∈ Icc 0 L) :
    u x ^ 2 ≤ (lam / L) ^ 2 + 2 * Real.sqrt (lam * ∫ s in Icc 0 L, k s ^ 2) := by
  have hc : ContinuousOn u (Icc 0 L) :=
    continuousOn_of_forall_continuousAt fun s hs => (hd s hs).continuousAt
  have hu0 : ∀ s ∈ Icc 0 L, 0 ≤ u s := fun s hs => (hu s hs).1
  have hk0 : ∀ s ∈ Icc 0 L, 0 ≤ k s := fun s hs => (abs_nonneg _).trans (hslope s hs)
  obtain ⟨y, hy, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hL.le) hc
  have hyavg : u y ≤ lam / L := by
    rw [le_div_iff₀ hL, ← hturn]
    have h := intervalIntegral.integral_mono_on (μ := volume) hL.le
      (intervalIntegrable_const (c := u y)) (hc.intervalIntegrable_of_Icc hL.le)
      (fun s hs => hmin hs)
    rwa [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm,
      intervalIntegral.integral_of_le hL.le, ← integral_Icc_eq_integral_Ioc] at h
  have h2 : (∫ s in Icc 0 L, u s ^ 2) ≤ lam := by
    rw [← hturn]
    apply integral_mono_ae ((hc.pow 2).integrableOn_compact isCompact_Icc)
      (hc.integrableOn_compact isCompact_Icc)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    change u s ^ 2 ≤ u s
    rw [sq]
    exact mul_le_of_le_one_right (hu s hs).1 (hu s hs).2
  have hosc : u x ^ 2 - u y ^ 2 ≤ ∫ s in Icc 0 L, |2 * u s * v s| := by
    apply osc (f := fun t => u t ^ 2) _ ((continuousOn_const.mul hc).mul hv) hx hy
    intro s hs
    simpa using (hd s hs).fun_pow 2
  have hpos : 0 ≤ lam := by
    rw [← hturn]
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs using hu0 s hs
  calc
    _ ≤ u y ^ 2 + ∫ s in Icc 0 L, |2 * u s * v s| := by linarith
    _ ≤ (lam / L) ^ 2 + ∫ s in Icc 0 L, 2 * (u s * k s) := by
      apply add_le_add (pow_le_pow_left₀ (hu0 y hy) hyavg 2)
      apply integral_mono_ae (f := fun t => |2 * u t * v t|) (g := fun t => 2 * (u t * k t))
        (((continuousOn_const.mul hc).mul hv).abs.integrableOn_compact
        isCompact_Icc) ((continuousOn_const.mul (hc.mul hk)).integrableOn_compact isCompact_Icc)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have h := hu0 s hs
      change |2 * u s * v s| ≤ 2 * (u s * k s)
      rw [abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) h), mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hslope s hs) h) (by norm_num)
    _ ≤ _ := by
      rw [integral_const_mul, Real.sqrt_mul hpos]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        ((cs hc hk hu0 hk0).trans (mul_le_mul_of_nonneg_right
          (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _))) (by norm_num))
-- END READER vertical_sq_le

private theorem l2_bound {a b A B E : ℝ} (hab : a ≤ b) (hB : 0 ≤ B)
    {f F : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) (hF : ContinuousOn F (Icc a b))
    (hf0 : ∀ t ∈ Icc a b, 0 ≤ f t) (hF0 : ∀ t ∈ Icc a b, 0 ≤ F t)
    (hA : 0 ≤ A) (hE : (∫ t in Icc a b, F t) ≤ E)
    (hbound : ∀ t ∈ Icc a b, f t ≤ A + B * Real.sqrt (F t)) :
    Real.sqrt (∫ t in Icc a b, f t ^ 2) ≤ A * Real.sqrt (b - a) + B * Real.sqrt E := by
  let X := Real.sqrt (∫ t in Icc a b, f t ^ 2)
  have hX : 0 ≤ X := Real.sqrt_nonneg _
  rcases hX.eq_or_lt with hz | hx
  · change X ≤ _
    rw [← hz]
    positivity
  -- Pair f with 1 and then with √F. The second pairing uses the energy budget.
  have h1 : (∫ t in Icc a b, f t) ≤ X * Real.sqrt (b - a) := by
    have h := cs hf (g := fun _ => (1 : ℝ)) continuousOn_const hf0 (fun _ _ => zero_le_one)
    have hc : (∫ _t in Icc a b, (1 : ℝ)) = b - a := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
        intervalIntegral.integral_const, smul_eq_mul, mul_one]
    simpa only [one_pow, mul_one, hc, X] using h
  have h2 : (∫ t in Icc a b, f t * Real.sqrt (F t)) ≤ X * Real.sqrt E := by
    refine (cs hf hF.sqrt hf0 fun _ _ => Real.sqrt_nonneg _).trans ?_
    apply mul_le_mul_of_nonneg_left _ hX
    apply Real.sqrt_le_sqrt
    refine le_trans (le_of_eq ?_) hE
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact Real.sq_sqrt (hF0 t ht)
  have hn : 0 ≤ ∫ t in Icc a b, f t ^ 2 := integral_nonneg fun _ => sq_nonneg _
  -- Multiply the pointwise bound by f, integrate, then cancel the positive norm.
  apply le_of_mul_le_mul_left _ hx
  calc
    X * X = ∫ t in Icc a b, f t ^ 2 := Real.mul_self_sqrt hn
    _ ≤ ∫ t in Icc a b, A * f t + B * (f t * Real.sqrt (F t)) := by
      apply integral_mono_ae ((hf.pow 2).integrableOn_compact isCompact_Icc)
        (((continuousOn_const.mul hf).add
          (continuousOn_const.mul (hf.mul hF.sqrt))).integrableOn_compact isCompact_Icc)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      change f t ^ 2 ≤ A * f t + B * (f t * Real.sqrt (F t))
      nlinarith only [mul_le_mul_of_nonneg_left (hbound t ht) (hf0 t ht)]
    _ = A * (∫ t in Icc a b, f t) + B * (∫ t in Icc a b, f t * Real.sqrt (F t)) := by
      rw [integral_add (f := fun t => A * f t) (g := fun t => B * (f t * Real.sqrt (F t)))
        ((hf.integrableOn_compact isCompact_Icc).const_mul A)
        (((hf.mul hF.sqrt).integrableOn_compact isCompact_Icc).const_mul B),
        integral_const_mul, integral_const_mul]
    _ ≤ A * (X * Real.sqrt (b - a)) + B * (X * Real.sqrt E) :=
      add_le_add (mul_le_mul_of_nonneg_left h1 hA) (mul_le_mul_of_nonneg_left h2 hB)
    _ = _ := by ring

-- BEGIN READER projection_cost_le
/-- Integrate both terms in the area comparison using only the energy bound.
Here h is the maximum vertical component, T the total curvature, F the integral
of squared curvature, len the length, L a lower length bound and E a common bound for length
and the time integral of F. -/
theorem projection_cost_le {a b L lam E C : ℝ} (hab : a ≤ b) (hL : 0 < L)
    (hlam : 0 ≤ lam) (hE : 0 ≤ E) (hC : 0 ≤ C)
    {h T F len : ℝ → ℝ} (hlength : ∀ t ∈ Icc a b, L ≤ len t)
    (hh : ContinuousOn h (Icc a b))
    (hT : ContinuousOn T (Icc a b)) (hF : ContinuousOn F (Icc a b))
    (hT0 : ∀ t ∈ Icc a b, 0 ≤ T t) (hF0 : ∀ t ∈ Icc a b, 0 ≤ F t)
    (hangle : ∀ t ∈ Icc a b, h t ^ 2 ≤ (lam / len t) ^ 2 + 2 * Real.sqrt (lam * F t))
    (hturn : ∀ t ∈ Icc a b, T t ≤ Real.sqrt (E * F t))
    (henergy : (∫ t in Icc a b, F t) ≤ E) :
    (∫ t in Icc a b, 4 * h t ^ 2 * (C + T t)) ≤
      4 * ((lam / L) ^ 2 * Real.sqrt (b - a) + 2 * Real.sqrt (lam * E)) *
        (C * Real.sqrt (b - a) + E) := by
  have hfirst := l2_bound (f := fun t => h t ^ 2) (A := (lam / L) ^ 2)
    (B := 2 * Real.sqrt lam) hab (by positivity) (hh.pow 2) hF
    (fun _ _ => sq_nonneg _) hF0 (sq_nonneg _) henergy (by
      intro t ht
      have hm : lam / len t ≤ lam / L :=
        div_le_div_of_nonneg_left hlam hL (hlength t ht)
      have hs := pow_le_pow_left₀ (div_nonneg hlam (hL.le.trans (hlength t ht))) hm 2
      refine (hangle t ht).trans (add_le_add hs ?_)
      rw [Real.sqrt_mul hlam, mul_assoc])
  have hsecond := l2_bound (f := fun t => C + T t) (A := C)
    (B := Real.sqrt E) hab (Real.sqrt_nonneg _) (continuousOn_const.add hT) hF
    (fun t ht => add_nonneg hC (hT0 t ht)) hF0 hC henergy (by
      intro t ht
      exact add_le_add le_rfl ((hturn t ht).trans_eq (Real.sqrt_mul hE _)))
  rw [Real.mul_self_sqrt hE] at hsecond
  have hcs := cs (f := fun t => h t ^ 2) (g := fun t => C + T t)
    (hh.pow 2) (continuousOn_const.add hT) (fun _ _ => sq_nonneg _)
    (fun t ht => add_nonneg hC (hT0 t ht))
  simp only [mul_assoc, integral_const_mul, Real.sqrt_mul hlam]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [mul_assoc] at hfirst
  exact hcs.trans (mul_le_mul hfirst hsecond (Real.sqrt_nonneg _) (by positivity))
-- END READER projection_cost_le

-- BEGIN READER projection_cost_of_slices
/-- Apply the two estimates on a family of arclength intervals.
The choice of x need not be continuous in time. Only the attained values h
and the two curvature integrals are assumed continuous. -/
theorem projection_cost_of_slices {a b L lam E C : ℝ} (hab : a ≤ b) (hL : 0 < L)
    (hlam : 0 ≤ lam) (hE : 0 ≤ E) (hC : 0 ≤ C)
    {h T F len : ℝ → ℝ} (hlength : ∀ t ∈ Icc a b, len t ∈ Icc L E)
    (hh : ContinuousOn h (Icc a b))
    (hT : ContinuousOn T (Icc a b)) (hF : ContinuousOn F (Icc a b))
    (henergy : (∫ t in Icc a b, F t) ≤ E)
    {u v k : ℝ → ℝ → ℝ}
    (hd : ∀ t ∈ Icc a b, ∀ s ∈ Icc 0 (len t), HasDerivAt (u t) (v t s) s)
    (hv : ∀ t ∈ Icc a b, ContinuousOn (v t) (Icc 0 (len t)))
    (hk : ∀ t ∈ Icc a b, ContinuousOn (k t) (Icc 0 (len t)))
    (hu : ∀ t ∈ Icc a b, ∀ s ∈ Icc 0 (len t), u t s ∈ Icc (0 : ℝ) 1)
    (hslope : ∀ t ∈ Icc a b, ∀ s ∈ Icc 0 (len t), |v t s| ≤ k t s)
    (hturn : ∀ t ∈ Icc a b, (∫ s in Icc 0 (len t), u t s) = lam)
    (htotal : ∀ t ∈ Icc a b, (∫ s in Icc 0 (len t), k t s) = T t)
    (hsquare : ∀ t ∈ Icc a b, (∫ s in Icc 0 (len t), k t s ^ 2) = F t)
    (hhit : ∀ t ∈ Icc a b, ∃ x ∈ Icc 0 (len t), u t x = h t) :
    (∫ t in Icc a b, 4 * h t ^ 2 * (C + T t)) ≤
      4 * ((lam / L) ^ 2 * Real.sqrt (b - a) + 2 * Real.sqrt (lam * E)) *
        (C * Real.sqrt (b - a) + E) := by
  have hlen : ∀ t ∈ Icc a b, 0 < len t := fun t ht => hL.trans_le (hlength t ht).1
  have hk0 : ∀ t ∈ Icc a b, ∀ s ∈ Icc 0 (len t), 0 ≤ k t s :=
    fun t ht s hs => (abs_nonneg _).trans (hslope t ht s hs)
  refine projection_cost_le hab hL hlam hE hC (fun t ht => (hlength t ht).1)
    hh hT hF ?_ ?_ ?_ ?_ henergy
  · intro t ht
    rw [← htotal t ht]
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs using hk0 t ht s hs
  · intro t ht
    rw [← hsquare t ht]
    exact integral_nonneg fun _ => sq_nonneg _
  · intro t ht
    obtain ⟨x, hx, heq⟩ := hhit t ht
    rw [← heq, ← hsquare t ht]
    exact vertical_sq_le (hlen t ht) (hd t ht) (hv t ht) (hk t ht)
      (hu t ht) (hslope t ht) (hturn t ht) hx
  · intro t ht
    have hc : (∫ _s in Icc 0 (len t), (1 : ℝ)) = len t := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hlen t ht).le,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    have hcs := cs (f := fun _ => (1 : ℝ)) continuousOn_const (hk t ht)
      (fun _ _ => zero_le_one) (hk0 t ht)
    simp only [one_pow, one_mul, hc, htotal t ht, hsquare t ht] at hcs
    rw [Real.sqrt_mul hE]
    exact hcs.trans (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (hlength t ht).2) (Real.sqrt_nonneg _))
-- END READER projection_cost_of_slices

open Filter
open scoped Topology

-- BEGIN READER weighted_error_le
/-- Compare an area difference w with its integrated error J without
differentiating w. The right slope bound is written with every strict tolerance.
P is a positive integrating factor and W bounds P(t) / P(b). -/
theorem weighted_error_le {a b W : ℝ} (hab : a ≤ b)
    {w P J m : ℝ → ℝ} (hw : ContinuousOn w (Icc a b)) (ha : w a = 0)
    (hP : ContinuousOn P (Icc a b)) (hJ : ContinuousOn J (Icc a b))
    (hpos : ∀ t ∈ Icc a b, 0 < P t) (hJ0 : ∀ t ∈ Icc a b, 0 ≤ J t)
    (hW : ∀ t ∈ Icc a b, P t ≤ P b * W)
    (hd : ∀ t ∈ Ico a b, HasDerivWithinAt P (m t * P t) (Ici t) t)
    (hs : ∀ t ∈ Ico a b, ∀ r, J t - m t * w t < r →
      ∀ᶠ z in 𝓝[>] t, slope w t z < r) :
    w b ≤ W * ∫ t in Icc a b, J t := by
  have hPJ : ContinuousOn (fun t => P t * J t) (Icc a b) := hP.mul hJ
  let B := fun x => ∫ t in a..x, P t * J t
  -- The primitive has a right derivative even at the left endpoint.
  have hB : ContinuousOn B (Icc a b) := by
    have hu : ContinuousOn (fun t => P t * J t) (uIcc a b) := by
      rwa [uIcc_of_le hab]
    simpa only [uIcc_of_le hab, B] using intervalIntegral.continuousOn_primitive_interval
      (μ := volume) (hu.integrableOn_compact isCompact_uIcc)
  have hB' : ∀ t ∈ Ico a b, HasDerivWithinAt B (P t * J t) (Ici t) t := by
    intro t ht
    have hmem : Icc a b ∈ 𝓝[>] t :=
      mem_of_superset (Icc_mem_nhdsGT ht.2) (Icc_subset_Icc_left ht.1)
    apply intervalIntegral.integral_hasDerivWithinAt_right (t := Ioi t)
    · exact (hPJ.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1
    · exact ⟨Icc a b, hmem, hPJ.aestronglyMeasurable measurableSet_Icc⟩
    · exact (hPJ t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin hmem
  have hcomp : P b * w b ≤ B b := by
    refine image_le_of_liminf_slope_right_le_deriv_boundary (f := fun t => P t * w t)
      (hP.mul hw) (by simp [B, ha]) hB hB' ?_ (right_mem_Icc.mpr hab)
    intro t ht r hr
    have ht' : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩
    have hp := hpos t ht'
    have hmem : Icc a b ∈ 𝓝[>] t :=
      mem_of_superset (Icc_mem_nhdsGT ht.2) (Icc_subset_Icc_left ht.1)
    have hw' : Tendsto w (𝓝[>] t) (𝓝 (w t)) :=
      (hw t ht').mono_of_mem_nhdsWithin hmem
    have hP' : Tendsto (slope P t) (𝓝[>] t) (𝓝 (m t * P t)) :=
      (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).mp (hd t ht).Ioi_of_Ici
    -- Split the strict margin between the two terms of the product rule.
    let q := J t - m t * w t + ((r - P t * J t) / 2) / P t
    have hq : J t - m t * w t < q :=
      lt_add_of_pos_right _ (div_pos (half_pos (sub_pos.mpr hr)) hp)
    have hstrict : P t * q + w t * (m t * P t) < r := by
      dsimp [q]
      rw [mul_add, mul_div_cancel₀ _ hp.ne']
      linarith
    have hc : Tendsto (fun z => P t * q + w z * slope P t z) (𝓝[>] t)
        (𝓝 (P t * q + w t * (m t * P t))) :=
      tendsto_const_nhds.add (hw'.mul hP')
    apply Eventually.frequently
    filter_upwards [hs t ht q hq, hc.eventually_lt_const hstrict] with z hz hz'
    calc
      slope (fun t => P t * w t) t z =
          P t * slope w t z + w z * slope P t z := by
        simp only [slope_def_field, div_eq_mul_inv]
        ring
      _ < _ := lt_trans (add_lt_add_left (mul_lt_mul_of_pos_left hz hp) _) hz'
  apply le_of_mul_le_mul_left _ (hpos b (right_mem_Icc.mpr hab))
  calc
    _ ≤ B b := hcomp
    _ ≤ ∫ t in a..b, P b * W * J t :=
      intervalIntegral.integral_mono_on hab (hPJ.intervalIntegrable_of_Icc hab)
        ((continuousOn_const.mul hJ).intervalIntegrable_of_Icc hab)
        (fun t ht => mul_le_mul_of_nonneg_right (hW t ht) (hJ0 t ht))
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hab,
        integral_Icc_eq_integral_Ioc, mul_assoc]
-- END READER weighted_error_le

-- BEGIN READER area_gap_le
/-- Use the swept annulus and the immersed estimate at the times where each
is useful. The scalar barrier y has the same initial area as f. In the ramp
application c is 2π and C absorbs the zeroth order terms of the coarse bound. -/
theorem area_gap_le {a b W B C c : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    {f y h T m P : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hy : ContinuousOn y (Icc a b)) (ha : f a = y a)
    (hh : ContinuousOn h (Icc a b)) (hT : ContinuousOn T (Icc a b))
    (hT0 : ∀ t ∈ Icc a b, 0 ≤ T t)
    (hP : ContinuousOn P (Icc a b)) (hpos : ∀ t ∈ Icc a b, 0 < P t)
    (hW : ∀ t ∈ Icc a b, P t ≤ P b * W)
    (hd : ∀ t ∈ Ico a b, HasDerivWithinAt P (m t * P t) (Ici t) t)
    (hbar : ∀ t ∈ Ico a b, HasDerivWithinAt y (-m t * y t - c) (Ici t) t)
    (hcap : ∀ t ∈ Ico a b, (2 * B + m t) * f t + c ≤ C)
    (hsweep : ∀ t ∈ Ico a b, ∀ r, 2 * B * f t + T t < r →
      ∀ᶠ z in 𝓝[>] t, slope f t z < r)
    (himm : ∀ t ∈ Ico a b, h t ≤ 1 / 2 → ∀ r,
      2 * h t ^ 2 * T t - m t * f t - c < r → ∀ᶠ z in 𝓝[>] t, slope f t z < r) :
    f b ≤ y b + W * ∫ t in Icc a b, 4 * h t ^ 2 * (C + T t) := by
  let J := fun t => 4 * h t ^ 2 * (C + T t)
  have hJ : ContinuousOn J (Icc a b) :=
    (continuousOn_const.mul (hh.pow 2)).mul (continuousOn_const.add hT)
  have hJ0 : ∀ t ∈ Icc a b, 0 ≤ J t := by
    intro t ht
    exact mul_nonneg (by positivity) (add_nonneg hC (hT0 t ht))
  -- Compare the upper slope with a single continuous function across the threshold.
  have hs : ∀ t ∈ Ico a b, ∀ r, J t - m t * f t - c < r →
      ∀ᶠ z in 𝓝[>] t, slope f t z < r := by
    intro t ht r hr
    have ht0 := hT0 t ⟨ht.1, ht.2.le⟩
    rcases le_or_gt (h t) (1 / 2) with hlo | hhi
    · apply himm t ht hlo
      have hb : 2 * h t ^ 2 * T t ≤ J t := by
        apply mul_le_mul _ (le_add_of_nonneg_left hC) ht0 (by positivity)
        exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
      linarith only [hb, hr]
    · apply hsweep t ht
      have hb : C + T t ≤ J t :=
        le_mul_of_one_le_left (add_nonneg hC ht0) (by nlinarith only [hhi])
      linarith only [hcap t ht, hb, hr]
  have hgap : f b - y b ≤ W * ∫ t in Icc a b, J t := by
    refine weighted_error_le (w := fun t => f t - y t) hab (hf.sub hy)
      (sub_eq_zero.mpr ha) hP hJ hpos hJ0 hW hd ?_
    intro t ht r hr
    have hlim : Tendsto (slope y t) (𝓝[>] t) (𝓝 (-m t * y t - c)) :=
      (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).mp (hbar t ht).Ioi_of_Ici
    -- Choose a strict intermediate upper bound for the slope of f.
    obtain ⟨q, hq, hq'⟩ := exists_between (show J t - m t * f t - c <
        r + (-m t * y t - c) by linarith only [hr])
    have hlow : q - r < -m t * y t - c := by linarith only [hq']
    filter_upwards [hs t ht q hq, hlim.eventually_const_lt hlow] with z hz hz'
    calc
      slope (fun t => f t - y t) t z = slope f t z - slope y t z := by
        simp only [slope_def_field, div_eq_mul_inv]
        ring
      _ < _ := by linarith only [hz, hz']
  exact sub_le_iff_le_add'.mp hgap
-- END READER area_gap_le

end RicciFlow.Poincare.RampEnergy
