/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # The endpoint of a small second derivative

For a spherical mode consider z = (e,U), p = (e,hU), B = z'/r + p.
The angular integration by parts gives B' = βz/t + a small error.
No boundary control on z' is assumed. Derivatives are used only in
open intervals. This file proves the scalar limiting argument after pairing.
-/

noncomputable section

open Set Filter Topology

namespace RicciFlow.Geometry.OuterBoundary

variable {s t r K M τ β ε : ℝ} {z B p : ℝ → ℝ}

private theorem slopes {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, ∃ v, HasDerivAt f v x) :
    ∃ x ∈ Ioo a b, ∀ v, HasDerivAt f v x → f b - f a = v * (b - a) := by
  have diff : DifferentiableOn ℝ f (Ioo a b) := by
    intro x hx
    obtain ⟨_, h⟩ := hd x hx
    exact h.differentiableAt.differentiableWithinAt
  obtain ⟨x, hx, eq⟩ := exists_deriv_eq_slope f hab hc diff
  exact ⟨x, hx, fun v hv => (eq_div_iff (sub_ne_zero.mpr hab.ne')).mp
    (hv.deriv.symm.trans eq) |>.symm⟩

private theorem upper {f : ℝ → ℝ} (hst : s < t) (hc : ContinuousOn f (Icc s t))
    (hd : ∀ x ∈ Ioo s t, ∃ v, HasDerivAt f v x ∧ v + r * f x ≤ r * K)
    (hi : f s ≤ K) : f t ≤ K := by
  let g := fun x => Real.exp (r * x) * (f x - K)
  have ce : Continuous (fun x : ℝ => Real.exp (r * x)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have cg : ContinuousOn g (Icc s t) := ce.continuousOn.mul (hc.sub continuousOn_const)
  have dg (x) (hx : x ∈ Ioo s t) : ∃ v, HasDerivAt g v x ∧ v ≤ 0 := by
    obtain ⟨v, dv, hv⟩ := hd x hx
    have he := ((hasDerivAt_id' x).const_mul r).exp
    refine ⟨_, he.mul (dv.sub_const K), ?_⟩
    have hp := Real.exp_pos (r * x)
    linarith [mul_le_mul_of_nonneg_left hv hp.le]
  obtain ⟨x, hx, h⟩ := slopes hst cg fun u hu =>
    (dg u hu).imp fun _ hh => hh.1
  obtain ⟨v, dv, hv⟩ := dg x hx
  have dec := sub_nonpos.mp ((h v dv).le.trans
    (mul_nonpos_of_nonpos_of_nonneg hv (sub_nonneg.mpr hst.le)))
  have h0 : g s ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hi)
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right (dec.trans h0) (Real.exp_pos _))

-- BEGIN READER propagated_bound
theorem propagated_bound {f : ℝ → ℝ} (hst : s < t) (hc : ContinuousOn f (Icc s t))
    (hd : ∀ x ∈ Ioo s t, ∃ v, HasDerivAt f v x ∧ |v + r * f x| ≤ r * K)
    (hi : |f s| ≤ K) : |f t| ≤ K := by
  rw [abs_le] at hi ⊢
  constructor
  · rw [neg_le]
    apply upper (f := fun x => -f x) (r := r) hst hc.neg _ (neg_le.mp hi.1)
    intro x hx
    obtain ⟨v, dv, hv⟩ := hd x hx
    exact ⟨-v, dv.neg, by linarith [(abs_le.mp hv).1]⟩
  · apply upper (r := r) hst hc _ hi.2
    intro x hx
    obtain ⟨v, dv, hv⟩ := hd x hx
    exact ⟨v, dv, (abs_le.mp hv).2⟩
-- END READER propagated_bound

/-- The paired equation on a collar of the interval of interest. -/
structure Moment (r τ β M ε : ℝ) (z p B : ℝ → ℝ) : Prop where
  z_cont : ContinuousOn z (Icc (τ / 2) 1)
  B_cont : ContinuousOn B (Icc (τ / 2) 1)
  size : ∀ t ∈ Icc (τ / 2) 1, |z t| ≤ M
  dz : ∀ t ∈ Ioo (τ / 2) 1, HasDerivAt z (r * (B t - p t)) t
  coefficient : ∀ t ∈ Ioo (τ / 2) 1, |r * (z t - p t)| ≤ M
  equation : ∀ t ∈ Ioo (τ / 2) 1, ∃ v, HasDerivAt B v t ∧
    |v| ≤ M ∧ |v - β / t * z t| ≤ ε

-- BEGIN READER starting_point
theorem starting_point (hτ : 0 < τ) (h1 : τ < 1) (hm : Moment r τ β M ε z p B) :
    ∃ s ∈ Ioo (τ / 2) τ, |r * (z s - B s)| ≤ M + 4 * M / τ := by
  have sub := Icc_subset_Icc (le_refl (τ / 2)) h1.le
  obtain ⟨s, hs, eq⟩ := exists_hasDerivAt_eq_slope z (fun t => r * (B t - p t))
    (show τ / 2 < τ by linarith) (hm.z_cont.mono sub)
    (fun t ht => hm.dz t ⟨ht.1, ht.2.trans h1⟩)
  refine ⟨s, hs, ?_⟩
  have slope : |r * (B s - p s)| ≤ 4 * M / τ := by
    rw [eq, abs_div, abs_of_pos (by linarith : 0 < τ - τ / 2)]
    have diff := (abs_sub_le (z τ) 0 (z (τ / 2)))
    rw [sub_zero, zero_sub, abs_neg] at diff
    have cap := diff.trans (add_le_add (hm.size τ ⟨by linarith, h1.le⟩)
      (hm.size (τ / 2) ⟨le_rfl, by linarith⟩))
    rw [show τ - τ / 2 = τ / 2 by ring, div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith) hτ.le
  have small := hm.coefficient s ⟨hs.1, hs.2.trans h1⟩
  rw [show r * (z s - B s) = r * (z s - p s) + -(r * (B s - p s)) by ring]
  apply (abs_add_le _ _).trans
  simpa only [abs_neg] using add_le_add small slope
-- END READER starting_point

-- BEGIN READER endpoint_bound
theorem endpoint_bound (hr : 0 < r) (hτ : 0 < τ) (h1 : τ < 1)
    (hm : Moment r τ β M ε z p B) (ht : t ∈ Icc τ 1) :
    |z t - B t| ≤ (M + 4 * M / τ) / r := by
  obtain ⟨s, hs, small⟩ := starting_point hτ h1 hm
  have small' : |z s - B s| ≤ (M + 4 * M / τ) / r := by
    rw [abs_mul, abs_of_pos hr, mul_comm r] at small
    exact (le_div_iff₀ hr).mpr small
  apply propagated_bound (f := fun x => z x - B x) (r := r) (hs.2.trans_le ht.1)
    ((hm.z_cont.sub hm.B_cont).mono (Icc_subset_Icc hs.1.le ht.2)) _ small'
  intro x hx
  have hx' : x ∈ Ioo (τ / 2) 1 := ⟨hs.1.trans hx.1, hx.2.trans_le ht.2⟩
  obtain ⟨v, dv, hv, _⟩ := hm.equation x hx'
  refine ⟨_, (hm.dz x hx').sub dv, ?_⟩
  rw [show r * (B x - p x) - v + r * (z x - B x) = r * (z x - p x) + -v by ring,
    mul_div_cancel₀ _ hr.ne']
  apply (abs_add_le _ _).trans
  rw [abs_neg]
  have hM := (abs_nonneg _).trans hv
  exact add_le_add (hm.coefficient x hx') (hv.trans ((le_div_iff₀ hτ).mpr (by nlinarith)))
-- END READER endpoint_bound

/-- The integrating factor chosen to have value one at the inner level. -/
def weight (τ β x : ℝ) := τ ^ β * x ^ (-β)

private theorem factor_continuous (hτ : 0 < τ) (β : ℝ) :
    ContinuousOn (weight τ β) (Icc τ 1) :=
  continuousOn_const.mul ((continuousOn_id' _).rpow_const fun _ h =>
    .inl (ne_of_gt (hτ.trans_le h.1)))

-- BEGIN READER integrating_factor
theorem integrating_factor {v : ℝ} (ht : 0 < t) (hv : HasDerivAt B v t) :
    HasDerivAt (fun x => weight τ β x * B x) (weight τ β t * (v - β / t * B t)) t := by
  have h := ((hasDerivAt_id' t).rpow_const (p := -β) (.inl ht.ne')).const_mul (τ ^ β)
  unfold weight
  convert h.mul hv using 1
  rw [Real.rpow_sub_one ht.ne']
  ring
-- END READER integrating_factor

private theorem weighted_slope {W E : ℝ} (hτ : 0 < τ) (ht : t ∈ Ioo τ 1)
    (hm : Moment r τ β M ε z p B) (he : |z t - B t| ≤ E)
    (hw : |weight τ β t| ≤ W) :
    ∃ v, HasDerivAt (fun x => weight τ β x * B x) v t ∧
      |v| ≤ W * (ε + |β| / τ * E) := by
  have pos := hτ.trans ht.1
  obtain ⟨v, hv, _, err⟩ := hm.equation t ⟨by linarith [ht.1], ht.2⟩
  refine ⟨_, integrating_factor pos hv, ?_⟩
  rw [abs_mul]
  apply mul_le_mul hw _ (abs_nonneg _) ((abs_nonneg _).trans hw)
  apply (abs_sub_le _ (β / t * z t) _).trans
  apply add_le_add err
  rw [← mul_sub, abs_mul, abs_div, abs_of_pos pos]
  exact mul_le_mul (div_le_div_of_nonneg_left (abs_nonneg _) hτ ht.1.le) he
    (abs_nonneg _) (by positivity)

private theorem weighted_error {W E : ℝ} (hτ : 0 < τ) (h1 : τ < 1)
    (hm : Moment r τ β M ε z p B) (he : ∀ x ∈ Icc τ 1, |z x - B x| ≤ E)
    (hw : ∀ x ∈ Icc τ 1, |weight τ β x| ≤ W) :
    |weight τ β 1 * B 1 - weight τ β τ * B τ| ≤ W * (ε + |β| / τ * E) := by
  let g := fun x => weight τ β x * B x
  have cg : ContinuousOn g (Icc τ 1) := (factor_continuous hτ β).mul
    (hm.B_cont.mono (Icc_subset_Icc (by linarith) le_rfl))
  have dg (x) (hx : x ∈ Ioo τ 1) :=
    weighted_slope hτ hx hm (he x (Ioo_subset_Icc_self hx)) (hw x (Ioo_subset_Icc_self hx))
  obtain ⟨x, hx, h⟩ := slopes h1 cg fun u hu => (dg u hu).imp fun _ hh => hh.1
  obtain ⟨v, dv, hv⟩ := dg x hx
  change |g 1 - g τ| ≤ _
  rw [h v dv, abs_mul, abs_of_pos (sub_pos.mpr h1)]
  exact (mul_le_of_le_one_right (abs_nonneg v) (by linarith : 1 - τ ≤ 1)).trans hv

-- BEGIN READER transfer_error
theorem transfer_error {W : ℝ} (hr : 0 < r) (hτ : 0 < τ) (h1 : τ < 1)
    (hm : Moment r τ β M ε z p B)
    (hw : ∀ x ∈ Icc τ 1, |weight τ β x| ≤ W) :
    let E := (M + 4 * M / τ) / r
    |z τ - τ ^ β * z 1| ≤ W * E + W * (ε + |β| / τ * E) + W * E := by
  let E := (M + 4 * M / τ) / r
  let f := fun x => weight τ β x * z x
  let g := fun x => weight τ β x * B x
  have he (x : ℝ) (hx : x ∈ Icc τ 1) : |z x - B x| ≤ E :=
    endpoint_bound hr hτ h1 hm hx
  have change' (x : ℝ) (hx : x ∈ Icc τ 1) : |f x - g x| ≤ W * E := by
    dsimp only [f, g]
    rw [← mul_sub, abs_mul]
    exact mul_le_mul (hw x hx) (he x hx) (abs_nonneg _) ((abs_nonneg _).trans (hw x hx))
  have start : f τ = z τ := by
    dsimp only [f, weight]
    rw [Real.rpow_neg hτ.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hτ β).ne', one_mul]
  have finish : f 1 = τ ^ β * z 1 := by simp [f, weight]
  have slow : |g τ - g 1| ≤ W * (ε + |β| / τ * E) := by
    rw [abs_sub_comm]
    exact weighted_error hτ h1 hm he hw
  rw [← start, ← finish]
  apply (abs_sub_le _ (g 1) _).trans
  apply add_le_add ((abs_sub_le _ (g τ) _).trans (add_le_add
    (change' τ ⟨le_rfl, h1.le⟩) slow))
  rw [abs_sub_comm]
  exact change' 1 ⟨h1.le, le_rfl⟩
-- END READER transfer_error

variable {R err : ℕ → ℝ} {Z P A : ℕ → ℝ → ℝ}

-- BEGIN READER boundary_transfer
theorem boundary_transfer (hτ : 0 < τ) (h1 : τ < 1) (hr : ∀ j, 0 < R j)
    (large : Tendsto R atTop atTop) (small : Tendsto err atTop (𝓝 0))
    (hm : ∀ j, Moment (R j) τ β M (err j) (Z j) (P j) (A j)) :
    Tendsto (fun j => Z j τ - τ ^ β * Z j 1) atTop (𝓝 0) := by
  obtain ⟨W, hw⟩ := isCompact_Icc.exists_bound_of_continuousOn (factor_continuous hτ β)
  simp only [Real.norm_eq_abs] at hw
  have vanish : Tendsto (fun j => (M + 4 * M / τ) / R j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop large
  let bound (j : ℕ) :=
    let E := (M + 4 * M / τ) / R j
    W * E + W * (err j + |β| / τ * E) + W * E
  refine squeeze_zero_norm (a := bound) ?_ ?_
  · intro j
    simpa only [Real.norm_eq_abs, bound] using transfer_error (hr j) hτ h1 (hm j) hw
  have side := vanish.const_mul W
  have middle := (small.add (vanish.const_mul (|β| / τ))).const_mul W
  simpa only [mul_zero, add_zero] using (side.add middle).add side
-- END READER boundary_transfer

-- BEGIN READER mode_limit
theorem mode_limit {c : ℝ} (hτ : 0 < τ) (h1 : τ < 1) (hr : ∀ j, 0 < R j)
    (large : Tendsto R atTop atTop) (small : Tendsto err atTop (𝓝 0))
    (hm : ∀ j, Moment (R j) τ β M (err j) (Z j) (P j) (A j))
    (outer : Tendsto (fun j => Z j 1) atTop (𝓝 c)) :
    Tendsto (fun j => Z j τ) atTop (𝓝 (τ ^ β * c)) := by
  have h := boundary_transfer hτ h1 hr large small hm
  simpa only [sub_add_cancel, zero_add] using h.add (outer.const_mul (τ ^ β))
-- END READER mode_limit

end RicciFlow.Geometry.OuterBoundary
