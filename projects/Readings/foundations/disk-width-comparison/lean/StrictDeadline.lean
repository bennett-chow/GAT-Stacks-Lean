/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.ScalarComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# A strict time bound from the first smooth interval

We measure disk area in units of 2π. A strict scalar improvement on the
first interval forces a strict decrease of the compensated comparison.
The last theorem propagates this decrease to one earlier deadline for
all observed times. We use the DifferentialGeometry finite-event theorem,
including a limit to allow the zero barrier. The geometric sources of
the smooth comparison, strict improvement of the scalar minimum and
the width estimates along each later branch are inputs.
-/

open Set Filter Topology
open DifferentialGeometry.PDE.RicciFlow.Extinction.Families

noncomputable section
namespace RicciFlow.Poincare.StrictDeadline

def timeBound (k x : ℝ) :=
  x + 3 * k * x ^ 2 / 8 + k ^ 2 * x ^ 3 / 16 + k ^ 3 * x ^ 4 / 256

variable {k c x y t s : ℝ}


-- BEGIN READER standard
theorem standard (hc : 0 < c) (A : ℝ) :
    extinctionThreshold c A = timeBound (1 / c) (A / (2 * Real.pi)) := by
  have h4 : (c ^ (1 / 4 : ℝ)) ^ 4 = c := by
    simpa using Real.rpow_inv_natCast_pow hc.le (by norm_num : (4 : ℕ) ≠ 0)
  have h1 : c ^ (1 / 4 : ℝ) * c ^ (3 / 4 : ℝ) = c := by
    rw [← Real.rpow_add hc]
    norm_num
  have hfac : c ^ (1 / 4 : ℝ) + A / (8 * Real.pi * c ^ (3 / 4 : ℝ)) =
      c ^ (1 / 4 : ℝ) * (1 + A / (8 * Real.pi * c)) := by
    have : 0 < c ^ (3 / 4 : ℝ) := by positivity
    rw [mul_add, mul_one, ← mul_div_assoc]
    congr 1
    field_simp
    linear_combination -A * h1
  rw [extinctionThreshold, hfac, mul_pow, h4, timeBound]
  field_simp
  ring
-- END READER standard

-- BEGIN READER units
theorem units (k x : ℝ) (hc : 0 < c) :
    timeBound (k / c) (c * x) = c * timeBound k x := by
  unfold timeBound
  field_simp
-- END READER units

-- BEGIN READER slower
theorem slower (hx : 0 < x) : StrictMonoOn (fun k => timeBound k x) (Ici 0) := by
  intro k hk l _ hkl
  have h : 0 ≤ k := hk
  unfold timeBound
  apply add_lt_add_of_lt_of_le
  · apply add_lt_add_of_lt_of_le
    · gcongr
    · gcongr
  · gcongr
-- END READER slower

-- BEGIN READER increasing
theorem increasing (hk : 0 ≤ k) : StrictMonoOn (timeBound k) (Ici 0) := by
  intro x hx y _ hxy
  have h : 0 ≤ x := hx
  unfold timeBound
  apply add_lt_add_of_lt_of_le
  · apply add_lt_add_of_lt_of_le
    · exact add_lt_add_of_lt_of_le hxy (by gcongr)
    · gcongr
  · gcongr
-- END READER increasing

-- BEGIN READER choice
theorem choice {m : ℝ} (hc : 0 < c) (h : -3 / (2 * c) ≤ m) (hA : 0 < x) :
    timeBound (max 0 (-2 * m / 3)) (x / (2 * Real.pi)) ≤ extinctionThreshold c x := by
  rw [standard hc]
  have hl : max 0 (-2 * m / 3) ≤ 1 / c := by
    refine max_le (by positivity) ?_
    rw [le_div_iff₀ hc]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * c)] at h
    linarith
  exact (slower (x := x / (2 * Real.pi)) (by positivity)).monotoneOn
    (mem_Ici.mpr (le_max_left _ _)) (mem_Ici.mpr (by positivity)) hl
-- END READER choice

def root (k t : ℝ) := (1 + k * t) ^ (1 / 4 : ℝ)

def elapsed (k t : ℝ) := if k = 0 then t else 4 * (root k t - 1) / k

def value (k t w : ℝ) := w / root k t ^ 3 + elapsed k t

def barrier (k t : ℝ) := -3 * k / (2 * (1 + k * t))

-- BEGIN READER root_four
theorem root_four (hk : 0 ≤ k) (ht : 0 ≤ t) : root k t ^ 4 = 1 + k * t := by
  unfold root
  simpa using Real.rpow_inv_natCast_pow (show 0 ≤ 1 + k * t by positivity)
    (by norm_num : (4 : ℕ) ≠ 0)
-- END READER root_four

-- BEGIN READER recover
theorem recover (hk : 0 ≤ k) (ht : 0 ≤ t) : timeBound k (elapsed k t) = t := by
  by_cases h : k = 0
  · simp [h, elapsed, timeBound]
  have hpoly (z : ℝ) : 1 + k * timeBound k z = (1 + k * z / 4) ^ 4 := by
    unfold timeBound
    ring
  have he : 1 + k * elapsed k t / 4 = root k t := by
    rw [elapsed, ite_eq_right h]
    field_simp
    ring
  apply mul_left_cancel₀ h
  apply add_left_cancel (a := (1 : ℝ))
  rw [hpoly, he, root_four hk ht]
-- END READER recover

-- BEGIN READER nonneg
theorem nonneg (hk : 0 ≤ k) (ht : 0 ≤ t) : 0 ≤ elapsed k t := by
  by_cases h : k = 0
  · simpa [elapsed, h]
  have hr : 1 ≤ root k t :=
    Real.one_le_rpow (le_add_of_nonneg_right (mul_nonneg hk ht)) (by norm_num)
  rw [elapsed, ite_eq_right h]
  exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hr)) hk
-- END READER nonneg

-- BEGIN READER bound
theorem bound (hk : 0 ≤ k) (ht : 0 ≤ t) (hw : 0 ≤ y) (h : value k t y ≤ x) :
    t ≤ timeBound k x := by
  have ha := nonneg hk ht
  have hp : 0 < root k t := by unfold root; positivity
  have he : elapsed k t ≤ x := (le_add_of_nonneg_left
    (div_nonneg hw (pow_nonneg hp.le 3))).trans h
  calc
    t = timeBound k (elapsed k t) := (recover hk ht).symm
    _ ≤ timeBound k x := (increasing hk).monotoneOn ha (ha.trans he) he
-- END READER bound


-- BEGIN READER root_rate
theorem root_rate (hk : 0 ≤ k) (ht : 0 ≤ t) :
    HasDerivAt (root k) (k / (4 * root k t ^ 3)) t := by
  have h : 0 < 1 + k * t := by positivity
  have hp : 0 < root k t := by unfold root; positivity
  have hd : HasDerivAt (fun r => 1 + k * r) k t := by
    simpa using ((hasDerivAt_id' t).const_mul k).const_add 1
  have hd' := hd.rpow_const (p := 1 / 4) (Or.inl h.ne')
  rw [Real.rpow_sub_one h.ne'] at hd'
  change HasDerivAt (root k) (k * (1 / 4) * (root k t / (1 + k * t))) t at hd'
  convert hd' using 1
  rw [← root_four hk ht]
  field_simp
-- END READER root_rate

-- BEGIN READER elapsed_rate
theorem elapsed_rate (hk : 0 ≤ k) (ht : 0 ≤ t) :
    HasDerivAt (elapsed k) (1 / root k t ^ 3) t := by
  by_cases h : k = 0
  · have he : elapsed k = fun r => r := by ext; simp [elapsed, h]
    rw [he]
    simpa [root, h] using (hasDerivAt_id' t)
  have he : elapsed k = fun r => 4 * (root k r - 1) / k := by
    ext r
    exact ite_eq_right h
  rw [he]
  convert ((((root_rate hk ht).sub_const 1).const_mul 4).div_const k) using 1
  have hp : 0 < root k t := by unfold root; positivity
  field_simp
-- END READER elapsed_rate

-- BEGIN READER compensated
theorem compensated {w : ℝ → ℝ} {m : ℝ} (hk : 0 ≤ k) (ht : 0 ≤ t)
    (hw : HasDerivAt w (-1 - m * w t / 2) t) :
    HasDerivAt (fun r => value k r (w r))
      (-(m - barrier k t) * w t / (2 * root k t ^ 3)) t := by
  have hp : 0 < root k t := by unfold root; positivity
  have hr := (root_rate hk ht).pow 3
  have he := (hw.div hr (show (root k ^ 3) t ≠ 0 from pow_ne_zero 3 hp.ne')).add
    (elapsed_rate hk ht)
  apply he.congr_deriv
  norm_num [Pi.pow_apply, barrier, ← root_four hk ht]
  field_simp
  ring
-- END READER compensated

-- BEGIN READER interior
theorem interior {w : ℝ → ℝ} {m : ℝ} (ht : t ∈ Ioo 0 s)
    (ha : ∀ u ∈ Icc 0 s, 0 ≤ w u)
    (hw : HasDerivAt w (-1 - m * w t / 2) t) : 0 < w t := by
  refine (ha t (Ioo_subset_Icc_self ht)).lt_of_ne ?_
  intro h
  have hm : IsMinOn w (Icc 0 s) t :=
    isMinOn_iff.mpr fun r hr => h ▸ ha r hr
  have hz := (hm.isLocalMin (Icc_mem_nhds ht.1 ht.2)).hasDerivAt_eq_zero hw
  rw [← h] at hz
  norm_num at hz
-- END READER interior


-- BEGIN READER drop
theorem drop {w m : ℝ → ℝ} (hk : 0 ≤ k) (hs : 0 < s)
    (hc : ContinuousOn w (Icc 0 s))
    (ha : ∀ u ∈ Icc 0 s, 0 ≤ w u)
    (hw : ∀ u ∈ Ioo 0 s, HasDerivAt w (-1 - m u * w u / 2) u)
    (hm : ∀ u ∈ Ioo 0 s, barrier k u < m u) :
    value k s (w s) < w 0 := by
  have hcont : ContinuousOn (fun r => value k r (w r)) (Icc 0 s) := by
    intro r hr
    have hp : 0 < root k r := by
      have : 0 ≤ r := hr.1
      unfold root
      positivity
    exact ((hc r hr).div ((root_rate hk hr.1).continuousAt.continuousWithinAt.pow 3)
      (pow_ne_zero 3 hp.ne')).add (elapsed_rate hk hr.1).continuousAt.continuousWithinAt
  obtain ⟨u, hu, he⟩ := exists_hasDerivAt_eq_slope _
    (fun r => -(m r - barrier k r) * w r / (2 * root k r ^ 3)) hs hcont
    (fun r hr => compensated hk hr.1.le (hw r hr))
  have hpos := interior hu ha (hw u hu)
  have hneg := neg_lt_zero.mpr (sub_pos.mpr (hm u hu))
  have hr : 0 < root k u := by
    have : 0 ≤ u := hu.1.le
    unfold root
    positivity
  have hlt := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg hpos)
    (show 0 < 2 * root k u ^ 3 by positivity)
  rw [he, div_lt_iff₀ (sub_pos.mpr hs), zero_mul, sub_neg] at hlt
  simpa [value, root, elapsed] using hlt
-- END READER drop

-- BEGIN READER homothety
theorem homothety {m W : ℝ}
    (h : -2 * m * W / 3 ≤ -2 * Real.pi - m * W / 2) : 12 * Real.pi ≤ m * W := by
  linarith
-- END READER homothety

-- BEGIN READER einstein
theorem einstein {m W : ℝ} (hw : 0 ≤ W)
    (h : -2 * m * W / 3 ≤ -2 * Real.pi - m * W / 2) : 0 < m := by
  by_contra! hm
  linarith [homothety h, mul_nonpos_of_nonpos_of_nonneg hm hw, Real.pi_pos]
-- END READER einstein

-- BEGIN READER round
theorem round (hr : 0 < x) :
    6 / x * (2 * Real.pi * x) = 12 * Real.pi ∧ timeBound 0 x = 4 * (x / 4) := by
  constructor
  · field_simp
    ring
  · simp [timeBound]
    ring
-- END READER round

-- BEGIN READER latitude
theorem latitude (ht : t < x / 4) :
    value 0 t (x - 4 * t) = x - 3 * t ∧ x / 4 < value 0 t (x - 4 * t) ∧
      0 < x - 4 * t := by
  simp only [value, root, elapsed, ite_true, zero_mul, add_zero, Real.one_rpow,
    one_pow, div_one]
  constructor
  · ring
  · constructor <;> linarith
-- END READER latitude


-- BEGIN READER affine
theorem affine {W : ℝ → ℝ} (hc : 0 < c) (ht : 0 ≤ t) :
    value (1 / c) t (W t / (2 * Real.pi)) =
      scalarWeightedWidth c W t * c ^ (3 / 4 : ℝ) / (2 * Real.pi) - 4 * c := by
  have hq : 0 < t + c := by positivity
  have hr : root (1 / c) t = (t + c) ^ (1 / 4 : ℝ) / c ^ (1 / 4 : ℝ) := by
    rw [root, ← Real.div_rpow hq.le hc.le]
    congr 1
    field_simp
    ring
  have h3 : root (1 / c) t ^ 3 = (t + c) ^ (3 / 4 : ℝ) / c ^ (3 / 4 : ℝ) := by
    rw [hr, div_pow, ← Real.rpow_mul_natCast hq.le, ← Real.rpow_mul_natCast hc.le]
    norm_num
  have hp : c ^ (3 / 4 : ℝ) = c / c ^ (1 / 4 : ℝ) := by
    rw [eq_div_iff (by positivity : c ^ (1 / 4 : ℝ) ≠ 0), ← Real.rpow_add hc]
    norm_num
  rw [value, elapsed, ite_eq_right (by positivity : 1 / c ≠ 0), h3, hr,
    scalarWeightedWidth, Real.rpow_neg hq.le, hp]
  field_simp
  ring
-- END READER affine

-- BEGIN READER stable
theorem stable (hk : 0 ≤ k) (ht : 0 ≤ t) :
    elapsed k t = 4 * t / (root k t ^ 3 + root k t ^ 2 + root k t + 1) := by
  by_cases h : k = 0
  · simp [elapsed, root, h]
    ring
  have hp : 0 < root k t := by unfold root; positivity
  rw [elapsed, ite_eq_right h, eq_div_iff (by positivity), div_mul_eq_mul_div,
    div_eq_iff h]
  linear_combination 4 * root_four hk ht
-- END READER stable

-- BEGIN READER continuous
theorem continuous (hk : 0 ≤ k) (ht : 0 ≤ t) (v : ℝ) :
    ContinuousWithinAt (fun r => value r t v) (Ici 0) k := by
  have hp : 0 < root k t := by unfold root; positivity
  have hr : ContinuousAt (fun r => root r t) k := by
    unfold root
    exact (continuousAt_const.add (continuousAt_id.mul continuousAt_const)).rpow_const
      (Or.inl (by change 1 + k * t ≠ 0; positivity))
  have he : ContinuousAt (fun r =>
      v / root r t ^ 3 + 4 * t / (root r t ^ 3 + root r t ^ 2 + root r t + 1)) k := by
    exact (continuousAt_const.div (hr.pow 3) (by change root k t ^ 3 ≠ 0; positivity)).add
      (continuousAt_const.div (((hr.pow 3).add (hr.pow 2) |>.add hr).add continuousAt_const)
        (by change root k t ^ 3 + root k t ^ 2 + root k t + 1 ≠ 0; positivity))
  apply he.continuousWithinAt.congr
  · intro r hr0
    exact congrArg (v / root r t ^ 3 + ·) (stable hr0 ht)
  · exact congrArg (v / root k t ^ 3 + ·) (stable hk ht)
-- END READER continuous

def Along (k T : ℝ) (E : Set ℝ) (W : ℝ → ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → k < 1 / c → ScalarComparisonHypotheses c T E W

variable {T : ℝ} {W : ℝ → ℝ} {E : Set ℝ}

-- BEGIN READER passage
theorem passage (hk : 0 ≤ k) (h : Along k T E W)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hle : s ≤ t) :
    value k t (W t / (2 * Real.pi)) ≤ value k s (W s / (2 * Real.pi)) := by
  have lim (r : ℝ) (hr : 0 ≤ r) :
      Tendsto (fun l => value l r (W r / (2 * Real.pi))) (𝓝[>] k)
        (𝓝 (value k r (W r / (2 * Real.pi)))) :=
    (continuous hk hr _).mono (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr hk))
  apply le_of_tendsto_of_tendsto (lim t ht.1) (lim s hs.1)
  filter_upwards [self_mem_nhdsWithin] with l hl
  have hkl : k < l := hl
  have hl0 : 0 < l := hk.trans_lt hkl
  have hc : 0 < 1 / l := by positivity
  have hi : 1 / (1 / l) = l := by simp
  have ha := scalarWeightedWidth_antitoneOn (h (1 / l) hc (by rwa [hi])) hs ht hle
  have ht' := affine (W := W) hc ht.1
  have hs' := affine (W := W) hc hs.1
  rw [hi] at ht' hs'
  rw [ht', hs']
  gcongr
-- END READER passage


-- BEGIN READER compare
theorem compare {m w : ℝ} (hk : 0 ≤ k) (ht : 0 ≤ t)
    (hc : 0 < c) (hl : k < 1 / c) (hw : 0 ≤ w) (hm : barrier k t ≤ m) :
    -2 * Real.pi - m * w / 2 ≤ -2 * Real.pi + 3 * w / (4 * (t + c)) := by
  have hb : -3 / (2 * (t + c)) ≤ barrier k t := by
    rw [barrier, div_le_div_iff₀ (by positivity) (by positivity)]
    rw [lt_div_iff₀ hc] at hl
    linarith
  have h := mul_le_mul_of_nonneg_right (hb.trans hm) hw
  have hp : 0 < t + c := by positivity
  have he : 3 * w / (4 * (t + c)) = -(-3 / (2 * (t + c)) * w) / 2 := by
    field_simp
    norm_num
  rw [he]
  linarith
-- END READER compare

-- BEGIN READER along
theorem along {m : ℝ → ℝ} (hk : 0 ≤ k) (hT : 0 < T) (hE : E.Finite)
    (hsub : E ⊆ Ioc 0 T) (hw : ∀ r ∈ Icc 0 T, 0 ≤ W r)
    (hc : ∀ r ∈ Icc 0 T, r ∉ E → ContinuousWithinAt W (Icc 0 T) r)
    (hr : ∀ r ∈ Ico 0 T, ContinuousWithinAt W (Ici r) r)
    (hj : ∀ r ∈ E, (W r : EReal) ≤ liminf (fun u => (W u : EReal)) (𝓝[<] r))
    (hs : ∀ r ∈ Ico 0 T, r ∉ E → barrier k r ≤ m r)
    (hd : ∀ r ∈ Ico 0 T, r ∉ E →
      UpperRightDiniLE W r (-2 * Real.pi - m r * W r / 2)) : Along k T E W := by
  intro c hp hl
  refine ⟨hp, hT, hE, hsub, hw, hc, hr, hj, ?_⟩
  intro r h hne ε hε
  have he := compare hk h.1 hp hl (hw r (Ico_subset_Icc_self h)) (hs r h hne)
  filter_upwards [hd r h hne ε hε] with u hu
  exact hu.trans (by gcongr)
-- END READER along

-- BEGIN READER later
theorem later (hk : 0 ≤ k) (h : Along k T E W) (hs : s ∈ Icc 0 T)
    (hstart : W s / (2 * Real.pi) ≤ x) :
    T ≤ timeBound k (value k s x) := by
  have hp : 0 < k + 1 := by positivity
  have hw := (h (1 / (k + 1)) (by positivity) (by simp)).nonneg T
    ⟨hs.1.trans hs.2, le_rfl⟩
  have he := passage hk h hs (right_mem_Icc.mpr (hs.1.trans hs.2)) hs.2
  apply bound hk (hs.1.trans hs.2) (div_nonneg hw (show 0 ≤ 2 * Real.pi by positivity))
  apply he.trans
  have hr : 0 < root k s := by
    have := hs.1
    unfold root
    positivity
  unfold value
  gcongr
-- END READER later

-- BEGIN READER gain
theorem gain (hk : 0 ≤ k) (hy : 0 ≤ y) (hle : y ≤ x) :
    x - y ≤ timeBound k x - timeBound k y := by
  have e : 3 * k * y ^ 2 / 8 + k ^ 2 * y ^ 3 / 16 + k ^ 3 * y ^ 4 / 256 ≤
      3 * k * x ^ 2 / 8 + k ^ 2 * x ^ 3 / 16 + k ^ 3 * x ^ 4 / 256 := by gcongr
  unfold timeBound
  linarith
-- END READER gain

-- BEGIN READER uniform_gap
theorem uniform_gap {w m : ℝ → ℝ} {S : Set ℝ} (hk : 0 ≤ k) (hs : 0 < s)
    (hc : ContinuousOn w (Icc 0 s)) (ha : ∀ u ∈ Icc 0 s, 0 ≤ w u)
    (hw : ∀ u ∈ Ioo 0 s, HasDerivAt w (-1 - m u * w u / 2) u)
    (hm : ∀ u ∈ Ioo 0 s, barrier k u < m u)
    (paths : ∀ T ∈ S, s < T → ∃ E W, Along k T E W ∧ W s / (2 * Real.pi) ≤ w s) :
    let b := value k s (w s)
    0 < w 0 - b ∧ w 0 - b ≤ timeBound k (w 0) - timeBound k b ∧
      ∀ T ∈ S, T ≤ timeBound k b := by
  have he := drop hk hs hc ha hw hm
  have h0 := ha s (right_mem_Icc.mpr hs.le)
  have hb : 0 ≤ value k s (w s) := by
    have hp : 0 < root k s := by unfold root; positivity
    exact add_nonneg (div_nonneg h0 (pow_nonneg hp.le 3)) (nonneg hk hs.le)
  refine ⟨sub_pos.mpr he, gain hk hb he.le, ?_⟩
  intro T hT
  rcases le_or_gt T s with ht | ht
  · exact ht.trans (bound hk hs.le h0 le_rfl)
  obtain ⟨E, W, h, hstart⟩ := paths T hT ht
  exact later hk h ⟨hs.le, ht.le⟩ hstart
-- END READER uniform_gap

end RicciFlow.Poincare.StrictDeadline
