/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Positive levels of the distance between two moving sets

The first-contact argument works with a sign test only at positive minima.
The parameter space need not be a manifold. Applying the theorem to moving
immersions requires the geometric second variation argument in the text.
-/

open Filter Set
open scoped Topology InnerProductSpace

namespace RicciFlow.MeanCurvature

/-- Existence of a first contact, with control of the whole slice. -/
-- BEGIN READER avoid_first
theorem avoid_first {M : Type*} [TopologicalSpace M] [CompactSpace M]
    (w : M × ℝ → ℝ) (a s c : ℝ)
    (hw : ContinuousOn w (univ ×ˢ Icc a s))
    (start : ∀ x, c < w (x, a)) (p : M) (hs : a ≤ s) (endpt : w (p, s) ≤ c) :
    ∃ x t, t ∈ Ioc a s ∧ w (x, t) = c ∧ (∀ y, c ≤ w (y, t)) ∧
      ∀ r ∈ Ico a t, ∀ y, c < w (y, r) := by
  let Z := {z ∈ (univ : Set M) ×ˢ Icc a s | w z ≤ c}
  have hz : IsCompact Z := by
    have hcl : IsClosed Z :=
      (isClosed_univ.prod isClosed_Icc).isClosed_le hw continuousOn_const
    exact (isCompact_univ.prod isCompact_Icc).of_isClosed_subset hcl (fun _ h ↦ h.1)
  have hp : (p, s) ∈ Z := ⟨⟨mem_univ _, hs, le_rfl⟩, endpt⟩
  obtain ⟨⟨x, t⟩, hx, hmin⟩ := hz.exists_isMinOn ⟨_, hp⟩ continuous_snd.continuousOn
  have ht : t ∈ Icc a s := hx.1.2
  have hxt : w (x, t) ≤ c := hx.2
  have hbefore : ∀ r ∈ Ico a t, ∀ y, c < w (y, r) := by
    intro r hr y
    by_contra! low
    have hy : (y, r) ∈ Z := ⟨⟨mem_univ _, hr.1, hr.2.le.trans ht.2⟩, low⟩
    exact hr.2.not_ge (hmin hy)
  have hslice : ∀ y, c ≤ w (y, t) := by
    intro y
    by_contra! bad
    have cont : ContinuousOn (fun r ↦ w (y, r)) (Icc a t) :=
      hw.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hr ↦ ⟨mem_univ _, hr.1, hr.2.trans ht.2⟩)
    obtain ⟨r, hr, he⟩ := intermediate_value_Icc' ht.1 cont
      (show c ∈ Icc (w (y, t)) (w (y, a)) from ⟨bad.le, (start y).le⟩)
    change w (y, r) = c at he
    rcases hr.2.eq_or_lt with h | h
    · subst r
      exact bad.ne he
    · exact (hbefore r ⟨hr.1, h⟩ y).ne he.symm
  refine ⟨x, t, ⟨ht.1.lt_of_ne ?_, ht.2⟩, le_antisymm hxt (hslice x), hslice, hbefore⟩
  intro e
  rw [← e] at hxt
  exact (start x).not_ge hxt
-- END READER avoid_first

/-- At a first contact with a descending line the left derivative is bounded above. -/
-- BEGIN READER avoid_left
theorem avoid_left (q : ℝ → ℝ) (a t c d : ℝ) (hat : a < t)
    (hd : HasDerivWithinAt q d (Iio t) t)
    (before : ∀ r ∈ Ioo a t, q t + c * (t - a) ≤ q r + c * (r - a)) :
    d ≤ -c := by
  have lim : Tendsto (slope q t) (𝓝[<] t) (𝓝 d) :=
    (hasDerivWithinAt_iff_tendsto_slope' (show t ∉ Iio t by simp)).mp hd
  apply le_of_tendsto lim
  filter_upwards [Ioo_mem_nhdsLT hat] with r hr
  rw [slope_def_field]
  apply (div_le_iff_of_neg (sub_neg.mpr hr.2)).mpr
  linarith [before r hr]
-- END READER avoid_left

/-- A distance comparison using only sign tests at strictly positive
minima below the initial bound. The loss K can be zero. -/
-- BEGIN READER avoid_compare
theorem avoid_compare {M : Type*} [TopologicalSpace M] [CompactSpace M]
    (q : M → ℝ → ℝ) (a s L K : ℝ) (hs : a ≤ s) (hK : 0 ≤ K)
    (hq : ContinuousOn (fun z : M × ℝ ↦ q z.1 z.2) (univ ×ˢ Icc a s))
    (start : ∀ x, L ≤ q x a)
    (sign : ∀ t ∈ Ioc a s, ∀ x, 0 < q x t → q x t < L → (∀ y, q x t ≤ q y t) →
      ∃ d : ℝ, HasDerivWithinAt (q x) d (Iio t) t ∧ -K ≤ d)
    (p : M) (hp : 0 ≤ q p s) : L ≤ q p s + K * (s - a) := by
  by_contra! bad
  have ha : a < s := hs.lt_of_ne (by intro e; subst s; exact bad.not_ge (by
    simpa using start p))
  let ε := (L - (q p s + K * (s - a))) / (2 * (s - a))
  have hε : 0 < ε := div_pos (sub_pos.mpr bad) (mul_pos (by norm_num) (sub_pos.mpr ha))
  have gap : ε * (s - a) = (L - (q p s + K * (s - a))) / 2 := by
    unfold ε
    have hne := (sub_pos.mpr ha).ne'
    field_simp
  let C := K + ε
  have hc : 0 < C := add_pos_of_nonneg_of_pos hK hε
  let w : M × ℝ → ℝ := fun z ↦ q z.1 z.2 + C * (z.2 - a)
  have hw : ContinuousOn w (univ ×ˢ Icc a s) :=
    hq.add (continuous_const.mul (continuous_snd.sub continuous_const)).continuousOn
  let c := (w (p, s) + L) / 2
  have hlow : w (p, s) < L := by
    change q p s + (K + ε) * (s - a) < L
    linarith
  have hcl : c < L := by unfold c; linarith
  have hlast : w (p, s) < c := by unfold c; linarith
  have hi : ∀ x, c < w (x, a) := by
    intro x
    simpa [w] using hcl.trans_le (start x)
  obtain ⟨x, t, ht, hit, least, before⟩ := avoid_first w a s c hw hi p hs hlast.le
  change q x t + C * (t - a) = c at hit
  change q p s + C * (s - a) < c at hlast
  have hpos : 0 < q x t := by
    linarith [mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) hc.le]
  have hlt : q x t < L := by linarith [mul_pos hc (sub_pos.mpr ht.1)]
  have hmin : ∀ y, q x t ≤ q y t := by
    intro y
    have hy : c ≤ q y t + C * (t - a) := least y
    linarith
  obtain ⟨d, hd, hk⟩ := sign t ht x hpos hlt hmin
  have htst : d ≤ -C := by
    refine avoid_left (q x) a t C d ht.1 hd ?_
    intro r hr
    rw [hit]
    exact (before r ⟨hr.1.le, hr.2⟩ x).le
  unfold C at htst
  linarith
-- END READER avoid_compare

/-- The time derivative at fixed labels, also at the last time of a slab. -/
-- BEGIN READER avoid_speed
theorem avoid_speed {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F G : ℝ → E} {V W : E} {t : ℝ}
    (hf : HasDerivWithinAt F V (Iio t) t) (hg : HasDerivWithinAt G W (Iio t) t) :
    HasDerivWithinAt (fun r ↦ ‖F r - G r‖ ^ 2 / 2)
      ⟪F t - G t, V - W⟫_ℝ (Iio t) t := by
  convert (hf.sub hg).norm_sq.div_const (2 : ℝ) using 1
  rw [Pi.sub_apply]
  ring
-- END READER avoid_speed

/-- Differentiate the first variation. Equal velocities cancel the square. -/
-- BEGIN READER avoid_variation
theorem avoid_variation {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {z v : ℝ → E} {a : E} {s : ℝ} (hz : HasDerivAt z (v s) s) (hv : HasDerivAt v a s) :
    HasDerivAt (fun r ↦ ⟪z r, v r⟫_ℝ) (⟪z s, a⟫_ℝ + ‖v s‖ ^ 2) s := by
  rw [← real_inner_self_eq_norm_sq]
  exact hz.inner ℝ hv
-- END READER avoid_variation

/-- Tangential relabeling leaves the rate at a closest pair unchanged. -/
-- BEGIN READER avoid_drift
theorem avoid_drift {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z A B U V : E) (hu : ⟪z, U⟫_ℝ = 0) (hv : ⟪z, V⟫_ℝ = 0) :
    ⟪z, (A + U) - (B + V)⟫_ℝ = ⟪z, A - B⟫_ℝ := by
  rw [inner_sub_right, inner_add_right, inner_add_right, hu, hv, inner_sub_right]
  simp
-- END READER avoid_drift

/-- The trace estimate for any chosen pairing of frame directions.
The second-variation inequalities and the total mismatch are inputs. -/
-- BEGIN READER avoid_trace
theorem avoid_trace {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (I : Finset ι) (z : E) (A B U V : ι → E) (K : ℝ)
    (test : ∀ i ∈ I, 0 ≤ ⟪z, A i - B i⟫_ℝ + ‖U i - V i‖ ^ 2)
    (cost : ∑ i ∈ I, ‖U i - V i‖ ^ 2 ≤ K) :
    -K ≤ ⟪z, (∑ i ∈ I, A i) - ∑ i ∈ I, B i⟫_ℝ := by
  have h := Finset.sum_nonneg test
  rw [Finset.sum_add_distrib, ← inner_sum, Finset.sum_sub_distrib] at h
  linarith
-- END READER avoid_trace

/-- Pairing identical vectors incurs no error. -/
-- BEGIN READER avoid_match
theorem avoid_match {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (I : Finset ι) (z : E) (A B U : ι → E)
    (test : ∀ i ∈ I, 0 ≤ ⟪z, A i - B i⟫_ℝ + ‖U i - U i‖ ^ 2) :
    0 ≤ ⟪z, (∑ i ∈ I, A i) - ∑ i ∈ I, B i⟫_ℝ := by
  simpa using avoid_trace I z A B U U 0 test (by simp)
-- END READER avoid_match

/-- An unmatched pair can always be oriented at a cost of at most two. -/
-- BEGIN READER avoid_turn
theorem avoid_turn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖u - v‖ ^ 2 ≤ 2 ∨ ‖u - -v‖ ^ 2 ≤ 2 := by
  rw [sub_neg_eq_add, norm_sub_sq_real, norm_add_sq_real, hu, hv]
  rcases le_total 0 ⟪u, v⟫_ℝ with h | h
  · left; linarith
  · right; linarith
-- END READER avoid_turn

/-- Each closed portion of the initial or lateral boundary admits a uniform
positive gap. The empty portion imposes no constraint. -/
-- BEGIN READER avoid_margin
theorem avoid_margin {X : Type*} [TopologicalSpace X] (s : Set X)
    (hs : IsCompact s) (q : X → ℝ) (hc : ContinuousOn q s)
    (hp : ∀ x ∈ s, 0 < q x) : ∃ L : ℝ, 0 < L ∧ ∀ x ∈ s, L ≤ q x := by
  rcases s.eq_empty_or_nonempty with he | hn
  · exact ⟨1, one_pos, by simp [he]⟩
  obtain ⟨x, hx, hm⟩ := hs.exists_isMinOn hn hc
  exact ⟨q x, hp x hx, fun _ hy ↦ hm hy⟩
-- END READER avoid_margin

/-- When two graph patches are ordered, the ordered height gap
is bounded below by the distance between their images. -/
-- BEGIN READER avoid_order
theorem avoid_order (f g d : ℝ) (hfg : g ≤ f) (hd : d ^ 2 ≤ (f - g) ^ 2) :
    0 ≤ f - g - d := by
  have he := sub_nonneg.mpr hfg
  by_contra! h
  nlinarith [sq_lt_sq' (show -d < f - g by linarith) (show f - g < d by linarith)]
-- END READER avoid_order

/-- A lower bound for the inverse graph metric on covectors. -/
-- BEGIN READER avoid_graph
theorem avoid_graph {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p ξ : E) :
    ‖ξ‖ ^ 2 / (1 + ‖p‖ ^ 2) ≤
      ‖ξ‖ ^ 2 - ⟪p, ξ⟫_ℝ ^ 2 / (1 + ‖p‖ ^ 2) := by
  have h : 0 < 1 + ‖p‖ ^ 2 := by positivity
  have hcs : ⟪p, ξ⟫_ℝ ^ 2 ≤ (‖p‖ * ‖ξ‖) ^ 2 := by
    simpa only [sq_abs] using
      pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm p ξ) 2
  field_simp
  nlinarith
-- END READER avoid_graph

/-- The shared direction coefficient for a pair of linked spheres.
The inputs u and v are the first coordinates of two unit vectors. -/
-- BEGIN READER avoid_distance
theorem avoid_distance (r u v : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 2) (hu : u ≤ 1) (hv : -1 ≤ v) :
    (2 * r - 2) ^ 2 ≤ (r * u - (2 + r * v)) ^ 2 +
      r ^ 2 * (1 - u ^ 2) + r ^ 2 * (1 - v ^ 2) := by
  have ha : 0 ≤ 1 - u := by linarith
  have hb : 0 ≤ 1 + v := by linarith
  have hc : 0 ≤ 2 - r := by linarith
  have h1 : 0 ≤ 2 * r * (2 - r) * ((1 - u) + (1 + v)) := by positivity
  have h2 : 0 ≤ 2 * r ^ 2 * (1 - u) * (1 + v) := by positivity
  linarith
-- END READER avoid_distance

/-- The axial endpoints realize the lower bound. -/
-- BEGIN READER avoid_endpoints
theorem avoid_endpoints (r : ℝ) :
    (r * 1 - (2 + r * (-1))) ^ 2 + r ^ 2 * (1 - 1 ^ 2) + r ^ 2 * (1 - (-1) ^ 2) =
      (2 * r - 2) ^ 2 := by
  ring
-- END READER avoid_endpoints

/-- Before, at, and after the crossing, using r² = 4 − 2t. -/
-- BEGIN READER avoid_cross
theorem avoid_cross (r t : ℝ) (hr : 0 < r) (he : r ^ 2 = 4 - 2 * t) :
    ((2 * r - 2) ^ 2 = 0 ↔ t = 3 / 2) := by
  constructor
  · intro h
    have : 2 * r - 2 = 0 := by nlinarith
    nlinarith
  · intro h
    have : r = 1 := by nlinarith
    rw [this]
    norm_num
-- END READER avoid_cross

/-- The instantaneous loss rate cannot be replaced by any smaller
nonnegative constant. The witness has positive distance. -/
-- BEGIN READER avoid_sharp
theorem avoid_sharp (K : ℝ) (hk : 0 ≤ K) (hlt : K < 2) :
    ∃ r t : ℝ, 1 < r ∧ r < 2 ∧ 0 < t ∧ r ^ 2 = 4 - 2 * t ∧
      (2 * r - 2) ^ 2 / 2 + K * t < 2 := by
  let r := 2 - (2 - K) / 4
  have hr : 1 < r := by unfold r; linarith
  have hr' : r < 2 := by unfold r; linarith
  have rate : 0 < 4 * r - K * (2 + r) := by
    have h : K * (2 + r) ≤ K * 4 := mul_le_mul_of_nonneg_left (by linarith) hk
    unfold r at *
    linarith
  refine ⟨r, (4 - r ^ 2) / 2, hr, hr', by nlinarith, by ring, ?_⟩
  linarith [mul_pos (sub_pos.mpr hr') rate]
-- END READER avoid_sharp


end RicciFlow.MeanCurvature
