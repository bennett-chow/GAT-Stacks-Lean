/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Path
import Mathlib.Topology.UniformSpace.UniformEmbedding

/-!
# Length spaces and the midpoint criterion

The length of a path `γ : Path x y` in a pseudo-extended-metric space is the variation of
its extension `γ.extend : ℝ → X` over `[0, 1]` (`Path.eLength`). A space is a length space
(`IsLengthSpace`) when the extended distance of any two points is the infimum of the lengths
of the paths joining them.

Infinite distances are allowed: the infimum over an empty family of paths is `∞`, and a path
of finite length forces finite distance, so two points at distance `∞` are exactly those that
no path of finite length joins. This is the convention of Burago–Burago–Ivanov, *A Course in
Metric Geometry*, §2.1, for length structures. In a metric space (finite distances), a length
space is in particular joined by rectifiable paths.

Main results:
* `isLengthSpace_iff`: the infimum condition is the existence of paths of length less than
  any strict upper bound of the distance;
* `IsLengthSpace.hasApproxMidpoints`: a length space has approximate midpoints, by the
  intermediate value theorem and a three-point partition of a nearly shortest path;
* `HasApproxMidpoints.isLengthSpace`: a complete metric space with approximate midpoints is a
  length space (Burago–Burago–Ivanov, Theorem 2.4.16), by the dyadic construction of a
  Lipschitz path and its uniform extension from the dyadic rationals;
* `isLengthSpace_iff_hasApproxMidpoints`: the midpoint criterion for complete metric spaces;
* `isLengthSpace_of_subsingleton`, `NormedSpace.isLengthSpace`, and invariance under
  isometric equivalences.
-/

open Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Path

variable {X : Type*} [PseudoEMetricSpace X] {x y : X}

/-- The length of a path: the variation of its extension to `ℝ` over the unit interval. -/
def eLength (γ : Path x y) : ℝ≥0∞ :=
  eVariationOn γ.extend (Icc (0 : ℝ) 1)

/-- The endpoints of a path are at most its length apart. -/
theorem edist_le_eLength (γ : Path x y) : edist x y ≤ γ.eLength := by
  have h := eVariationOn.edist_le γ.extend (s := Icc (0 : ℝ) 1)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  rwa [γ.extend_zero, γ.extend_one] at h

/-- The three-point partition `0 ≤ s ≤ 1`: the distances from an intermediate point of a path
to its endpoints add up to at most the length of the path. -/
theorem edist_add_edist_le_eLength (γ : Path x y) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    edist x (γ.extend s) + edist (γ.extend s) y ≤ γ.eLength := by
  have h₁ := eVariationOn.edist_le γ.extend (s := Icc (0 : ℝ) s)
    (left_mem_Icc.2 hs.1) (right_mem_Icc.2 hs.1)
  have h₂ := eVariationOn.edist_le γ.extend (s := Icc s 1)
    (left_mem_Icc.2 hs.2) (right_mem_Icc.2 hs.2)
  rw [γ.extend_zero] at h₁
  rw [γ.extend_one] at h₂
  have hsum := eVariationOn.Icc_add_Icc γ.extend (s := univ) hs.1 hs.2 (mem_univ s)
  simp only [univ_inter] at hsum
  calc edist x (γ.extend s) + edist (γ.extend s) y
      ≤ eVariationOn γ.extend (Icc 0 s) + eVariationOn γ.extend (Icc s 1) := add_le_add h₁ h₂
    _ = γ.eLength := hsum

/-- A constant path has length zero. -/
@[simp] theorem eLength_refl (x : X) : (Path.refl x).eLength = 0 := by
  refine eVariationOn.constant_on ?_
  rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩
  simp

/-- A path that is `K`-Lipschitz as a map on the unit interval has length at most `K`. -/
theorem eLength_le_of_lipschitzWith (γ : Path x y) {K : ℝ≥0} (hγ : LipschitzWith K γ) :
    γ.eLength ≤ K := by
  have hext : LipschitzWith K γ.extend := by
    have h := hγ.comp (LipschitzWith.projIcc (zero_le_one : (0 : ℝ) ≤ 1))
    rw [mul_one] at h
    exact h
  have h := (hext.lipschitzOnWith (s := univ)).comp_eVariationOn_le
    (g := id) (s := Icc (0 : ℝ) 1) (mapsTo_univ _ _)
  rw [eVariationOn_id_Icc, sub_zero, ENNReal.ofReal_one, mul_one] at h
  exact h

/-- An isometric map does not change the length of a path. -/
theorem eLength_map_of_isometry {Y : Type*} [PseudoEMetricSpace Y] (γ : Path x y) {f : X → Y}
    (hf : Isometry f) : (γ.map hf.continuous).eLength = γ.eLength := by
  have hext : (γ.map hf.continuous).extend = f ∘ γ.extend := by
    ext t
    simp [Path.extend, IccExtend]
  unfold eLength
  rw [hext]
  simp only [eVariationOn, Function.comp_apply, hf.edist_eq]

end Path

section LengthSpace

variable (X : Type*) [PseudoEMetricSpace X]

/-- A pseudo-extended-metric space is a length space when the extended distance between any two
points is the infimum of the lengths (`Path.eLength`) of the continuous paths joining them. Two
points joined by no path of finite length are at distance `∞`. -/
def IsLengthSpace : Prop :=
  ∀ x y : X, edist x y = ⨅ γ : Path x y, γ.eLength

/-- Approximate midpoints: for any two points and any `ε > 0` there is a point whose distances
to both are at most half their distance plus `ε`. -/
def HasApproxMidpoints : Prop :=
  ∀ x y : X, ∀ ε : ℝ≥0∞, 0 < ε → ∃ z, max (edist x z) (edist z y) ≤ edist x y / 2 + ε

variable {X}

/-- The infimum condition is equivalent to the existence of a path of length less than any
strict upper bound of the distance. -/
theorem isLengthSpace_iff :
    IsLengthSpace X ↔ ∀ x y : X, ∀ r, edist x y < r → ∃ γ : Path x y, γ.eLength < r := by
  refine ⟨fun h x y r hr => ?_, fun h x y => ?_⟩
  · rw [h x y] at hr
    exact iInf_lt_iff.1 hr
  · refine le_antisymm (le_iInf fun γ => γ.edist_le_eLength) ?_
    refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
    obtain ⟨γ, hγ⟩ := h x y r hr
    exact (iInf_le _ γ).trans hγ.le

/-- In a length space, two points at distance less than `r` are joined by a path of length
less than `r`. -/
theorem IsLengthSpace.exists_eLength_lt (h : IsLengthSpace X) {x y : X} {r : ℝ≥0∞}
    (hr : edist x y < r) : ∃ γ : Path x y, γ.eLength < r :=
  isLengthSpace_iff.1 h x y r hr

/-- A space with at most one point is a length space. -/
theorem isLengthSpace_of_subsingleton [Subsingleton X] : IsLengthSpace X := by
  refine isLengthSpace_iff.2 fun x y r hr => ?_
  obtain rfl := Subsingleton.elim x y
  exact ⟨Path.refl x, by rwa [Path.eLength_refl, ← edist_self x]⟩

/-- Being a length space is invariant under isometric equivalences. -/
theorem IsLengthSpace.of_isometryEquiv {Y : Type*} [PseudoEMetricSpace Y] (e : X ≃ᵢ Y)
    (h : IsLengthSpace X) : IsLengthSpace Y := by
  refine isLengthSpace_iff.2 fun x y r hr => ?_
  rw [← e.apply_symm_apply x, ← e.apply_symm_apply y, e.edist_eq] at hr
  obtain ⟨γ, hγ⟩ := h.exists_eLength_lt hr
  refine ⟨(γ.map e.isometry.continuous).cast (e.apply_symm_apply x).symm
    (e.apply_symm_apply y).symm, ?_⟩
  have hc : ((γ.map e.isometry.continuous).cast (e.apply_symm_apply x).symm
      (e.apply_symm_apply y).symm).eLength = (γ.map e.isometry.continuous).eLength := rfl
  rwa [hc, Path.eLength_map_of_isometry γ e.isometry]

/-- Isometrically equivalent spaces are length spaces together. -/
theorem IsometryEquiv.isLengthSpace_iff {Y : Type*} [PseudoEMetricSpace Y] (e : X ≃ᵢ Y) :
    IsLengthSpace X ↔ IsLengthSpace Y :=
  ⟨IsLengthSpace.of_isometryEquiv e, IsLengthSpace.of_isometryEquiv e.symm⟩

/-- **A length space has approximate midpoints.** On a path of length less than `d + 2ε`, the
intermediate value theorem gives a point equidistant from the endpoints, and the three-point
partition bounds twice that distance by the length. -/
theorem IsLengthSpace.hasApproxMidpoints (h : IsLengthSpace X) : HasApproxMidpoints X := by
  intro x y ε hε
  by_cases htop : edist x y = ∞
  · refine ⟨x, ?_⟩
    rw [htop, ENNReal.top_div_of_ne_top ENNReal.ofNat_ne_top, top_add]
    exact le_top
  have hlt : edist x y < edist x y + 2 * ε :=
    ENNReal.lt_add_right htop (by positivity)
  obtain ⟨γ, hγ⟩ := h.exists_eLength_lt hlt
  obtain ⟨s, hs, hseq⟩ := isPreconnected_Icc.intermediate_value₂
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    (f := fun s => edist x (γ.extend s)) (g := fun s => edist (γ.extend s) y)
    (continuous_const.edist γ.continuous_extend).continuousOn
    (γ.continuous_extend.edist continuous_const).continuousOn
    (by simp) (by simp)
  refine ⟨γ.extend s, ?_⟩
  rw [← hseq, max_self]
  have h2 : edist x (γ.extend s) * 2 ≤ edist x y + 2 * ε := by
    rw [mul_two]
    nth_rewrite 2 [hseq]
    exact (γ.edist_add_edist_le_eLength hs).trans hγ.le
  calc edist x (γ.extend s) ≤ (edist x y + 2 * ε) / 2 :=
        (ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)).2 h2
    _ = edist x y / 2 + ε := by
        rw [ENNReal.add_div, mul_comm,
          ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]

end LengthSpace

section Metric

variable {X : Type*}

/-- In a pseudometric space, approximate midpoints in the real distance. -/
theorem hasApproxMidpoints_iff_forall_dist [PseudoMetricSpace X] :
    HasApproxMidpoints X ↔
      ∀ x y : X, ∀ ε : ℝ, 0 < ε → ∃ z, max (dist x z) (dist z y) ≤ dist x y / 2 + ε := by
  have key : ∀ x y z : X, ∀ ε : ℝ, 0 < ε →
      (max (edist x z) (edist z y) ≤ edist x y / 2 + ENNReal.ofReal ε ↔
        max (dist x z) (dist z y) ≤ dist x y / 2 + ε) := by
    intro x y z ε hε
    have h2 : ENNReal.ofReal (dist x y) / 2 = ENNReal.ofReal (dist x y / 2) := by
      rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat]
    rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_max, h2,
      ← ENNReal.ofReal_add (by positivity) hε.le,
      ENNReal.ofReal_le_ofReal_iff (by positivity)]
  refine ⟨fun h x y ε hε => ?_, fun h x y ε hε => ?_⟩
  · obtain ⟨z, hz⟩ := h x y (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
    exact ⟨z, (key x y z ε hε).1 hz⟩
  · by_cases htop : ε = ∞
    · refine ⟨x, ?_⟩
      rw [htop, add_top]
      exact le_top
    have hε' : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
    obtain ⟨z, hz⟩ := h x y ε.toReal hε'
    refine ⟨z, ?_⟩
    have h' := (key x y z ε.toReal hε').2 hz
    rwa [ENNReal.ofReal_toReal htop] at h'

/-- In a pseudometric length space, approximate midpoints in the real distance. -/
theorem IsLengthSpace.exists_max_dist_le [PseudoMetricSpace X] (h : IsLengthSpace X)
    (x y : X) {ε : ℝ} (hε : 0 < ε) : ∃ z, max (dist x z) (dist z y) ≤ dist x y / 2 + ε :=
  hasApproxMidpoints_iff_forall_dist.1 h.hasApproxMidpoints x y ε hε

end Metric

namespace HasApproxMidpoints

/-! ### The dyadic construction -/

section Tree

variable {X : Type*}

/-- The dyadic midpoint tree: level `0` is `x` at index `0` and `y` at every other index; level
`n + 1` keeps level `n` at even indices and inserts `m n a b` between consecutive points. -/
def dyadicTree (m : ℕ → X → X → X) (x y : X) : ℕ → ℕ → X
  | 0 => fun k => if k = 0 then x else y
  | n + 1 => fun k => if k % 2 = 0 then dyadicTree m x y n (k / 2) else
      m n (dyadicTree m x y n (k / 2)) (dyadicTree m x y n (k / 2 + 1))

variable (m : ℕ → X → X → X) (x y : X)

theorem dyadicTree_succ_two_mul (n k : ℕ) :
    dyadicTree m x y (n + 1) (2 * k) = dyadicTree m x y n k := by
  simp [dyadicTree]

theorem dyadicTree_succ_two_mul_add_one (n k : ℕ) :
    dyadicTree m x y (n + 1) (2 * k + 1) =
      m n (dyadicTree m x y n k) (dyadicTree m x y n (k + 1)) := by
  have h1 : (2 * k + 1) % 2 = 1 := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  simp [dyadicTree, h1, h2]

theorem dyadicTree_zero_right (n : ℕ) : dyadicTree m x y n 0 = x := by
  induction n with
  | zero => simp [dyadicTree]
  | succ n ih => simpa [ih] using dyadicTree_succ_two_mul m x y n 0

theorem dyadicTree_two_pow (n : ℕ) : dyadicTree m x y n (2 ^ n) = y := by
  induction n with
  | zero => simp [dyadicTree]
  | succ n ih => rw [pow_succ, mul_comm, dyadicTree_succ_two_mul, ih]

theorem dyadicTree_add_mul_two_pow (n j k : ℕ) :
    dyadicTree m x y (n + j) (k * 2 ^ j) = dyadicTree m x y n k := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← add_assoc, pow_succ, ← mul_assoc, mul_comm _ 2, dyadicTree_succ_two_mul, ih]

/-- Two dyadic representations of the same real number give the same tree point. -/
theorem dyadicTree_eq_of_div_eq {n k l j : ℕ}
    (h : (k : ℝ) / 2 ^ n = (l : ℝ) / 2 ^ j) :
    dyadicTree m x y n k = dyadicTree m x y j l := by
  have hnat : k * 2 ^ j = l * 2 ^ n := by
    have h2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
    have h2j : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero _ two_ne_zero
    rw [div_eq_div_iff h2n h2j] at h
    exact_mod_cast h
  rw [← dyadicTree_add_mul_two_pow m x y n j k, hnat, add_comm,
    dyadicTree_add_mul_two_pow m x y j n l]

end Tree

variable {X : Type*} [MetricSpace X] {m : ℕ → X → X → X} {x y : X}

/-- Consecutive points at level `n` are at most `(d + η) / 2ⁿ` apart, for midpoints with
errors `η / 4ⁿ⁺¹`. -/
theorem dist_dyadicTree_succ_le {η : ℝ}
    (hm : ∀ n a b, max (dist a (m n a b)) (dist (m n a b) b) ≤ dist a b / 2 + η / 4 ^ (n + 1))
    (n k : ℕ) :
    dist (dyadicTree m x y n k) (dyadicTree m x y n (k + 1)) ≤
      (dist x y + η - η / 2 ^ n) / 2 ^ n := by
  induction n generalizing k with
  | zero =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [dyadicTree]
    · simp [dyadicTree, hk.ne', dist_nonneg]
  | succ n ih =>
    have hstep : ((dist x y + η - η / 2 ^ n) / 2 ^ n) / 2 + η / 4 ^ (n + 1) =
        (dist x y + η - η / 2 ^ (n + 1)) / 2 ^ (n + 1) := by
      have h4 : (4 : ℝ) ^ (n + 1) = 2 ^ (n + 1) * 2 ^ (n + 1) := by
        rw [← mul_pow]; norm_num
      rw [h4, pow_succ]
      field_simp
      ring
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
    · rw [dyadicTree_succ_two_mul, dyadicTree_succ_two_mul_add_one, ← hstep]
      refine (le_max_left _ _).trans ((hm n _ _).trans ?_)
      gcongr
      exact ih j
    · rw [dyadicTree_succ_two_mul_add_one, show 2 * j + 1 + 1 = 2 * (j + 1) by ring,
        dyadicTree_succ_two_mul, ← hstep]
      refine (le_max_right _ _).trans ((hm n _ _).trans ?_)
      gcongr
      exact ih j

/-- Points at level `n` are `(d + η) / 2ⁿ`-Lipschitz in their index. -/
theorem dist_dyadicTree_le {η : ℝ} (hη : 0 ≤ η)
    (hm : ∀ n a b, max (dist a (m n a b)) (dist (m n a b) b) ≤ dist a b / 2 + η / 4 ^ (n + 1))
    (n a b : ℕ) :
    dist (dyadicTree m x y n a) (dyadicTree m x y n b) ≤
      (dist x y + η) * |(b : ℝ) - a| / 2 ^ n := by
  have hcons (k : ℕ) : dist (dyadicTree m x y n k) (dyadicTree m x y n (k + 1)) ≤
      (dist x y + η) / 2 ^ n := by
    refine (dist_dyadicTree_succ_le hm n k).trans ?_
    gcongr
    linarith [show 0 ≤ η / 2 ^ n by positivity]
  have hmono : ∀ a b : ℕ, a ≤ b → dist (dyadicTree m x y n a) (dyadicTree m x y n b) ≤
      (dist x y + η) * ((b : ℝ) - a) / 2 ^ n := by
    intro a b hab
    refine (dist_le_Ico_sum_dist _ hab).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun k _ => hcons k).trans_eq ?_
    rw [Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hab]
    ring
  rcases le_total a b with hab | hba
  · rw [abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hab))]
    exact hmono a b hab
  · rw [dist_comm, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hba))]
    exact hmono b a hba

/-- Points of different levels are `(d + η)`-Lipschitz in their dyadic position. -/
theorem dist_dyadicTree_le_abs {η : ℝ} (hη : 0 ≤ η)
    (hm : ∀ n a b, max (dist a (m n a b)) (dist (m n a b) b) ≤ dist a b / 2 + η / 4 ^ (n + 1))
    (n k j l : ℕ) :
    dist (dyadicTree m x y n k) (dyadicTree m x y j l) ≤
      (dist x y + η) * |(k : ℝ) / 2 ^ n - (l : ℝ) / 2 ^ j| := by
  rw [← dyadicTree_add_mul_two_pow m x y n j k, ← dyadicTree_add_mul_two_pow m x y j n l,
    add_comm j n]
  refine (dist_dyadicTree_le hη hm (n + j) _ _).trans_eq ?_
  have h2 : (0 : ℝ) < 2 ^ (n + j) := by positivity
  have key : ((l * 2 ^ n : ℕ) : ℝ) - ((k * 2 ^ j : ℕ) : ℝ) =
      -(((k : ℝ) / 2 ^ n - (l : ℝ) / 2 ^ j) * 2 ^ (n + j)) := by
    push_cast
    rw [pow_add]
    field_simp
    ring
  rw [key, abs_neg, abs_mul, abs_of_pos h2, ← mul_assoc, mul_div_cancel_right₀ _ h2.ne']

end HasApproxMidpoints

namespace HasApproxMidpoints

variable {X : Type*} [MetricSpace X]

/-- The dyadic rationals of the unit interval. -/
private def dyadicSet : Set unitInterval :=
  {t | ∃ n k : ℕ, (t : ℝ) = (k : ℝ) / 2 ^ n}

private theorem dense_dyadicSet : Dense dyadicSet := by
  rw [Metric.dense_iff]
  intro t r hr
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr (show (1 / 2 : ℝ) < 1 by norm_num)
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  set k := ⌊(t : ℝ) * 2 ^ n⌋₊ with hk
  have hkle : (k : ℝ) ≤ (t : ℝ) * 2 ^ n := Nat.floor_le (mul_nonneg t.2.1 h2n.le)
  have hklt : (t : ℝ) * 2 ^ n < k + 1 := Nat.lt_floor_add_one _
  have hmem : (k : ℝ) / 2 ^ n ∈ Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_one h2n]
    exact hkle.trans (mul_le_of_le_one_left h2n.le t.2.2)
  refine ⟨⟨(k : ℝ) / 2 ^ n, hmem⟩, ?_, n, k, rfl⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
  have h1 : (k : ℝ) / 2 ^ n ≤ t := by rw [div_le_iff₀ h2n]; exact hkle
  have h2 : (t : ℝ) - k / 2 ^ n < 1 / 2 ^ n := by
    have h3 : (t : ℝ) < (k + 1) / 2 ^ n := by
      rw [lt_div_iff₀ h2n]
      exact hklt
    rw [add_div] at h3
    linarith
  rw [abs_of_nonpos (by simpa using h1), neg_sub]
  calc (t : ℝ) - k / 2 ^ n < 1 / 2 ^ n := h2
    _ = (1 / 2) ^ n := by rw [one_div_pow]
    _ < r := hn

variable [CompleteSpace X]

/-- The dyadic construction: in a complete metric space with approximate midpoints, any two
points are joined by a `(d + η)`-Lipschitz path, for every `η > 0`. -/
theorem exists_path_lipschitzWith (h : HasApproxMidpoints X) (x y : X) {η : ℝ}
    (hη : 0 < η) : ∃ γ : Path x y, LipschitzWith (Real.toNNReal (dist x y + η)) γ := by
  classical
  have hmid := hasApproxMidpoints_iff_forall_dist.1 h
  have hεpos (n : ℕ) : 0 < η / 4 ^ (n + 1) := by positivity
  choose mid hmid using fun n a b => hmid a b (η / 4 ^ (n + 1)) (hεpos n)
  set K : ℝ := dist x y + η with hK
  have hK0 : 0 ≤ K := by positivity
  let q := dyadicTree mid x y
  have hq : ∀ n k j l : ℕ, dist (q n k) (q j l) ≤ K * |(k : ℝ) / 2 ^ n - (l : ℝ) / 2 ^ j| :=
    dist_dyadicTree_le_abs hη.le hmid
  have hrep : ∀ t ∈ dyadicSet, ∃ p : ℕ × ℕ, (t : ℝ) = (p.2 : ℝ) / 2 ^ p.1 := by
    rintro t ⟨n, k, hnk⟩
    exact ⟨(n, k), hnk⟩
  choose rep hrep using hrep
  let f : dyadicSet → X := fun t => q (rep t t.2).1 (rep t t.2).2
  have hf_eq : ∀ (t : dyadicSet) (n k : ℕ), (t : ℝ) = (k : ℝ) / 2 ^ n → f t = q n k := by
    intro t n k ht
    exact dyadicTree_eq_of_div_eq mid x y ((hrep t t.2).symm.trans ht)
  have hf_lip : ∀ s t : dyadicSet, dist (f s) (f t) ≤ K * dist s t := by
    intro s t
    rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, hrep s s.2, hrep t t.2]
    exact hq _ _ _ _
  have hf_lip' : LipschitzWith (Real.toNNReal K) f := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    rw [Real.coe_toNNReal _ hK0]
    exact hf_lip s t
  have hS := dense_dyadicSet
  have hlim : ∀ a : unitInterval, ∃ b, Tendsto f (comap (↑) (𝓝 a)) (𝓝 b) := fun a =>
    uniformly_extend_exists (isUniformInducing_val _) hS.denseRange_val
      hf_lip'.uniformContinuous a
  let g : unitInterval → X := hS.extend f
  have hg_cont : Continuous g := hS.continuous_extend hlim
  have hg_eq : ∀ t : dyadicSet, g t = f t := hS.extend_eq hf_lip'.continuous
  have hg_lip : ∀ a b : unitInterval, dist (g a) (g b) ≤ K * dist a b := by
    intro a b
    refine DenseRange.induction_on₂ hS.denseRange_val
      (p := fun a b => dist (g a) (g b) ≤ K * dist a b) ?_ (fun s t => ?_) a b
    · exact isClosed_le (by fun_prop) (by fun_prop)
    · rw [hg_eq, hg_eq]
      exact hf_lip s t
  have h0 : (0 : unitInterval) ∈ dyadicSet := ⟨0, 0, by simp⟩
  have h1 : (1 : unitInterval) ∈ dyadicSet := ⟨0, 1, by simp⟩
  have hg0 : g 0 = x := by
    have := hg_eq ⟨0, h0⟩
    rw [hf_eq ⟨0, h0⟩ 0 0 (by simp)] at this
    simpa [q, dyadicTree] using this
  have hg1 : g 1 = y := by
    have := hg_eq ⟨1, h1⟩
    rw [hf_eq ⟨1, h1⟩ 0 1 (by simp)] at this
    simpa [q, dyadicTree] using this
  refine ⟨⟨⟨g, hg_cont⟩, hg0, hg1⟩, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
  rw [Real.coe_toNNReal _ hK0]
  exact hg_lip a b

/-- **The midpoint criterion, converse direction** (Burago–Burago–Ivanov, Theorem 2.4.16): a
complete metric space with approximate midpoints is a length space. -/
theorem isLengthSpace (h : HasApproxMidpoints X) : IsLengthSpace X := by
  refine isLengthSpace_iff.2 fun x y r hr => ?_
  rw [edist_dist] at hr
  obtain ⟨c, hc0, hdc, hcr⟩ := ENNReal.lt_iff_exists_real_btwn.1 hr
  have hd : dist x y < c := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).1 hdc
  obtain ⟨γ, hγ⟩ := h.exists_path_lipschitzWith x y (sub_pos.2 hd)
  refine ⟨γ, (γ.eLength_le_of_lipschitzWith hγ).trans_lt ?_⟩
  rw [add_sub_cancel]
  exact hcr

end HasApproxMidpoints

/-- **The midpoint criterion** (Burago–Burago–Ivanov, Theorem 2.4.16): a complete metric space
is a length space if and only if it has approximate midpoints. -/
theorem isLengthSpace_iff_hasApproxMidpoints {X : Type*} [MetricSpace X] [CompleteSpace X] :
    IsLengthSpace X ↔ HasApproxMidpoints X :=
  ⟨IsLengthSpace.hasApproxMidpoints, HasApproxMidpoints.isLengthSpace⟩

/-- A complete metric space with approximate midpoints in the real distance is a length
space. -/
theorem isLengthSpace_of_forall_exists_max_dist_le {X : Type*} [MetricSpace X] [CompleteSpace X]
    (h : ∀ x y : X, ∀ ε : ℝ, 0 < ε → ∃ z, max (dist x z) (dist z y) ≤ dist x y / 2 + ε) :
    IsLengthSpace X :=
  (hasApproxMidpoints_iff_forall_dist.2 h).isLengthSpace

/-- A real normed space is a length space: the segment between two points has length equal to
their distance. -/
theorem NormedSpace.isLengthSpace (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    IsLengthSpace E := by
  refine isLengthSpace_iff.2 fun x y r hr => ?_
  let γ : Path x y :=
    { toFun := fun t => x + (t : ℝ) • (y - x)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have hγ : LipschitzWith (nnnorm (y - x)) γ := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    change dist (x + (a : ℝ) • (y - x)) (x + (b : ℝ) • (y - x)) ≤ _
    rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, coe_nnnorm, Subtype.dist_eq,
      Real.dist_eq, Real.norm_eq_abs, mul_comm]
  refine ⟨γ, (γ.eLength_le_of_lipschitzWith hγ).trans_lt ?_⟩
  rwa [edist_comm, edist_nndist, nndist_eq_nnnorm] at hr
