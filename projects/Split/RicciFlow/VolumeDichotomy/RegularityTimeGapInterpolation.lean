/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-! # Canonical affine interpolation across compact time gaps

The two endpoints are extremal points of the original compact set. In particular,
no enumeration or cover of its complementary intervals is part of the data.
-/
noncomputable section
open Set Filter
open scoped Topology
namespace RicciFlow.VolumeDichotomy

/-- The last retained time at or before `s`. -/
def timeGapLeft (S : Set ℝ) (s : ℝ) : ℝ := sSup (S ∩ Iic s)

/-- The first retained time at or after `s`. -/
def timeGapRight (S : Set ℝ) (s : ℝ) : ℝ := sInf (S ∩ Ici s)

theorem timeGapLeft_isGreatest {S : Set ℝ} (hS : IsCompact S) {a s : ℝ}
    (ha : a ∈ S) (has : a ≤ s) :
    IsGreatest (S ∩ Iic s) (timeGapLeft S s) :=
  (hS.inter_right isClosed_Iic).isGreatest_sSup ⟨a, ha, has⟩

theorem timeGapRight_isLeast {S : Set ℝ} (hS : IsCompact S) {b s : ℝ}
    (hb : b ∈ S) (hsb : s ≤ b) :
    IsLeast (S ∩ Ici s) (timeGapRight S s) :=
  (hS.inter_right isClosed_Ici).isLeast_sInf ⟨b, hb, hsb⟩

theorem timeGapLeft_eq_self {S : Set ℝ} (hS : IsCompact S) {s : ℝ} (hs : s ∈ S) :
    timeGapLeft S s = s :=
  le_antisymm (timeGapLeft_isGreatest hS hs le_rfl).1.2
    ((timeGapLeft_isGreatest hS hs le_rfl).2 ⟨hs, show s ≤ s from le_rfl⟩)

theorem timeGapRight_eq_self {S : Set ℝ} (hS : IsCompact S) {s : ℝ} (hs : s ∈ S) :
    timeGapRight S s = s :=
  le_antisymm ((timeGapRight_isLeast hS hs le_rfl).2 ⟨hs, show s ≤ s from le_rfl⟩)
    (timeGapRight_isLeast hS hs le_rfl).1.2

/-- Both canonical gap endpoints belong to the retained set and bracket `s`. -/
theorem timeGap_bracket {S : Set ℝ} (hS : IsCompact S) {a b s : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hs : s ∈ Icc a b) :
    timeGapLeft S s ∈ S ∧ timeGapRight S s ∈ S ∧
      a ≤ timeGapLeft S s ∧ timeGapLeft S s ≤ s ∧
      s ≤ timeGapRight S s ∧ timeGapRight S s ≤ b := by
  have hl := timeGapLeft_isGreatest hS ha hs.1
  have hr := timeGapRight_isLeast hS hb hs.2
  exact ⟨hl.1.1, hr.1.1, hl.2 ⟨ha, hs.1⟩, hl.1.2,
    hr.1.2, hr.2 ⟨hb, hs.2⟩⟩

/-- The open interval between canonical endpoints contains no retained time. -/
theorem timeGap_open_disjoint {S : Set ℝ} (hS : IsCompact S) {a b s : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hs : s ∈ Icc a b) :
    Disjoint S (Ioo (timeGapLeft S s) (timeGapRight S s)) := by
  apply Set.disjoint_left.mpr
  intro t ht hts
  by_cases h : t ≤ s
  · exact (not_lt_of_ge ((timeGapLeft_isGreatest hS ha hs.1).2 ⟨ht, h⟩)) hts.1
  · exact (not_lt_of_ge ((timeGapRight_isLeast hS hb hs.2).2
      ⟨ht, le_of_lt (lt_of_not_ge h)⟩)) hts.2

theorem timeGap_strict_bracket {S : Set ℝ} (hS : IsCompact S) {a b s : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hs : s ∈ Icc a b) (hsS : s ∉ S) :
    timeGapLeft S s < s ∧ s < timeGapRight S s := by
  obtain ⟨hlS, hrS, _, hl, hr, _⟩ := timeGap_bracket hS ha hb hs
  exact ⟨lt_of_le_of_ne hl (fun h => hsS (h ▸ hlS)),
    lt_of_le_of_ne hr (fun h => hsS (h.symm ▸ hrS))⟩

/-- A point of a complementary interval has the same canonical endpoints. -/
theorem timeGap_endpoints_on_gap {S : Set ℝ} (hS : IsCompact S) {l r u : ℝ}
    (hl : l ∈ S) (hr : r ∈ S) (hgap : Disjoint S (Ioo l r))
    (hu : u ∈ Ioo l r) : timeGapLeft S u = l ∧ timeGapRight S u = r := by
  have hleft := timeGapLeft_isGreatest hS hl hu.1.le
  have hright := timeGapRight_isLeast hS hr hu.2.le
  constructor
  · apply le_antisymm _ (hleft.2 ⟨hl, hu.1.le⟩)
    by_contra h
    exact (Set.disjoint_left.mp hgap hleft.1.1)
      ⟨lt_of_not_ge h, hleft.1.2.trans_lt hu.2⟩
  · apply le_antisymm (hright.2 ⟨hr, hu.2.le⟩)
    by_contra h
    exact (Set.disjoint_left.mp hgap hright.1.1)
      ⟨hu.1.trans_le hright.1.2, lt_of_not_ge h⟩

/-- Affine interpolation between two distinct times. -/
def timeGapAffine (F : ℝ → ℝ) (l r s : ℝ) : ℝ :=
  ((r - s) * F l + (s - l) * F r)/(r - l)

/-- Preserve `F` on the retained set and interpolate linearly on every gap. -/
def timeGapInterpolate (S : Set ℝ) (F : ℝ → ℝ) (s : ℝ) : ℝ :=
  by
    classical
    exact if s ∈ S then F s else timeGapAffine F (timeGapLeft S s) (timeGapRight S s) s

@[simp] theorem timeGapInterpolate_of_mem {S : Set ℝ} {F : ℝ → ℝ} {s : ℝ}
    (hs : s ∈ S) : timeGapInterpolate S F s = F s := by
  simp [timeGapInterpolate, hs]

theorem timeGapInterpolate_on_gap {S : Set ℝ} (hS : IsCompact S) {F : ℝ → ℝ}
    {l r u : ℝ} (hl : l ∈ S) (hr : r ∈ S) (hgap : Disjoint S (Ioo l r))
    (hu : u ∈ Ioo l r) : timeGapInterpolate S F u = timeGapAffine F l r u := by
  have huS : u ∉ S := fun h => (Set.disjoint_left.mp hgap h) hu
  obtain ⟨heql, heqr⟩ := timeGap_endpoints_on_gap hS hl hr hgap hu
  simp [timeGapInterpolate, huS, heql, heqr]

theorem timeGapAffine_hasDerivAt (F : ℝ → ℝ) {l r : ℝ} (s : ℝ) :
    HasDerivAt (timeGapAffine F l r) ((F r - F l)/(r - l)) s := by
  have h := (((hasDerivAt_const s r).sub (hasDerivAt_id s)).mul_const (F l) |>.add
    (((hasDerivAt_id s).sub_const l).mul_const (F r))).div_const (r - l)
  convert h using 1 <;> first | rfl | ring

/-- At any point strictly inside a complementary interval, the actual ordinary
derivative of the canonical interpolation is the secant slope. -/
theorem timeGapInterpolate_hasDerivAt_gap {S : Set ℝ} (hS : IsCompact S)
    {F : ℝ → ℝ} {l r s : ℝ} (hl : l ∈ S) (hr : r ∈ S)
    (hgap : Disjoint S (Ioo l r)) (hs : s ∈ Ioo l r) :
    HasDerivAt (timeGapInterpolate S F) ((F r - F l)/(r - l)) s := by
  apply (timeGapAffine_hasDerivAt F s).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
  exact timeGapInterpolate_on_gap hS hl hr hgap hu

/-- The weighted endpoint distances are exactly the distance to the current
time. This identity prevents a loss from comparing with the far gap endpoint. -/
theorem timeGapAffine_weighted_distance {t l s r : ℝ} (hlr : l ≠ r) :
    ((r - s) * (l - t) + (s - l) * (r - t))/(r - l) = s - t := by
  field_simp
  ring

/-- The affine error is precisely the weighted average of the two endpoint
errors, with the same linear model at `t`. -/
theorem timeGapAffine_remainder (F : ℝ → ℝ) {t l s r d : ℝ} (hlr : l ≠ r) :
    timeGapAffine F l r s - F t - d * (s - t) =
      ((r - s) * (F l - F t - d * (l - t)) + (s - l) * (F r - F t - d * (r - t)))/(r - l) := by
  dsimp [timeGapAffine]
  have h : r - l ≠ 0 := sub_ne_zero.mpr (Ne.symm hlr)
  field_simp
  ring

/-- Endpoint derivative remainder bounds pass through a gap with the exact
factor `s - t`, including the case `l=t`. -/
theorem timeGapAffine_remainder_bound (F : ℝ → ℝ) {t l s r d ε : ℝ}
    (hls : l ≤ s) (hsr : s ≤ r) (hlr : l < r)
    (hl : |F l - F t - d * (l - t)| ≤ ε * (l - t))
    (hr : |F r - F t - d * (r - t)| ≤ ε * (r - t)) :
    |timeGapAffine F l r s - F t - d * (s - t)| ≤ ε * (s - t) := by
  rw [timeGapAffine_remainder F hlr.ne]
  rw [abs_div, abs_of_pos (sub_pos.mpr hlr)]
  apply (div_le_iff₀ (sub_pos.mpr hlr)).mpr
  calc
    |(r - s) * (F l - F t - d * (l - t)) + (s - l) * (F r - F t - d * (r - t))| ≤
        |(r - s) * (F l - F t - d * (l - t))| +
          |(s - l) * (F r - F t - d * (r - t))| := abs_add_le _ _
    _ = (r - s) * |F l - F t - d * (l - t)| +
        (s - l) * |F r - F t - d * (r - t)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hsr),
        abs_of_nonneg (sub_nonneg.mpr hls)]
    _ ≤ (r - s) * (ε * (l - t)) + (s - l) * (ε * (r - t)) :=
      add_le_add (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hsr))
        (mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hls))
    _ = ε * (s - t) * (r - l) := by ring

end RicciFlow.VolumeDichotomy
