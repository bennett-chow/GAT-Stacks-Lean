/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The second-sheet threshold in the two-plane mass test

Source page: `/geometric-measure-theory/good-graph.html` ("A Lipschitz graph on the good set",
Chapter 12 §7), the `#problem` section, the `#room-for-two` figure and the paragraph after it,
the `#threshold` fold-out, the `#chord` boxed item and the `#sheet` fold-out.

**Setting.** Two parallel `m`-planes of multiplicity one lie at vertical distance `d`, with
`0 ≤ d ≤ 1`. A unit ball centered on the lower plane meets the upper plane in a disk of radius
`√(1 - d²)`. Dividing the combined mass by `ω_m`, the volume of the unit `m`-disk, gives the
ratio `1 + (1 - d²)^{m/2}`. The page compares this ratio with the mass bound `3/2`.

**Critical distance.** Put `d_m = √(1 - 2^{-2/m})` (`dm`, for real `m > 0`). Here we prove:

* `half_lt_rpow_iff_lt_dm`: for `m > 0` and `0 ≤ d ≤ 1`,
  `1/2 < (1 - d²)^{m/2} ↔ d < d_m`; `rpow_lt_half_iff_dm_lt` is the reverse comparison
  `(1 - d²)^{m/2} < 1/2 ↔ d_m < d`; `half_lt_rpow_iff_lt_dm_nat` restates the first for natural
  `m ≥ 1`. So the ratio exceeds `3/2` exactly when `d < d_m`.
* `rpow_one_sub_dm_sq`: at `d = d_m` the extra term equals `1/2` exactly (equality case of the
  mass bound; this is why the page needs the strict inequality `b < d_m`).
* `dm_two`: `d_2 = 1/√2`.
* `sqrt_one_sub_sq_rpow`: `(√(1 - d²))^m = (1 - d²)^{m/2}` whenever `d² ≤ 1`, i.e. the disk of
  radius `√(1 - d²)` has volume `ω_m (1 - d²)^{m/2}` (the volume formula itself is not proved
  here).

**Dimension dependence** (`#threshold`). `mass_ratio_dim_two_six`: `(1 - 0.6²)^{2/2} = 16/25`
and `(1 - 0.6²)^{6/2} = 4096/15625 ≈ 0.262`, hence `d_6 < 0.6 < d_2`. `mass_ratio_dim_24`: in
dimension 24 the ratio lies in `(1.4905, 1.4915)` at `d = 0.24` and in `(1.5055, 1.5065)` at
`d = 0.235` (the page's "about 1.491" and "about 1.506"), hence `0.235 < d_24 < 0.24`, and more
precisely `0.2369 < d_24 < 0.2370` (the page's "about 0.23691"). `dm_lt_quarter_iff`: for natural
`m ≥ 1`, `d_m < 1/4 ↔ 22 ≤ m`; so the restriction `d < 1/4` alone is not the threshold in every
dimension (equivalently `(15/16)^m < 1/4`, i.e. `4 < (16/15)^m`).

**Scalar steps of the chord estimate** (`#chord`, `#sheet`). `chord_mass_bound`: for `ω > 0`,
`m > 0` and `0 ≤ q ≤ b < d_m`,
`3ω/2 < ω(1 + (1 - b²)^{m/2}) ≤ ω(1 + (1 - q²)^{m/2})`; on the page `q = |Qy| ≤ |y| = b`, and
the lower bound `ω_m(1 + (1 - |Qy|²)^{m/2})` for the limiting mass contradicts the bound `3ω_m/2`.
`one_le_of_lower_mass`: if `ω > 0`, `ε > 0` and `ω ε^m ≤ c ω ε^m` then `1 ≤ c` (the step
`c_ε ≥ 1`).

Not proved here: the chord estimate itself, compactness of varifolds, the constancy of the
projected density, and the Lipschitz approximation theorem (`#theorem`). Only the scalar
inequalities above are formalized.
-/

namespace RicciFlow.MeasureTheory.SecondSheetThreshold

/-- The critical distance `d_m = √(1 - 2^{-2/m})` of the two-plane mass test, for real `m`
(the page's dimension). For `m > 0` the second disk contributes more than half a unit disk
exactly when the separation is below `d_m` (`half_lt_rpow_iff_lt_dm`). Outside `m > 0` the value
is a junk value (for `m = 0`, Lean's `-2 / 0 = 0` gives `dm 0 = 0`). -/
noncomputable def dm (m : ℝ) : ℝ := √(1 - (2 : ℝ) ^ (-2 / m))

/-- The key power identity: `(2^{-2/m})^{m/2} = 2^{-1} = 1/2` for `m > 0` (the hypothesis
`m ≠ 0` is used to cancel `m`). -/
theorem two_rpow_rpow {m : ℝ} (hm : 0 < m) : ((2 : ℝ) ^ (-2 / m)) ^ (m / 2) = 1 / 2 := by
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have h : -2 / m * (m / 2) = -1 := by field_simp
  rw [h, Real.rpow_neg_one]
  norm_num

/-- For `m > 0` the number `2^{-2/m}` lies in `(0, 1]`; the upper bound uses `-2/m ≤ 0`. -/
theorem two_rpow_le_one {m : ℝ} (hm : 0 < m) : (2 : ℝ) ^ (-2 / m) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) hm.le)

/-- The critical distance is nonnegative (it is a square root). -/
theorem dm_nonneg (m : ℝ) : 0 ≤ dm m := Real.sqrt_nonneg _

/-- For `m > 0`, `d_m² = 1 - 2^{-2/m}`; the radicand is nonnegative by `two_rpow_le_one`. -/
theorem dm_sq {m : ℝ} (hm : 0 < m) : dm m ^ 2 = 1 - (2 : ℝ) ^ (-2 / m) :=
  Real.sq_sqrt (sub_nonneg.mpr (two_rpow_le_one hm))

/-- **Threshold.** For `m > 0` and a separation `0 ≤ d ≤ 1`, the second disk has more than half
the mass of a unit disk, `1/2 < (1 - d²)^{m/2}`, exactly when `d < d_m`. Equivalently the mass
ratio `1 + (1 - d²)^{m/2}` exceeds `3/2` exactly when `d < d_m`. The hypothesis `d ≤ 1` makes
the base `1 - d²` nonnegative, `0 ≤ d` lets us take square roots, and `m > 0` makes `t ↦ t^{m/2}`
strictly increasing. -/
theorem half_lt_rpow_iff_lt_dm {m d : ℝ} (hm : 0 < m) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    1 / 2 < (1 - d ^ 2) ^ (m / 2) ↔ d < dm m := by
  have ha : 0 ≤ 1 - d ^ 2 := by nlinarith
  have hm2 : 0 < m / 2 := by positivity
  rw [← two_rpow_rpow hm,
    Real.rpow_lt_rpow_iff (Real.rpow_nonneg (by norm_num) _) ha hm2]
  exact ⟨fun h => (Real.lt_sqrt hd0).mpr (by linarith),
    fun h => by have := (Real.lt_sqrt hd0).mp h; linarith⟩

/-- **Reverse threshold.** For `m > 0` and `0 ≤ d ≤ 1`, the second disk has less than half the
mass of a unit disk, `(1 - d²)^{m/2} < 1/2`, exactly when `d_m < d` (same hypotheses as
`half_lt_rpow_iff_lt_dm`; at `d = d_m` neither holds, by `rpow_one_sub_dm_sq`). -/
theorem rpow_lt_half_iff_dm_lt {m d : ℝ} (hm : 0 < m) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    (1 - d ^ 2) ^ (m / 2) < 1 / 2 ↔ dm m < d := by
  have ha : 0 ≤ 1 - d ^ 2 := by nlinarith
  have hm2 : 0 < m / 2 := by positivity
  have hr : 0 ≤ 1 - (2 : ℝ) ^ (-2 / m) := sub_nonneg.mpr (two_rpow_le_one hm)
  rw [← two_rpow_rpow hm,
    Real.rpow_lt_rpow_iff ha (Real.rpow_nonneg (by norm_num) _) hm2]
  exact ⟨fun h => (Real.sqrt_lt hr hd0).mpr (by linarith),
    fun h => by have := (Real.sqrt_lt hr hd0).mp h; linarith⟩

/-- The threshold `half_lt_rpow_iff_lt_dm` for a natural dimension `m ≥ 1` (cast to `ℝ`). -/
theorem half_lt_rpow_iff_lt_dm_nat {m : ℕ} (hm : 1 ≤ m) {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    1 / 2 < (1 - d ^ 2) ^ ((m : ℝ) / 2) ↔ d < dm m :=
  half_lt_rpow_iff_lt_dm (Nat.cast_pos.mpr (by omega)) hd0 hd1

/-- **Equality at the threshold.** For `m > 0`, at the separation `d = d_m` the second disk has
exactly half the mass of a unit disk: `(1 - d_m²)^{m/2} = 1/2`, so the mass ratio is exactly
`3/2`. -/
theorem rpow_one_sub_dm_sq {m : ℝ} (hm : 0 < m) : (1 - dm m ^ 2) ^ (m / 2) = 1 / 2 := by
  rw [dm_sq hm, sub_sub_cancel, two_rpow_rpow hm]

/-- In dimension two the critical distance is `d_2 = 1/√2`. -/
theorem dm_two : dm 2 = 1 / √2 := by
  have h : (2 : ℝ) ^ ((-2 : ℝ) / 2) = 1 / 2 := by
    rw [show (-2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
    norm_num
  rw [dm, h, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.sqrt_div' 1 (by norm_num),
    Real.sqrt_one]

/-- The `m`-th power of the radius `√(1 - d²)` of the second disk equals `(1 - d²)^{m/2}`, for
every real `m`, provided `d² ≤ 1` (so the radicand is nonnegative). With the volume `ω_m r^m` of
an `m`-disk of radius `r` (not proved here) this is the extra mass ratio of the page. -/
theorem sqrt_one_sub_sq_rpow {m d : ℝ} (hd : d ^ 2 ≤ 1) :
    √(1 - d ^ 2) ^ m = (1 - d ^ 2) ^ (m / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]
  congr 1
  ring

/-- **Dimensions two and six at `d = 0.6`** (`#threshold`). The extra term is
`(1 - 0.6²)^{2/2} = 16/25 = 0.64` in dimension two and `(1 - 0.6²)^{6/2} = 4096/15625 ≈ 0.262`
in dimension six. Hence `d_6 < 0.6 < d_2`: the same separation violates the mass bound `3/2`
in dimension two and satisfies it in dimension six. -/
theorem mass_ratio_dim_two_six :
    (1 - (6 / 10 : ℝ) ^ 2) ^ ((2 : ℝ) / 2) = 16 / 25 ∧
      (1 - (6 / 10 : ℝ) ^ 2) ^ ((6 : ℝ) / 2) = 4096 / 15625 ∧
      dm 6 < 6 / 10 ∧ 6 / 10 < dm 2 := by
  have h2 : (1 - (6 / 10 : ℝ) ^ 2) ^ ((2 : ℝ) / 2) = 16 / 25 := by
    rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
    norm_num
  have h6 : (1 - (6 / 10 : ℝ) ^ 2) ^ ((6 : ℝ) / 2) = 4096 / 15625 := by
    rw [show (6 : ℝ) / 2 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  refine ⟨h2, h6, ?_, ?_⟩
  · exact (rpow_lt_half_iff_dm_lt (by norm_num) (by norm_num) (by norm_num)).mp
      (by rw [h6]; norm_num)
  · exact (half_lt_rpow_iff_lt_dm (by norm_num) (by norm_num) (by norm_num)).mp
      (by rw [h2]; norm_num)

/-- **Dimension 24** (`#threshold`). The mass ratio `1 + (1 - d²)^{24/2}` lies in
`(1.4905, 1.4915)` at `d = 0.24` (below `3/2`) and in `(1.5055, 1.5065)` at `d = 0.235` (above
`3/2`). Hence `0.235 < d_24 < 0.24`, and more precisely `0.2369 < d_24 < 0.2370`. All exponents
reduce to the natural number `12`, so these are comparisons of rational numbers. -/
theorem mass_ratio_dim_24 :
    14905 / 10000 < 1 + (1 - (6 / 25 : ℝ) ^ 2) ^ ((24 : ℝ) / 2) ∧
      1 + (1 - (6 / 25 : ℝ) ^ 2) ^ ((24 : ℝ) / 2) < 14915 / 10000 ∧
      15055 / 10000 < 1 + (1 - (47 / 200 : ℝ) ^ 2) ^ ((24 : ℝ) / 2) ∧
      1 + (1 - (47 / 200 : ℝ) ^ 2) ^ ((24 : ℝ) / 2) < 15065 / 10000 ∧
      47 / 200 < dm 24 ∧ dm 24 < 6 / 25 ∧
      2369 / 10000 < dm 24 ∧ dm 24 < 2370 / 10000 := by
  have e : ∀ x : ℝ, x ^ ((24 : ℝ) / 2) = x ^ 12 := fun x => by
    rw [show (24 : ℝ) / 2 = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  refine ⟨by rw [e]; norm_num, by rw [e]; norm_num, by rw [e]; norm_num, by rw [e]; norm_num,
    ?_, ?_, ?_, ?_⟩
  · exact (half_lt_rpow_iff_lt_dm (by norm_num) (by norm_num) (by norm_num)).mp
      (by rw [e]; norm_num)
  · exact (rpow_lt_half_iff_dm_lt (by norm_num) (by norm_num) (by norm_num)).mp
      (by rw [e]; norm_num)
  · exact (half_lt_rpow_iff_lt_dm (by norm_num) (by norm_num) (by norm_num)).mp
      (by rw [e]; norm_num)
  · exact (rpow_lt_half_iff_dm_lt (by norm_num) (by norm_num) (by norm_num)).mp
      (by rw [e]; norm_num)

/-- `(15/16)^m < 1/4` exactly when `m ≥ 22`: `(15/16)^{21} ≈ 0.258` and `(15/16)^{22} ≈ 0.242`,
and the powers decrease. -/
theorem fifteen_sixteenths_pow_lt_iff (m : ℕ) : (15 / 16 : ℝ) ^ m < 1 / 4 ↔ 22 ≤ m := by
  constructor
  · intro h
    by_contra hm
    have h21 : (15 / 16 : ℝ) ^ 21 ≤ (15 / 16 : ℝ) ^ m :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have : (1 / 4 : ℝ) < (15 / 16 : ℝ) ^ 21 := by norm_num
    linarith
  · intro hm
    have h22 : (15 / 16 : ℝ) ^ m ≤ (15 / 16 : ℝ) ^ 22 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    have : (15 / 16 : ℝ) ^ 22 < 1 / 4 := by norm_num
    linarith

/-- **Where `1/4` binds** (`#threshold`). For a natural dimension `m ≥ 1`, `d_m < 1/4` exactly
when `m ≥ 22`. Equivalently `(15/16)^m < 1/4`, i.e. `4 < (16/15)^m`. The hypothesis `m ≥ 1` is
needed: Lean's junk value `dm 0 = 0` is below `1/4`. -/
theorem dm_lt_quarter_iff {m : ℕ} (hm : 1 ≤ m) : dm m < 1 / 4 ↔ 22 ≤ m := by
  have hM : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  rw [← rpow_lt_half_iff_dm_lt hM (by norm_num) (by norm_num), ← fifteen_sixteenths_pow_lt_iff]
  have hsq : ((1 - (1 / 4 : ℝ) ^ 2) ^ ((m : ℝ) / 2)) ^ 2 = (15 / 16 : ℝ) ^ m := by
    rw [← Real.rpow_mul_natCast (by norm_num), show (m : ℝ) / 2 * ((2 : ℕ) : ℝ) = (m : ℝ) by
      push_cast; ring, Real.rpow_natCast]
    norm_num
  have h0 : 0 ≤ (1 - (1 / 4 : ℝ) ^ 2) ^ ((m : ℝ) / 2) := Real.rpow_nonneg (by norm_num) _
  rw [← hsq]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- **Scalar step of the chord estimate** (`#chord`, `#sheet`). Let `ω > 0` (the volume `ω_m`
of the unit `m`-disk), `m > 0`, and `0 ≤ q ≤ b < d_m` (on the page `q = |Qy| ≤ |y| = b`). Then
`3ω/2 < ω(1 + (1 - b²)^{m/2}) ≤ ω(1 + (1 - q²)^{m/2})`. The strict inequality is
`half_lt_rpow_iff_lt_dm` (it uses `b < d_m`, hence `b ≤ 1`); the second inequality is the
monotonicity of `t ↦ t^{m/2}` on `t ≥ 0`, applied to `1 - b² ≤ 1 - q²` (it uses `0 ≤ q ≤ b`). So
two disks at heights `0` and `Qy` have more mass than the bound `3ω/2` allows. -/
theorem chord_mass_bound {m ω q b : ℝ} (hm : 0 < m) (hω : 0 < ω) (hq : 0 ≤ q) (hqb : q ≤ b)
    (hb : b < dm m) :
    3 * ω / 2 < ω * (1 + (1 - b ^ 2) ^ (m / 2)) ∧
      ω * (1 + (1 - b ^ 2) ^ (m / 2)) ≤ ω * (1 + (1 - q ^ 2) ^ (m / 2)) := by
  have hb0 : 0 ≤ b := hq.trans hqb
  have hb1 : b ≤ 1 := by
    have := dm_sq hm
    have := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-2 / m)
    nlinarith [dm_nonneg m]
  have h1 := (half_lt_rpow_iff_lt_dm hm hb0 hb1).mpr hb
  have h2 : (1 - b ^ 2) ^ (m / 2) ≤ (1 - q ^ 2) ^ (m / 2) :=
    Real.rpow_le_rpow (by nlinarith) (by nlinarith) (by positivity)
  constructor
  · nlinarith [mul_lt_mul_of_pos_left h1 hω]
  · nlinarith [mul_le_mul_of_nonneg_left h2 hω.le]

/-- **The step `c_ε ≥ 1`** (`#sheet`). If `ω > 0`, `ε > 0` and `ω ε^m ≤ c ω ε^m` (any real `m`;
`ε^m > 0` since `ε > 0`), then `1 ≤ c`. -/
theorem one_le_of_lower_mass {m ω ε c : ℝ} (hω : 0 < ω) (hε : 0 < ε)
    (h : ω * ε ^ m ≤ c * ω * ε ^ m) : 1 ≤ c := by
  have hp : 0 < ω * ε ^ m := mul_pos hω (Real.rpow_pos_of_pos hε m)
  by_contra hc
  have := mul_lt_mul_of_pos_right (not_le.mp hc) hp
  nlinarith

end RicciFlow.MeasureTheory.SecondSheetThreshold
