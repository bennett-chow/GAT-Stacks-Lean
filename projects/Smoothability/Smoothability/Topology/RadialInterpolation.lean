/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! # Scalar interpolation for Kister's original radial seed

The original radii are interpolated linearly on every interval `[n,n+1]`.
The definition uses locally finite continuous ramps, so continuity at every
integer endpoint is proved without treating a floor function as continuous.
The radii need not be unbounded; bounded strictly increasing radii remain
valid inputs. Joint continuity permits each radius to vary continuously with
an arbitrary original parameter.

Reference: J. M. Kister, *Microbundles are Fibre Bundles*, Annals of Mathematics
(2) 80 (1964), Proposition 4, printed pp.193--194.
Primary: `work/ks-references/Kister1964Microbundles.pdf`,
https://www.maths.gla.ac.uk/~mpowell/Kister%201964.pdf.
This bounded module constructs the genuine scalar seed. It does not yet
assert the vector radial map is an open embedding or a Kister deformation.
-/

public section
noncomputable section

open Set Topology Filter
open scoped BigOperators

namespace Smoothability.RadialInterpolation

/-- The original unit-length ramp, constant outside its integer interval. -/
@[expose] def ramp (n : ℕ) (s : ℝ) : ℝ := max 0 (min 1 (s - n))

theorem continuous_ramp (n : ℕ) : Continuous (ramp n) :=
  continuous_const.max (continuous_const.min (continuous_id.sub continuous_const))

theorem monotone_ramp (n : ℕ) : Monotone (ramp n) := by
  intro s t hst
  exact max_le_max le_rfl (min_le_min le_rfl (sub_le_sub_right hst _))

theorem ramp_eq_zero_of_le (n : ℕ) (s : ℝ) (hs : s ≤ (n : ℝ)) : ramp n s = 0 := by
  exact max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr hs))

theorem ramp_eq_one_of_le (n : ℕ) (s : ℝ) (hs : (n : ℝ) + 1 ≤ s) : ramp n s = 1 := by
  have h : (1 : ℝ) ≤ s - n := by linarith
  simp only [ramp, min_eq_left h, max_eq_right zero_le_one]

theorem ramp_eq_sub_of_mem (n : ℕ) (s : ℝ)
    (hs : s ∈ Icc (n : ℝ) ((n : ℝ) + 1)) : ramp n s = s - n := by
  have hlow : 0 ≤ s - n := sub_nonneg.mpr hs.1
  have hhigh : s - n ≤ 1 := by linarith [hs.2]
  simp only [ramp, min_eq_right hhigh, max_eq_right hlow]

/-- The actual linear interpolation, written as an everywhere locally finite sum. -/
@[expose] def scalar (r : ℕ → ℝ) (s : ℝ) : ℝ :=
  r 0 + ∑' n : ℕ, (r (n + 1) - r n) * ramp n s

/-- On a bounded scalar interval only this original finite prefix contributes. -/
theorem scalar_eq_sum (r : ℕ → ℝ) (N : ℕ) (s : ℝ) (hs : s ≤ (N : ℝ)) :
    scalar r s = r 0 + ∑ n ∈ Finset.range N, (r (n + 1) - r n) * ramp n s := by
  unfold scalar
  congr 1
  apply tsum_eq_sum
  intro n hn
  have hNn : N ≤ n := Nat.le_of_not_gt (by simpa only [Finset.mem_range] using hn)
  rw [ramp_eq_zero_of_le n s (hs.trans (by exact_mod_cast hNn)), mul_zero]

/-- Exact affine formula on every original closed unit interval, including both endpoints. -/
theorem scalar_eq_affine (r : ℕ → ℝ) (N : ℕ) (s : ℝ)
    (hs : s ∈ Icc (N : ℝ) ((N : ℝ) + 1)) :
    scalar r s = r N + (s - N) * (r (N + 1) - r N) := by
  rw [scalar_eq_sum r (N + 1) s (by simpa only [Nat.cast_add, Nat.cast_one] using hs.2),
    Finset.sum_range_succ]
  have hprefix :
      ∑ n ∈ Finset.range N, (r (n + 1) - r n) * ramp n s = r N - r 0 := by
    calc
      _ = ∑ n ∈ Finset.range N, (r (n + 1) - r n) := by
        apply Finset.sum_congr rfl
        intro n hn
        have hnN : n + 1 ≤ N := Nat.succ_le_of_lt (Finset.mem_range.mp hn)
        have hns : (n : ℝ) + 1 ≤ s :=
          (by exact_mod_cast hnN : (n : ℝ) + 1 ≤ N).trans hs.1
        rw [ramp_eq_one_of_le n s hns, mul_one]
      _ = r N - r 0 := Finset.sum_range_sub r N
  rw [hprefix, ramp_eq_sub_of_mem N s hs]
  ring

/-- The seed takes every original integer radius exactly to its prescribed radius. -/
theorem scalar_nat (r : ℕ → ℝ) (n : ℕ) : scalar r (n : ℝ) = r n := by
  rw [scalar_eq_affine r n n ⟨le_rfl, (lt_add_one _).le⟩]
  simp only [sub_self, zero_mul, add_zero]

@[simp] theorem scalar_zero (r : ℕ → ℝ) : scalar r 0 = r 0 := by
  simpa only [Nat.cast_zero] using scalar_nat r 0

/-- Joint continuity for any continuously varying original radius sequence.
No monotonicity, positivity, boundedness or compactness premise is needed here. -/
theorem continuous_scalar_family {P : Type*} [TopologicalSpace P]
    (r : ℕ → C(P, ℝ)) : Continuous fun z : P × ℝ => scalar (fun n => r n z.1) z.2 := by
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨N, hN⟩ := exists_nat_gt z.2
  have hc : Continuous fun w : P × ℝ =>
      r 0 w.1 + ∑ n ∈ Finset.range N,
        (r (n + 1) w.1 - r n w.1) * ramp n w.2 :=
    ((r 0).continuous.comp continuous_fst).add
      (continuous_finsetSum (Finset.range N) fun n _ =>
        (((r (n + 1)).continuous.comp continuous_fst).sub
          ((r n).continuous.comp continuous_fst)).mul
          ((continuous_ramp n).comp continuous_snd))
  apply hc.continuousAt.congr
  have hnear : ∀ᶠ w : P × ℝ in 𝓝 z, w.2 < (N : ℝ) :=
    continuous_snd.continuousAt.eventually (isOpen_Iio.mem_nhds hN)
  filter_upwards [hnear] with w hw
  exact (scalar_eq_sum (fun n => r n w.1) N w.2 hw.le).symm

theorem continuous_scalar (r : ℕ → ℝ) : Continuous (scalar r) := by
  have hc := continuous_scalar_family (P := Unit)
    (fun n => ContinuousMap.const Unit (r n))
  have hp : Continuous fun s : ℝ => ((), s) := continuous_const.prodMk continuous_id
  exact hc.comp hp

/-- A monotone original radius sequence yields a monotone scalar interpolation. -/
theorem monotone_scalar (r : ℕ → ℝ) (hr : Monotone r) : Monotone (scalar r) := by
  intro s t hst
  obtain ⟨N, hN⟩ := exists_nat_gt t
  rw [scalar_eq_sum r N s (hst.trans hN.le), scalar_eq_sum r N t hN.le]
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro n _
  exact mul_le_mul_of_nonneg_left (monotone_ramp n hst)
    (sub_nonneg.mpr (hr (Nat.le_succ n)))

/-- On nonnegative original radii, strict growth of the sequence gives strict
growth of the actual interpolation; no divergence to infinity is assumed. -/
theorem strictMonoOn_scalar (r : ℕ → ℝ) (hr : StrictMono r) :
    StrictMonoOn (scalar r) (Ici 0) := by
  intro s hs t _ hst
  let n : ℕ := ⌊s⌋₊
  have hns : (n : ℝ) ≤ s := Nat.floor_le hs
  have hsn : s < (n : ℝ) + 1 := Nat.lt_floor_add_one s
  have hramps : ramp n s = s - n := ramp_eq_sub_of_mem n s ⟨hns, hsn.le⟩
  have hramplt : ramp n s < ramp n t := by
    rw [hramps]
    apply lt_of_lt_of_le ?_ (le_max_right 0 (min 1 (t - n)))
    apply lt_min
    · linarith
    · exact sub_lt_sub_right hst _
  obtain ⟨N, hN⟩ := exists_nat_gt t
  have hnN : n ∈ Finset.range N := by
    apply Finset.mem_range.mpr
    exact_mod_cast hns.trans_lt (hst.trans hN)
  rw [scalar_eq_sum r N s (hst.trans hN).le, scalar_eq_sum r N t hN.le]
  apply add_lt_add_of_le_of_lt le_rfl
  apply Finset.sum_lt_sum
  · intro i _
    exact mul_le_mul_of_nonneg_left (monotone_ramp i hst.le)
      (sub_nonneg.mpr (hr.monotone (Nat.le_succ i)))
  · exact ⟨n, hnN, mul_lt_mul_of_pos_left hramplt (sub_pos.mpr (hr (Nat.lt_succ_self n)))⟩

/-- With the prescribed radius r_0=0, the scalar seed is nonnegative on its
actual nonnegative input domain. -/
theorem scalar_nonneg (r : ℕ → ℝ) (hr : Monotone r) (hzero : r 0 = 0)
    (s : ℝ) (hs : 0 ≤ s) : 0 ≤ scalar r s := by
  have h := monotone_scalar r hr hs
  simpa only [scalar_zero, hzero] using h

theorem scalar_pos (r : ℕ → ℝ) (hr : StrictMono r) (hzero : r 0 = 0)
    (s : ℝ) (hs : 0 < s) : 0 < scalar r s := by
  have h := strictMonoOn_scalar r hr (show (0 : ℝ) ∈ Ici 0 from le_rfl) hs.le hs
  simpa only [scalar_zero, hzero] using h

/-- The entire original radius interval has exactly the prescribed interval
as its image, rather than merely mapping its endpoints correctly. -/
theorem scalar_image_Icc (r : ℕ → ℝ) (hr : Monotone r) (n : ℕ) :
    scalar r '' Icc (0 : ℝ) (n : ℝ) = Icc (r 0) (r n) := by
  simpa only [scalar_zero, scalar_nat] using
    (continuous_scalar r).continuousOn.image_Icc_of_monotoneOn
      (Nat.cast_nonneg n) ((monotone_scalar r hr).monotoneOn _)

/-- For strictly increasing radii, every half-open source radius interval
has exactly the corresponding half-open image. This includes the endpoint
zero and does not require the sequence to be unbounded. -/
theorem scalar_image_Ico (r : ℕ → ℝ) (hr : StrictMono r) (n : ℕ) :
    scalar r '' Ico (0 : ℝ) (n : ℝ) = Ico (r 0) (r n) := by
  have hmono : StrictMonoOn (scalar r) (Icc (0 : ℝ) (n : ℝ)) :=
    (strictMonoOn_scalar r hr).mono (fun _ hx => hx.1)
  simpa only [scalar_zero, scalar_nat] using
    (continuous_scalar r).continuousOn.image_Ico_of_strictMonoOn (Nat.cast_nonneg n) hmono


end Smoothability.RadialInterpolation
