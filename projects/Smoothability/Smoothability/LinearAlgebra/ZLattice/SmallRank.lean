/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.MeasureTheory.Group.GeometryOfNumbers
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic

/-!
# A short vector in a real lattice of rank at most four

The metric here is an arbitrary Euclidean metric on the ambient real space.
This geometry-of-numbers statement does not assume an integral inner product;
it can therefore be applied to a real majorant of an indefinite integral form.
-/

public section

open Module MeasureTheory Metric

namespace ZLattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem volume_closedBall_seven_fifths_gt (hd : 0 < finrank ℝ E)
    (h4 : finrank ℝ E ≤ 4) :
    ENNReal.ofReal (2 ^ finrank ℝ E : ℝ) < volume (closedBall (0 : E) (7 / 5 : ℝ)) := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos hd
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hn : finrank ℝ E = 1 ∨ finrank ℝ E = 2 ∨ finrank ℝ E = 3 ∨ finrank ℝ E = 4 := by omega
  rcases hn with hn | hn | hn | hn
  · rw [InnerProductSpace.volume_closedBall_of_dim_odd (k := 0) (by omega)]
    norm_num [hn]
    have h : ENNReal.ofReal 2 < ENNReal.ofReal (7 / 5) * ENNReal.ofReal 2 := by
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 7 / 5)]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)).mpr (by norm_num)
    simpa only [ENNReal.ofReal_ofNat] using h
  · rw [InnerProductSpace.volume_closedBall_of_dim_even (k := 1) (by omega)]
    norm_num only [hn, Nat.factorial, Nat.cast_one, div_one, pow_one]
    rw [← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 7 / 5),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_lt_ofReal_iff'.mpr
    constructor <;> nlinarith
  · rw [InnerProductSpace.volume_closedBall_of_dim_odd (k := 1) (by omega)]
    norm_num only [hn, pow_one, Nat.cast_ofNat, Nat.doubleFactorial]
    rw [← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 7 / 5),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_lt_ofReal_iff'.mpr
    constructor <;> nlinarith
  · rw [InnerProductSpace.volume_closedBall_of_dim_even (k := 2) (by omega)]
    norm_num only [hn, Nat.factorial, Nat.cast_ofNat]
    rw [← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 7 / 5),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_lt_ofReal_iff'.mpr
    constructor <;> nlinarith [sq_nonneg (Real.pi - 3)]

/-- Every covolume-one Euclidean lattice of rank one through four has a nonzero vector
of squared norm strictly less than two. No integrality of the inner product is required. -/
theorem exists_ne_zero_sq_norm_lt_two (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (hd : 0 < finrank ℝ E) (h4 : finrank ℝ E ≤ 4)
    (hcov : covolume L = 1) :
    ∃ x : L, x ≠ 0 ∧ ‖(x : E)‖ ^ 2 < 2 := by
  let b := Free.chooseBasis ℤ L
  have hfund := isAddFundamentalDomain b volume
  have : Countable L.toAddSubgroup := (inferInstance : Countable L)
  have hvol : volume (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)) *
      2 ^ finrank ℝ E < volume (closedBall (0 : E) (7 / 5 : ℝ)) := by
    rw [← ofReal_measureReal (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne,
      ← covolume_eq_measure_fundamentalDomain L volume hfund, hcov, ENNReal.ofReal_one,
      one_mul]
    simpa only [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat] using
      volume_closedBall_seven_fifths_gt hd h4
  obtain ⟨x, hx, hxb⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (L := L.toAddSubgroup) hfund
    (fun x hx => by simpa only [mem_closedBall_zero_iff, norm_neg] using hx)
    (convex_closedBall (0 : E) (7 / 5 : ℝ)) hvol
  refine ⟨⟨x, x.property⟩, ?_, ?_⟩
  · intro h
    apply hx
    exact Subtype.ext (congrArg Subtype.val h)
  · have hnorm : ‖(x : E)‖ ≤ 7 / 5 := mem_closedBall_zero_iff.mp hxb
    nlinarith [norm_nonneg (x : E)]

end ZLattice
