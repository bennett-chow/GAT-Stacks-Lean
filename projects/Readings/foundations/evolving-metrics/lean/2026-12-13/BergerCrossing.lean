/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Ordinary flow time on the stretched Berger branch

The book derives the invariant metric equations geometrically. Here the two
coefficient functions solve these equations in the original time, and the
horizontal sectional curvature crosses zero at the identified time.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace RicciFlow.BergerCrossing

/-- A primitive whose derivative is twice the reciprocal of the squared shape ratio. -/
def primitive (z : ℝ) : ℝ := Real.arctan z + z / (1 + z ^ 2)

/-- Ordinary Ricci flow time measured from the initial shape parameter. -/
def elapsed (C z₀ z : ℝ) : ℝ := C / 8 * (primitive z₀ - primitive z)

/-- The unique shape parameter at a time in the image of the ordinary clock. -/
def shapeAt (C z₀ : ℝ) : ℝ → ℝ := Function.invFun (elapsed C z₀)

/-- Squared coefficient in the Hopf fiber direction. -/
def fiberAt (C z₀ t : ℝ) : ℝ := C * shapeAt C z₀ t

/-- Squared metric coefficient in either horizontal direction. -/
def baseAt (C z₀ t : ℝ) : ℝ :=
  C * shapeAt C z₀ t / (1 + shapeAt C z₀ t ^ 2)

/-- The horizontal sectional curvature in the invariant frame. -/
def horizontalAt (C z₀ t : ℝ) : ℝ :=
  (4 - 3 * (1 + shapeAt C z₀ t ^ 2)) / baseAt C z₀ t

private theorem primitive_derivative (z : ℝ) :
    HasStrictDerivAt primitive (2 / (1 + z ^ 2) ^ 2) z := by
  have hi : HasStrictDerivAt (fun u : ℝ => u) 1 z := hasStrictDerivAt_id z
  have hden := (hasStrictDerivAt_const z (1 : ℝ)).add (hi.pow 2)
  have hpos : 0 < 1 + z ^ 2 := by positivity
  convert (Real.hasStrictDerivAt_arctan z).add (hi.div hden hpos.ne') using 1
  · rfl
  · simp only [Pi.add_apply, Pi.pow_apply]
    field_simp [hpos.ne']
    ring

private theorem elapsed_derivative (C z₀ z : ℝ) :
    HasStrictDerivAt (elapsed C z₀) (-C / (4 * (1 + z ^ 2) ^ 2)) z := by
  convert ((hasStrictDerivAt_const z (primitive z₀)).sub (primitive_derivative z)).const_mul
    (C / 8) using 1
  · rfl
  · field_simp
    ring

private theorem elapsed_decreases {C : ℝ} (hC : 0 < C) (z₀ : ℝ) :
    StrictAnti (elapsed C z₀) := by
  apply strictAnti_of_deriv_neg
  intro z
  rw [(elapsed_derivative C z₀ z).hasDerivAt.deriv]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hC) (by positivity)

private theorem shapeAt_elapsed {C : ℝ} (hC : 0 < C) (z₀ z : ℝ) :
    shapeAt C z₀ (elapsed C z₀ z) = z :=
  Function.leftInverse_invFun (elapsed_decreases hC z₀).injective z

private theorem shape_derivative {C : ℝ} (hC : 0 < C) (z₀ z : ℝ) :
    HasDerivAt (shapeAt C z₀) (-4 * (1 + z ^ 2) ^ 2 / C) (elapsed C z₀ z) := by
  let f := elapsed C z₀
  let v := -C / (4 * (1 + z ^ 2) ^ 2)
  have hf : HasStrictDerivAt f v z := elapsed_derivative C z₀ z
  have hv : v ≠ 0 := div_ne_zero (neg_ne_zero.mpr hC.ne') (by positivity)
  have heq : shapeAt C z₀ =ᶠ[𝓝 (f z)] hf.localInverse f v z hv := by
    filter_upwards [hf.eventually_right_inverse hv] with t ht
    calc
      shapeAt C z₀ t = shapeAt C z₀ (f (hf.localInverse f v z hv t)) := congrArg _ ht.symm
      _ = hf.localInverse f v z hv t := shapeAt_elapsed hC _ _
  have h := hf.to_localInverse hv
  convert h.hasDerivAt.congr_of_eventuallyEq heq using 1
  dsimp [v]
  field_simp

/-- Every ordinary time up to extinction corresponds to precisely one
shape parameter in the closed interval from zero to the starting value. -/
theorem existsUnique_shape_at_time {C z₀ t : ℝ} (hC : 0 < C) (hz₀ : 0 ≤ z₀)
    (ht : t ∈ Icc 0 (elapsed C z₀ 0)) :
    ∃! z : ℝ, z ∈ Icc 0 z₀ ∧ elapsed C z₀ z = t := by
  have hcont : Continuous (elapsed C z₀) :=
    continuous_iff_continuousAt.mpr fun z => (elapsed_derivative C z₀ z).hasDerivAt.continuousAt
  have ht' : t ∈ Icc (elapsed C z₀ z₀) (elapsed C z₀ 0) := by simpa [elapsed] using ht
  obtain ⟨z, hz, heq⟩ := intermediate_value_Icc' hz₀ hcont.continuousOn ht'
  exact ⟨z, ⟨hz, heq⟩, fun y hy => (elapsed_decreases hC z₀).injective (hy.2.trans heq.symm)⟩
-- End of existsUnique_shape_at_time

/-- The two explicit coefficients solve the unnormalized Berger Ricci flow
equations at every positive shape on the branch. -/
theorem ordinary_flow_coefficients {C z : ℝ} (hC : 0 < C) (hz : 0 < z) (z₀ : ℝ) :
    let t := elapsed C z₀ z
    let q := fiberAt C z₀ t / baseAt C z₀ t
    HasDerivAt (fiberAt C z₀) (-4 * q ^ 2) t ∧
      HasDerivAt (baseAt C z₀) (-8 + 4 * q) t := by
  dsimp only
  have hv := shape_derivative hC z₀ z
  have hinv := shapeAt_elapsed hC z₀ z
  have hzz : 0 < 1 + z ^ 2 := by positivity
  have hq : fiberAt C z₀ (elapsed C z₀ z) / baseAt C z₀ (elapsed C z₀ z) =
      1 + z ^ 2 := by
    rw [fiberAt, baseAt, hinv]
    field_simp
  rw [hq]
  constructor
  · convert hv.const_mul C using 1
    · rfl
    · field_simp [hC.ne']
  · have hf := hv.const_mul C
    have hb := (hasDerivAt_const (elapsed C z₀ z) (1 : ℝ)).add (hv.pow 2)
    have hden : 1 + shapeAt C z₀ (elapsed C z₀ z) ^ 2 ≠ 0 := by positivity
    convert hf.div hb hden using 1
    · rfl
    · simp only [Pi.add_apply, Pi.pow_apply, hinv]
      field_simp [hC.ne', hzz.ne']
      ring
-- End of ordinary_flow_coefficients

/-- Initial parameter for the sphere with squared coefficients 3/2 and 1. -/
def initialShape : ℝ := Real.sqrt (1 / 2 : ℝ)

/-- Parameter of the first flat horizontal plane. -/
def flatShape : ℝ := Real.sqrt (1 / 3 : ℝ)

/-- Scale fixed by the initial fiber coefficient. -/
def initialScale : ℝ := 3 * initialShape

/-- The original Ricci flow time at which the horizontal plane is flat. -/
def crossingTime : ℝ := elapsed initialScale initialShape flatShape

private theorem horizontal_derivative_at_flat {C z : ℝ} (hC : 0 < C)
    (hz : 0 < z) (hflat : z ^ 2 = 1 / 3) (z₀ : ℝ) :
    HasDerivAt (horizontalAt C z₀) (24 * (1 + z ^ 2) ^ 3 / C ^ 2) (elapsed C z₀ z) := by
  let t := elapsed C z₀ z
  have hinv : shapeAt C z₀ t = z := shapeAt_elapsed hC _ _
  have hv := shape_derivative hC z₀ z
  have hb := (ordinary_flow_coefficients hC hz z₀).2
  have hbval : baseAt C z₀ t = C * z / (1 + z ^ 2) := by rw [baseAt, hinv]
  have hbpos : 0 < baseAt C z₀ t := by rw [hbval]; positivity
  have hnum : HasDerivAt (fun s => 4 - 3 * (1 + shapeAt C z₀ s ^ 2))
      (-6 * z * (-4 * (1 + z ^ 2) ^ 2 / C)) t := by
    have hq := (hasDerivAt_const t (1 : ℝ)).add (hv.pow 2)
    convert (hasDerivAt_const t (4 : ℝ)).sub (hq.const_mul 3) using 1
    change _ = 0 - 3 * (0 + 2 * shapeAt C z₀ t ^ (2 - 1) * _)
    rw [hinv]
    ring
  have hzero : 4 - 3 * (1 + shapeAt C z₀ t ^ 2) = 0 := by rw [hinv, hflat]; norm_num
  convert hnum.div hb hbpos.ne' using 1
  · rfl
  · rw [hzero, zero_mul, sub_zero, hbval]
    field_simp [hC.ne', hz.ne']
    ring

/-- The first flat slice comes strictly before extinction; its actual horizontal
sectional curvature has derivative 1024/81 per unit of ordinary Ricci flow time. -/
theorem flat_slice_crossing :
    0 < crossingTime ∧ crossingTime < elapsed initialScale initialShape 0 ∧
      horizontalAt initialScale initialShape crossingTime = 0 ∧
      HasDerivAt (horizontalAt initialScale initialShape) (1024 / 81) crossingTime := by
  have hs : 0 < initialShape := Real.sqrt_pos.2 (by norm_num)
  have hf : 0 < flatShape := Real.sqrt_pos.2 (by norm_num)
  have hfs : flatShape < initialShape := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hC : 0 < initialScale := mul_pos (by norm_num) hs
  have hflat : flatShape ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
  have hsquare : initialShape ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hscale : initialScale ^ 2 = 9 / 2 := by
    rw [initialScale, mul_pow, hsquare]
    norm_num
  have hd := elapsed_decreases hC initialShape
  refine ⟨?_, hd hf, ?_, ?_⟩
  · simpa [crossingTime, elapsed] using hd hfs
  · rw [horizontalAt, crossingTime, shapeAt_elapsed hC, hflat]
    norm_num
  · unfold crossingTime
    convert horizontal_derivative_at_flat hC hf hflat initialShape using 1
    rw [hflat, hscale]
    norm_num
-- End of flat_slice_crossing

/-- Throughout the smooth lifetime, the horizontal plane is flat at exactly the
identified crossing time and has positive curvature exactly after that time. -/
theorem horizontal_crossing_signs {t : ℝ} (ht : 0 ≤ t)
    (hT : t < elapsed initialScale initialShape 0) :
    (horizontalAt initialScale initialShape t = 0 ↔ t = crossingTime) ∧
      (0 < horizontalAt initialScale initialShape t ↔ crossingTime < t) := by
  have hs : 0 < initialShape := Real.sqrt_pos.2 (by norm_num)
  have hf : 0 < flatShape := Real.sqrt_pos.2 (by norm_num)
  have hflat : flatShape ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
  have hC : 0 < initialScale := mul_pos (by norm_num) hs
  obtain ⟨z, ⟨hz, rfl⟩, _⟩ := existsUnique_shape_at_time hC hs.le ⟨ht, hT.le⟩
  have hzp : 0 < z := by
    refine lt_of_le_of_ne hz.1 fun h => ?_
    exact hT.ne (by rw [← h])
  have hb : 0 < baseAt initialScale initialShape (elapsed initialScale initialShape z) := by
    rw [baseAt, shapeAt_elapsed hC]
    positivity
  have hd := elapsed_decreases hC initialShape
  rw [horizontalAt, shapeAt_elapsed hC, crossingTime,
    div_eq_zero_iff, or_iff_left hb.ne', div_pos_iff_of_pos_right hb,
    hd.injective.eq_iff, hd.lt_iff_gt]
  constructor
  · constructor
    · intro heq
      apply le_antisymm
      · by_contra! h
        have := (sq_lt_sq₀ hf.le hzp.le).2 h
        linarith
      · by_contra! h
        have := (sq_lt_sq₀ hzp.le hf.le).2 h
        linarith
    · rintro rfl
      rw [hflat]
      norm_num
  · rw [← sq_lt_sq₀ hzp.le hf.le, hflat]
    constructor <;> intro h <;> linarith
-- End of horizontal_crossing_signs

/-- In the stretched branch the sharp pinching threshold and the sign change
of horizontal sectional curvature detect the same slice. -/
theorem pinching_gap_factorization {q : ℝ} (hq : q < 4) :
    1 / 24 - 8 * (q - 1) ^ 2 / (3 * (4 - q) ^ 2) =
      (4 - 3 * q) * (7 * q - 4) / (8 * (4 - q) ^ 2) := by
  field_simp [(sub_pos.mpr hq).ne']
  ring
-- End of pinching_gap_factorization

end RicciFlow.BergerCrossing
