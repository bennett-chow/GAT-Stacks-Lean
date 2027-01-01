/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the incoming scalar trace in the Chow–Lu argument.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Differentiating a radial mollifier in its scale

The sign of the primitive is chosen so that the scale derivative is the
positive sum of the real coordinate second derivatives of the test.
All spatial differentiations are on the full model space, even at y = x.
-/

open Set Metric
open scoped ContDiff RealInnerProductSpace Laplacian

noncomputable section
namespace MMPCheck

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : ℝ → ℝ}

def scalarPrimitive (a : ℝ → ℝ) (s : ℝ) : ℝ := ∫ v in s..1, a v

def scalarRadial (a : ℝ → ℝ) (r : ℝ) (x y : E) : ℝ :=
  a (‖y - x‖ ^ 2 / r ^ 2) / r ^ Module.finrank ℝ E

def scalarRadialTest (a : ℝ → ℝ) (r : ℝ) (x y : E) : ℝ :=
  r / (2 * r ^ Module.finrank ℝ E) * scalarPrimitive a (‖y - x‖ ^ 2 / r ^ 2)

theorem scalarPrimitive_deriv (ha : Continuous a) (s : ℝ) :
    HasDerivAt (scalarPrimitive a) (-a s) s :=
  intervalIntegral.integral_hasDerivAt_left (ha.intervalIntegrable s 1)
    ha.stronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt

theorem scalarRadialTest_smooth (ha : ContDiff ℝ ∞ a) (r : ℝ) (x : E) :
    ContDiff ℝ ∞ (scalarRadialTest a r x) := by
  have hb : ContDiff ℝ ∞ (scalarPrimitive a) := by
    refine contDiff_infty_iff_deriv.mpr
      ⟨fun s => (scalarPrimitive_deriv ha.continuous s).differentiableAt, ?_⟩
    have he : deriv (scalarPrimitive a) = -a :=
      funext fun s => (scalarPrimitive_deriv ha.continuous s).deriv
    rw [he]
    exact ha.neg
  have hc : ContDiff ℝ ∞ (fun y : E => ‖y - x‖ ^ 2 / r ^ 2) :=
    ((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const _
  exact contDiff_const.mul (hb.comp hc)

theorem scalarRadialTest_support (hz : ∀ s : ℝ, 1 ≤ s → a s = 0)
    {r : ℝ} (hr : 0 < r) (x : E) :
    tsupport (scalarRadialTest a r x) ⊆ closedBall x r := by
  refine closure_minimal ?_ isClosed_closedBall
  intro y hy
  by_contra hn
  have hh : r < ‖y - x‖ := by
    simpa only [mem_closedBall, dist_eq_norm, not_le] using hn
  have hle : 1 ≤ ‖y - x‖ ^ 2 / r ^ 2 :=
    (one_le_div (pow_pos hr _)).mpr (pow_le_pow_left₀ hr.le hh.le _)
  have he : scalarPrimitive a (‖y - x‖ ^ 2 / r ^ 2) = 0 := by
    unfold scalarPrimitive
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (by
      intro s hs
      rw [uIcc_of_ge hle] at hs
      exact hz s hs.1)]
    simp
  exact hy (by rw [scalarRadialTest, he, mul_zero])

private theorem radius_line (r : ℝ) (x y v : E) :
    HasDerivAt (fun t : ℝ => ‖y + t • v - x‖ ^ 2 / r ^ 2)
      (2 * ⟪y - x, v⟫ / r ^ 2) 0 := by
  have h : HasDerivAt (fun t : ℝ => y + t • v - x) v 0 := by
    simpa only [one_smul] using
      (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add y).sub_const x
  simpa only [zero_smul, add_zero] using h.norm_sq.div_const (r ^ 2)

private theorem test_line (ha : ContDiff ℝ ∞ a) (r : ℝ) (x y v : E) :
    fderiv ℝ (scalarRadialTest a r x) y v =
      r / (2 * r ^ Module.finrank ℝ E) *
      (-a (‖y - x‖ ^ 2 / r ^ 2) * (2 * ⟪y - x, v⟫ / r ^ 2)) := by
  have h := ((scalarRadialTest_smooth ha r x).differentiable (by simp) y).hasFDerivAt
  apply (h.hasLineDerivAt v).unique
  unfold HasLineDerivAt scalarRadialTest
  exact ((scalarPrimitive_deriv ha.continuous _).comp_of_eq (0 : ℝ)
    (radius_line r x y v) (by simp)).const_mul _

private theorem test_second (ha : ContDiff ℝ ∞ a) (r : ℝ) (x y v : E) (hv : ‖v‖ = 1) :
    iteratedFDeriv ℝ 2 (scalarRadialTest a r x) y ![v, v] =
      r / (2 * r ^ Module.finrank ℝ E) *
      (-2 * a (‖y - x‖ ^ 2 / r ^ 2) / r ^ 2 -
        (4 * deriv a (‖y - x‖ ^ 2 / r ^ 2) / r ^ 4) * ⟪y - x, v⟫ ^ 2) := by
  let P := scalarRadialTest a r x
  have hf : ContDiff ℝ 1 (fderiv ℝ P) :=
    (scalarRadialTest_smooth ha r x).fderiv_right (by simp)
  have hd : HasDerivAt (fun t : ℝ => fderiv ℝ P (y + t • v))
      (fderiv ℝ (fderiv ℝ P) y v) 0 :=
    ((hf.differentiable one_ne_zero y).hasFDerivAt.hasLineDerivAt v)
  have hD := hd.clm_apply (hasDerivAt_const (0 : ℝ) v)
  simp only [map_zero, add_zero] at hD
  simp only [P, test_line ha] at hD
  have hi : HasDerivAt (fun t : ℝ => ⟪y + t • v - x, v⟫) 1 0 := by
    have h : HasDerivAt (fun t : ℝ => y + t • v - x) v 0 := by
      simpa only [one_smul] using
        (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add y).sub_const x
    simpa [real_inner_self_eq_norm_sq, hv] using h.inner ℝ (hasDerivAt_const (0 : ℝ) v)
  have hdA := ((ha.differentiable (by simp) (‖y - x‖ ^ 2 / r ^ 2)).hasDerivAt.comp_of_eq
    (0 : ℝ) (radius_line r x y v) (by simp)).neg
  have hdP := (hdA.mul ((hi.const_mul 2).div_const (r ^ 2))).const_mul
    (r / (2 * r ^ Module.finrank ℝ E))
  rw [iteratedFDeriv_two_apply]
  change fderiv ℝ (fderiv ℝ (scalarRadialTest a r x)) y v v = _
  rw [hD.unique hdP]
  simp only [zero_smul, add_zero, Pi.neg_apply, Function.comp_apply]
  ring

variable [FiniteDimensional ℝ E]

/-- The Laplacian of the compact test in the integration variable y.
The factor m comes from the real dimension of the chart. -/
theorem scalarRadialTest_laplacian (ha : ContDiff ℝ ∞ a)
    {r : ℝ} (hr : 0 < r) (x y : E) :
    Δ (scalarRadialTest a r x) y =
      -((Module.finrank ℝ E : ℝ) * a (‖y - x‖ ^ 2 / r ^ 2) +
        2 * (‖y - x‖ ^ 2 / r ^ 2) * deriv a (‖y - x‖ ^ 2 / r ^ 2)) /
        (r ^ Module.finrank ℝ E * r) := by
  let e := stdOrthonormalBasis ℝ E
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
  have h (i : Fin (Module.finrank ℝ E)) := test_second ha r x y (e i) (e.norm_eq_one i)
  simp only [h]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
    e.sum_sq_inner_left, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- The test primitive has the sign which gives ∂ᵣρᵣ = ΔPᵣ. -/
theorem scalarRadial_hasDerivAt (ha : ContDiff ℝ ∞ a)
    {r : ℝ} (hr : 0 < r) (x y : E) :
    HasDerivAt (fun s => scalarRadial a s x y) (Δ (scalarRadialTest a r x) y) r := by
  have hp (n : ℕ) : HasDerivAt (fun s : ℝ => s ^ n) (n * r ^ n / r) r := by
    have he : (n : ℝ) * r ^ n / r = n * r ^ (n - 1) := by
      rcases eq_or_ne n 0 with h | h
      · simp [h]
      rw [div_eq_iff hr.ne', mul_assoc, pow_sub_one_mul h]
    rw [he]
    exact hasDerivAt_pow _ _
  have hq := (hasDerivAt_const r (‖y - x‖ ^ 2)).fun_div (hp 2) (pow_ne_zero _ hr.ne')
  have h := ((ha.differentiable (by simp) (‖y - x‖ ^ 2 / r ^ 2)).hasDerivAt.comp r hq).fun_div
    (hp (Module.finrank ℝ E)) (pow_ne_zero _ hr.ne')
  rw [scalarRadialTest_laplacian ha hr]
  convert h using 1
  · rfl
  simp only [Function.comp_apply, Nat.cast_ofNat]
  field_simp
  ring

end MMPCheck
end
