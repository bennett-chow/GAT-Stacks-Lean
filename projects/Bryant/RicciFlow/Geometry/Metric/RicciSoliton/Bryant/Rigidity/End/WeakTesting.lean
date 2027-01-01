/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.Interpolation
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # From exponential weak error to exponential pointwise error

A unit-mass nonnegative test is translated to an exterior point and dilated by an
exponentially small radius. Polynomial control of just the first derivative bounds
the error in replacing the test average by the center value.
-/

noncomputable section
open Filter Set Metric MeasureTheory
open scoped Topology ContDiff

namespace BryantBlueprint

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The normalized average is written on the fixed unit ball before change of variables. -/
def localTestAverage [MeasurableSpace E] (μ : Measure E) (φ u : E → ℝ) (x : E) (r : ℝ) : ℝ :=
  ∫ z in closedBall 0 1, φ z * u (x + r • z) ∂μ

/-- Error of a nonnegative normalized test, using only a Lipschitz bound on the
function in the ball being tested. -/
theorem abs_localTestAverage_sub_le [MeasurableSpace E] [OpensMeasurableSpace E]
    (μ : Measure E) (φ u : E → ℝ)
    (x : E) {r K : ℝ} (hr : 0 < r) (hK : 0 ≤ K)
    (hφ : IntegrableOn φ (closedBall 0 1) μ) (hφ₀ : ∀ z, 0 ≤ φ z)
    (hφ₁ : ∫ z in closedBall 0 1, φ z ∂μ = 1)
    (htest : IntegrableOn (fun z => φ z * u (x + r • z)) (closedBall 0 1) μ)
    (hd : ∀ y ∈ closedBall x r, DifferentiableAt ℝ u y)
    (hdu : ∀ y ∈ closedBall x r, ‖fderiv ℝ u y‖ ≤ K) :
    |localTestAverage μ φ u x r - u x| ≤ K * r := by
  have hmod z (hz : z ∈ closedBall (0 : E) 1) : |u (x + r • z) - u x| ≤ K * r := by
    have hz' : ‖z‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hz
    have hnorm : ‖x + r • z - x‖ ≤ r := by
      simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      simpa using mul_le_mul_of_nonneg_left hz' hr.le
    have hy : x + r • z ∈ closedBall x r := by simpa [mem_closedBall, dist_eq_norm] using hnorm
    exact ((convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le hd hdu
      (mem_closedBall_self hr.le) hy).trans (mul_le_mul_of_nonneg_left hnorm hK)
  have hconst : ∫ z in closedBall 0 1, φ z * u x ∂μ = u x := by
    rw [integral_mul_const, hφ₁, one_mul]
  have heq : localTestAverage μ φ u x r - u x =
      ∫ z in closedBall 0 1, φ z * u (x + r • z) - φ z * u x ∂μ := by
    rw [integral_sub htest (hφ.mul_const _) , hconst, localTestAverage]
  rw [heq]
  have hB := norm_integral_le_of_norm_le
    (f := fun z => φ z * u (x + r • z) - φ z * u x) (hφ.mul_const (K * r))
    (ae_restrict_of_forall_mem measurableSet_closedBall fun z hz => by
      rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ₀ z)]
      exact mul_le_mul_of_nonneg_left (hmod z hz) (hφ₀ z))
  simpa only [Real.norm_eq_abs, integral_mul_const, hφ₁, one_mul] using hB

/-- A finite-order distributional test estimate. An order loss `r⁻ᴺ` is allowed
when testing with a test function concentrated at radius `r`. -/
def WeakTestDecay [MeasurableSpace E] (μ : Measure E) (φ height u : E → ℝ) : Prop :=
  ∃ C > 0, ∃ b > 0, ∃ S : ℝ, ∃ N : ℕ, ∀ x, S < height x → ∀ r : ℝ, 0 < r → r ≤ 1 →
    |localTestAverage μ φ u x r| ≤ C * Real.exp (-b * height x) / r ^ N

/-- Weak exponential decay plus a first-derivative bound implies order-zero exponential
decay. Higher derivative bounds are needed only for the subsequent jet interpolation. -/
theorem tailExp_of_weakTestDecay [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ] (φ height u : E → ℝ)
    (hφ : Continuous φ) (hφ₀ : ∀ z, 0 ≤ φ z)
    (hφ₁ : ∫ z in closedBall 0 1, φ z ∂μ = 1)
    (hl : LipschitzWith 1 height) {S₀ : ℝ}
    (hd : ∀ x, S₀ < height x → DifferentiableAt ℝ u x)
    {m : ℕ} {S₁ : ℝ} (hpoly : ∀ x, S₁ < height x → ‖fderiv ℝ u x‖ ≤ height x ^ m)
    (hweak : WeakTestDecay μ φ height u) : TailExp height u := by
  obtain ⟨C, hC, b, hb, S₂, N, hw⟩ := hweak
  let a := b / (2 * (N + 1 : ℝ))
  have ha : 0 < a := by dsimp [a]; positivity
  have hpolyExp := (isLittleO_pow_exp_pos_mul_atTop m (half_pos ha)).bound
    (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨T, hT⟩ := eventually_atTop.mp hpolyExp
  let S := max (max S₀ S₁) (max S₂ (max 0 T)) + 1
  refine ⟨C + Real.exp (a / 2), by positivity, a / 2, half_pos ha, S, ?_⟩
  intro x hx
  have hbig : max (max S₀ S₁) (max S₂ (max 0 T)) + 1 < height x := hx
  have h₀ : S₀ + 1 < height x := by
    linarith only [hbig, le_max_left S₀ S₁, le_max_left (max S₀ S₁) (max S₂ (max 0 T))]
  have h₁ : S₁ + 1 < height x := by
    linarith only [hbig, le_max_right S₀ S₁, le_max_left (max S₀ S₁) (max S₂ (max 0 T))]
  have h₂ : S₂ < height x := by
    linarith only [hbig, le_max_left S₂ (max 0 T), le_max_right (max S₀ S₁) (max S₂ (max 0 T))]
  have hP : max 0 T + 1 < height x := by
    linarith only [hbig, le_max_right S₂ (max 0 T), le_max_right (max S₀ S₁) (max S₂ (max 0 T))]
  have hpos : 0 ≤ height x := by linarith [le_max_left (0 : ℝ) T]
  let r := Real.exp (-a * height x)
  have hr : 0 < r := Real.exp_pos _
  have hr₁ : r ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) hpos)
  have hybound {y} (hy : y ∈ closedBall x r) :
      height x - 1 ≤ height y ∧ height y ≤ height x + 1 := by
    have hy' := hl.dist_le_mul y x
    rw [Real.dist_eq] at hy'
    have h := abs_le.mp (hy'.trans (by simpa using (mem_closedBall.mp hy).trans hr₁))
    exact ⟨by linarith, by linarith⟩
  let K := Real.exp (a / 2 * (height x + 1))
  have hd' y (hy : y ∈ closedBall x r) : DifferentiableAt ℝ u y :=
    hd y (by linarith [(hybound hy).1])
  have hdu y (hy : y ∈ closedBall x r) : ‖fderiv ℝ u y‖ ≤ K := by
    apply (hpoly y (by linarith [(hybound hy).1])).trans
    have ht : T ≤ height y := by linarith [(hybound hy).1, le_max_right (0 : ℝ) T]
    have hn : 0 ≤ height y := by linarith [(hybound hy).1, le_max_left (0 : ℝ) T]
    have he := hT (height y) ht
    simp only [Real.norm_of_nonneg (pow_nonneg hn _), Real.norm_of_nonneg (Real.exp_pos _).le,
      one_mul] at he
    exact he.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hybound hy).2 (half_pos ha).le))
  have hcomp : ContinuousOn (fun z => u (x + r • z)) (closedBall 0 1) := by
    intro z hz
    have hz' : ‖z‖ ≤ 1 := by simpa [mem_closedBall] using hz
    have ht : x + r • z ∈ closedBall x r := by
      simp only [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_pos hr]
      simpa using mul_le_mul_of_nonneg_left hz' hr.le
    have hv : Continuous (fun z : E => x + r • z) := continuous_const.add
      (continuous_const.smul continuous_id)
    change ContinuousWithinAt (u ∘ fun z : E => x + r • z) _ z
    exact (hd' _ ht).continuousAt.comp_continuousWithinAt (f := fun z : E => x + r • z)
      hv.continuousWithinAt
  have hi := (hφ.continuousOn.mul hcomp).integrableOn_compact (μ := μ) (isCompact_closedBall _ _)
  have hav := abs_localTestAverage_sub_le μ φ u x hr (Real.exp_pos _).le
    (hφ.continuousOn.integrableOn_compact (isCompact_closedBall _ _)) hφ₀ hφ₁ hi hd' hdu
  have hw' := hw x h₂ r hr hr₁
  have hp : Real.exp (-b * height x) / r ^ N ≤ Real.exp (-(a / 2) * height x) := by
    dsimp only [r]
    rw [← Real.exp_nat_mul, ← Real.exp_sub, Real.exp_le_exp]
    have hba : a * (2 * (N + 1 : ℝ)) = b := by
      dsimp [a]
      field_simp
    nlinarith only [mul_nonneg (show 0 ≤ (N : ℝ) from Nat.cast_nonneg _)
      (mul_nonneg ha.le hpos), congrArg (· * height x) hba, mul_nonneg ha.le hpos]
  have hKr : K * r = Real.exp (a / 2) * Real.exp (-(a / 2) * height x) := by
    dsimp [K, r]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [mul_div_assoc] at hw'
  change |u x| ≤ _
  calc
    |u x| ≤ |localTestAverage μ φ u x r| + |localTestAverage μ φ u x r - u x| := by
      have h := abs_sub_le (u x) (localTestAverage μ φ u x r) 0
      simpa only [sub_zero, add_comm, abs_sub_comm (u x)] using h
    _ ≤ C * Real.exp (-(a / 2) * height x) +
      Real.exp (a / 2) * Real.exp (-(a / 2) * height x) := by
      rw [← hKr]
      exact add_le_add (hw'.trans (mul_le_mul_of_nonneg_left hp hC.le)) hav
    _ = _ := by ring

end BryantBlueprint
