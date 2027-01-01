/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.ExponentialIntegrability
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Weighted square integrability gives exponentially small exterior mass

This section uses only the integrability part of Law's kernel estimate. The positive
exponential weight can be reduced to obtain an ordinary integrable absolute value
and uniform bounds when testing against bounded functions supported in the tail.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace BryantBlueprint

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Young's inequality trades weighted square integrability for weighted absolute
integrability. Finite `∫ exp(-f/2)` suffices on a polynomial-growth end. -/
theorem weighted_abs_integrable_of_weighted_sq {u f : X → ℝ}
    (huf : AEStronglyMeasurable (fun x => Real.exp (f x / 4) * |u x|) μ)
    (hu : Integrable (fun x => Real.exp (f x) * (u x) ^ 2) μ)
    (hf : Integrable (fun x => Real.exp (-(f x / 2))) μ) :
    Integrable (fun x => Real.exp (f x / 4) * |u x|) μ := by
  apply (hu.add hf).mono' huf
  filter_upwards with x
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))]
  change Real.exp (f x / 4) * |u x| ≤ Real.exp (f x) * (u x) ^ 2 + Real.exp (-(f x / 2))
  let a := Real.exp (f x / 2) * |u x|
  let b := Real.exp (-(f x / 4))
  have ha : a ^ 2 = Real.exp (f x) * (u x) ^ 2 := by
    dsimp [a]
    rw [mul_pow, sq_abs, ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  have hb : b ^ 2 = Real.exp (-(f x / 2)) := by
    dsimp [b]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hab : a * b = Real.exp (f x / 4) * |u x| := by
    dsimp [a, b]
    rw [mul_right_comm, ← Real.exp_add]
    congr 2
    ring
  rw [← ha, ← hb, ← hab]
  nlinarith only [sq_nonneg (a - b), sq_nonneg a, sq_nonneg b]

/-- Finite exponentially weighted mass bounds any scalar/vector-valued tail test in
terms of its pointwise comparison constant and the lower bound for the potential. -/
theorem norm_integral_le_exp_tail {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f H : X → ℝ} {b A S : ℝ} (hb : 0 ≤ b) (hA : 0 ≤ A) (hH : ∀ x, 0 ≤ H x)
    (hw : Integrable (fun x => Real.exp (b * f x) * H x) μ) {s : Set X}
    (hs : ∀ x ∈ s, S ≤ f x) {u : X → V} (hu : IntegrableOn u s μ)
    (hbound : ∀ x ∈ s, ‖u x‖ ≤ A * H x) (hm : MeasurableSet s) :
    ‖∫ x in s, u x ∂μ‖ ≤ (A * Real.exp (-b * S)) *
      ∫ x, Real.exp (b * f x) * H x ∂μ := by
  let K := A * Real.exp (-b * S)
  have hK : 0 ≤ K := mul_nonneg hA (Real.exp_pos _).le
  have hp : ∀ x ∈ s, ‖u x‖ ≤ K * (Real.exp (b * f x) * H x) := by
    intro x hx
    refine (hbound x hx).trans ?_
    dsimp only [K]
    rw [mul_assoc A, ← mul_assoc (Real.exp _), ← Real.exp_add]
    have hle : 1 ≤ Real.exp (-b * S + b * f x) := Real.one_le_exp_iff.mpr
      (by nlinarith only [mul_le_mul_of_nonneg_left (hs x hx) hb])
    apply mul_le_mul_of_nonneg_left _ hA
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hle (hH x)
  calc
    ‖∫ x in s, u x ∂μ‖ ≤ ∫ x in s, ‖u x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in s, K * (Real.exp (b * f x) * H x) ∂μ :=
      setIntegral_mono_on hu.norm (hw.const_mul K).integrableOn hm hp
    _ = K * ∫ x in s, Real.exp (b * f x) * H x ∂μ := integral_const_mul _ _
    _ ≤ K * ∫ x, Real.exp (b * f x) * H x ∂μ := mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hw (Eventually.of_forall fun x => mul_nonneg (Real.exp_pos _).le
        (hH x))) hK

end BryantBlueprint
