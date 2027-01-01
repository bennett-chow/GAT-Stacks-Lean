/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClock

/-! # Logarithmic penalty on a positive proper time interval -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- The clock power n may be chosen for the determinant estimate. -/
def nativeDiscLogWeight {E : Type*} (u : ℝ → E → ℝ) (K n A : ℝ) (s : ℝ) (y : E) : ℝ :=
  Real.log K - n * Real.log s + A * (u s y + Real.log (u s y))

/-- The spatial loss controls exactly the square of the same
complex row used for the moving-vector test. -/
def nativeDiscWeightContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (u : ℝ → E → ℝ) (K n A t du : ℝ) (x : E),
    0 < t → 0 < A → 1 ≤ u t x → ContDiffAt ℝ 2 (u t) x →
    HasDerivAt (fun s => u s x) du t →
    let l := nativeDiscLogWeight u K n A
    let c := A * (1 + (u t x)⁻¹)
    A ≤ c ∧ c ≤ 2 * A ∧ ContDiffAt ℝ 2 (l t) x ∧
    HasDerivAt (fun s => l s x) (c * du - n / t) t ∧
    ∀ w, let q := c * nativeDiscLevi (u t) x w - nativeDiscLevi (l t) x w
         0 ≤ q ∧ 2 * ‖nativeDiscRow (l t) x w‖ ^ 2 = A * (u t x + 1) ^ 2 * q

open private RayJet ray_jet ray_const row_components from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPenalty
open private RayJet.times RayJet.plus RayJet.second from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPenalty

private theorem log_jet {f : ℝ → ℝ} {a b c : ℝ} (h : RayJet f a b c) (ha : 0 < a) :
    RayJet (fun t => Real.log (f t)) (Real.log a) (b / a)
      ((c * a - b * b) / a ^ 2) := by
  obtain ⟨rfl, p, rfl, hp, hp'⟩ := h
  refine ⟨rfl, fun t => p t / f t, rfl, ?_, hp'.div hp.self_of_nhds ha.ne'⟩
  filter_upwards [hp, hp.self_of_nhds.continuousAt.eventually_ne ha.ne'] with s hs h
  exact hs.log h

private theorem first_jet {f : ℝ → ℝ} {a b c d e g : ℝ}
    (h : RayJet f a b c) (k : RayJet f d e g) : b = e := by
  obtain ⟨_, p, rfl, hp, _⟩ := h
  obtain ⟨_, q, rfl, hq, _⟩ := k
  exact hp.self_of_nhds.unique hq.self_of_nhds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem log_ray (u : E → ℝ) (x w : E) (a A : ℝ) (hu : ContDiffAt ℝ 2 u x)
    (hx : 0 < u x) :
    let f := fun y => a + A * (u y + Real.log (u y))
    let c := A * (1 + (u x)⁻¹)
    fderiv ℝ f x w = c * fderiv ℝ u x w ∧
    fderiv ℝ (fderiv ℝ f) x w w = c * fderiv ℝ (fderiv ℝ u) x w w -
      A * (fderiv ℝ u x w) ^ 2 / (u x) ^ 2 := by
  intro f c
  have hf : ContDiffAt ℝ 2 f x :=
    contDiffAt_const.add (contDiffAt_const.mul (hu.add (hu.log hx.ne')))
  have h := ray_jet u x w hu
  have k := RayJet.plus (ray_const a) (RayJet.times (ray_const A) (RayJet.plus h (log_jet h hx)))
  have j := ray_jet f x w hf
  constructor
  · refine (first_jet j k).trans ?_
    unfold c
    ring
  · refine (RayJet.second j k).trans ?_
    unfold c
    field_simp
    ring

private theorem weight_space (u : E → ℝ) (x w : E) (a A : ℝ) (hu : ContDiffAt ℝ 2 u x)
    (hx : 0 < u x) (ha : 0 < A) :
    let f := fun y => a + A * (u y + Real.log (u y))
    let q := A * (1 + (u x)⁻¹) * nativeDiscLevi u x w - nativeDiscLevi f x w
    0 ≤ q ∧ 2 * ‖nativeDiscRow f x w‖ ^ 2 = A * (u x + 1) ^ 2 * q := by
  intro f q
  let c := A * (1 + (u x)⁻¹)
  let D := fderiv ℝ u x
  let H := fun (g : E → ℝ) w => fderiv ℝ (fderiv ℝ g) x w w
  have h (v : E) : fderiv ℝ f x v = c * D v ∧ H f v = c * H u v - A * (D v) ^ 2 / (u x) ^ 2 :=
    log_ray u x v a A hu hx
  have hq : q = A * ((D w) ^ 2 + (D (Complex.I • w)) ^ 2) / (2 * (u x) ^ 2) := by
    change c * ((H u w + H u (Complex.I • w)) / 2) - (H f w + H f (Complex.I • w)) / 2 = _
    rw [(h w).2, (h (Complex.I • w)).2]
    ring
  rw [hq]
  refine ⟨by positivity, ?_⟩
  have he := (row_components f x w).2
  rw [(h w).1, (h (Complex.I • w)).1] at he
  calc
    _ = ((c * D w) ^ 2 + (c * D (Complex.I • w)) ^ 2) / 2 := by linarith only [he]
    _ = _ := by unfold c; field_simp

/-- The log term creates a nonnegative Hessian loss. This
computes the row from that loss before invoking the maximum. -/
theorem native_disc_weight : nativeDiscWeightContract := by
  intro E _ _ u K n A t du x ht ha hx hu hd l c
  have hp : 0 < u t x := lt_of_lt_of_le zero_lt_one hx
  have hl : ContDiffAt ℝ 2 (l t) x :=
    contDiffAt_const.add (contDiffAt_const.mul (hu.add (hu.log hp.ne')))
  refine ⟨?_, ?_, hl, ?_, fun w =>
    weight_space (u t) x w (Real.log K - n * Real.log t) A hu hp ha⟩
  · exact le_mul_of_one_le_right ha.le (le_add_of_nonneg_right (by positivity))
  · rw [mul_comm 2 A]
    exact mul_le_mul_of_nonneg_left (by linarith only [inv_le_one_of_one_le₀ hx]) ha.le
  · have h₁ := (((hasDerivAt_id' t).log ht.ne').const_mul n).const_sub (Real.log K)
    have h₂ := (hd.add (hd.log hp.ne')).const_mul A
    refine (h₁.add h₂).congr_deriv ?_
    unfold c
    ring

end DifferentialGeometry.PDE.RicciFlow
end
