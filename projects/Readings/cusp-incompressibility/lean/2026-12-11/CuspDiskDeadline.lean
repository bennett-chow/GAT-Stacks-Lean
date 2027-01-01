/-
Chapter 18. Ricci Flow Stacks Project.
Lean 4.35.0-rc3; DifferentialGeometry 10ddf1ae376ca4679fbeca5631e37de9f1a32342.
-/
/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Analysis.Calculus.UpperSupport.Monotonicity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# The finite time available to a persistent compressing disk

The area upper support comes from moving a minimizing disk with a prescribed
boundary. Here `D` is the part of the Gauss–Bonnet term left after both boundary
errors have been paid. This argument needs no differentiability of the least area.
-/

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped Topology

namespace RicciFlow.Geometrization.HamiltonCuspDisk

/-- Integrating factor and primitive for `A' ≤ 3 A / (4(t+c)) − D`. -/
def compensatedArea (c D : ℝ) (A : ℝ → ℝ) (t : ℝ) : ℝ :=
  (t + c) ^ (-(3 / 4) : ℝ) * A t + 4 * D * (t + c) ^ (1 / 4 : ℝ)

/-- The derivative of the compensated area of a differentiable comparison disk. -/
theorem hasDerivAt_compensatedArea {c D t : ℝ} {B : ℝ → ℝ} {v : ℝ}
    (ht : 0 < t + c) (hB : HasDerivAt B v t) :
    HasDerivAt (compensatedArea c D B)
      ((t + c) ^ (-(3 / 4) : ℝ) * (v - 3 * B t / (4 * (t + c)) + D)) t := by
  have htime : HasDerivAt (fun s : ℝ => s + c) 1 t := (hasDerivAt_id t).add_const c
  have hpow (p : ℝ) : HasDerivAt (fun s : ℝ => (s + c) ^ p)
      (p * (t + c) ^ (p - 1)) t := by
    simpa only [Function.comp_def, mul_one] using
      (Real.hasDerivAt_rpow_const (p := p) (Or.inl ht.ne')).comp t htime
  change HasDerivAt (fun s : ℝ => (s + c) ^ (-(3 / 4) : ℝ) * B s +
    4 * D * (s + c) ^ (1 / 4 : ℝ)) _ t
  apply (((hpow (-(3 / 4))).mul hB).add ((hpow (1 / 4)).const_mul (4 * D))).congr_deriv
  rw [Real.rpow_sub ht, Real.rpow_one, show (1 / 4 - 1 : ℝ) = -(3 / 4) by norm_num]
  rw [div_mul_eq_div_div]
  ring

/-- A touching disk supplies a touching upper support after the integrating factor. -/
theorem compensatedArea_upper_support {c D t : ℝ} {A B : ℝ → ℝ} {v : ℝ}
    (ht : 0 < t + c) (hcontact : B t = A t) (hmajor : A ≤ᶠ[𝓝[>] t] B)
    (hd : HasDerivAt B v t) (hrate : v ≤ 3 * A t / (4 * (t + c)) - D) :
    ∃ φ : ℝ → ℝ, ∃ d : ℝ, φ t = compensatedArea c D A t ∧
      compensatedArea c D A ≤ᶠ[𝓝[>] t] φ ∧ HasDerivAt φ d t ∧ d ≤ 0 := by
  refine ⟨compensatedArea c D B, _, by simp only [compensatedArea, hcontact],
    ?_, hasDerivAt_compensatedArea ht hd, ?_⟩
  · filter_upwards [hmajor, self_mem_nhdsWithin] with s hs hts
    have hp : 0 < s + c := by linarith [show t < s from hts]
    exact add_le_add (mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hp.le _)) le_rfl
  · exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg ht.le _)
      (by rw [hcontact]; linarith)

/-- On a continuous window the infimum of disk areas obeys the exact integrated
inequality as soon as touching competitors obey the first variation bound. -/
theorem compensatedArea_antitone {c D T H : ℝ} {A : ℝ → ℝ} (hT : 0 < T + c)
    (hc : ContinuousOn A (Icc T H))
    (hs : ∀ t ∈ Ioo T H, ∃ (B : ℝ → ℝ) (v : ℝ), B t = A t ∧
      A ≤ᶠ[𝓝[>] t] B ∧ HasDerivAt B v t ∧ v ≤ 3 * A t / (4 * (t + c)) - D) :
    AntitoneOn (compensatedArea c D A) (Icc T H) := by
  have hpow (p : ℝ) : ContinuousOn (fun t : ℝ => (t + c) ^ p) (Icc T H) := by
    apply (continuous_id.add continuous_const).continuousOn.rpow_const
    exact fun t ht => Or.inl (show t + c ≠ 0 by linarith [ht.1])
  apply DifferentialGeometry.antitoneOn_of_deriv_upper_support_le_pos
    (((hpow _).mul hc).add (continuousOn_const.mul (hpow _)))
  intro t ht ε hε
  obtain ⟨B, v, he, hm, hd, hv⟩ := hs t ht
  obtain ⟨φ, d, heq, hmajor, hder, hsign⟩ :=
    compensatedArea_upper_support (by linarith [ht.1]) he hm hd hv
  exact ⟨φ, d, heq, hmajor, hder.hasDerivWithinAt, hsign.trans hε.le⟩

/-- A nonnegative area at the later time gives an explicit upper bound on that
time. This also applies after patching smooth windows across surgeries. -/
theorem disk_time_bound {c D T H : ℝ} {A : ℝ → ℝ} (hT : 0 < T + c) (hTH : T ≤ H)
    (hD : 0 < D) (hA : 0 ≤ A H)
    (hbound : compensatedArea c D A H ≤ compensatedArea c D A T) :
    H + c ≤ ((T + c) ^ (1 / 4 : ℝ) +
      ((T + c) ^ (-(3 / 4) : ℝ) * A T) / (4 * D)) ^ (4 : ℕ) := by
  have hH : 0 < H + c := by linarith
  have hx := mul_nonneg (Real.rpow_nonneg hH.le (-(3 / 4) : ℝ)) hA
  change _ + 4 * D * (H + c) ^ (1 / 4 : ℝ) ≤ _ + 4 * D * (T + c) ^ (1 / 4 : ℝ) at hbound
  have hroot : (H + c) ^ (1 / 4 : ℝ) ≤ (T + c) ^ (1 / 4 : ℝ) +
      ((T + c) ^ (-(3 / 4) : ℝ) * A T) / (4 * D) := by
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    linarith
  have hfour := pow_le_pow_left₀ (Real.rpow_nonneg hH.le _) hroot 4
  have heval : ((H + c) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = H + c := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hH.le]
    norm_num
  rwa [heval] at hfour

/-- Equality in the scalar comparison up to a chosen terminal time `H`. This
scalar example calibrates the deadline independently of the geometry of a disk. -/
def equalityArea (c D H t : ℝ) : ℝ :=
  4 * D * (t + c) ^ (3 / 4 : ℝ) * ((H + c) ^ (1 / 4 : ℝ) - (t + c) ^ (1 / 4 : ℝ))

theorem compensated_equalityArea {c D H t : ℝ} (ht : 0 < t + c) :
    compensatedArea c D (equalityArea c D H) t = 4 * D * (H + c) ^ (1 / 4 : ℝ) := by
  have hp := Real.rpow_pos_of_pos ht (3 / 4 : ℝ)
  simp only [compensatedArea, equalityArea, Real.rpow_neg ht.le]
  field_simp [hp.ne']
  ring

theorem hasDerivAt_equalityArea {c D H t : ℝ} (ht : 0 < t + c) :
    HasDerivAt (equalityArea c D H) (3 * equalityArea c D H t / (4 * (t + c)) - D) t := by
  have hd : DifferentiableAt ℝ (equalityArea c D H) t := by
    have hpow (p : ℝ) : DifferentiableAt ℝ (fun z : ℝ => (z + c) ^ p) t :=
      (differentiableAt_id.add_const c).rpow_const (Or.inl ht.ne')
    exact ((differentiableAt_const _).mul (hpow _)).mul ((differentiableAt_const _).sub (hpow _))
  have hc := hasDerivAt_compensatedArea (D := D) ht hd.hasDerivAt
  have he : compensatedArea c D (equalityArea c D H) =ᶠ[𝓝 t]
      fun _ => 4 * D * (H + c) ^ (1 / 4 : ℝ) := by
    filter_upwards [eventually_gt_nhds (show -c < t by linarith)] with s hs
    exact compensated_equalityArea (by linarith)
  have hzero := (hc.congr_of_eventuallyEq he.symm).unique (hasDerivAt_const t _)
  have hbracket := (mul_eq_zero.mp hzero).resolve_left (Real.rpow_pos_of_pos ht _).ne'
  exact hd.hasDerivAt.congr_deriv (by linarith)

theorem equalityArea_positive_until {c D H t : ℝ} (hD : 0 < D) (ht : 0 < t + c) (htH : t < H) :
    0 < equalityArea c D H t ∧ equalityArea c D H H = 0 := by
  refine ⟨?_, by simp [equalityArea]⟩
  have hdiff := sub_pos.mpr (Real.rpow_lt_rpow ht.le (by linarith : t + c < H + c)
    (by norm_num : 0 < (1 / 4 : ℝ)))
  exact mul_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos ht _)) hdiff

end RicciFlow.Geometrization.HamiltonCuspDisk

open RicciFlow.Geometrization.HamiltonCuspDisk

#print axioms hasDerivAt_compensatedArea
#print axioms compensatedArea_upper_support
#print axioms compensatedArea_antitone
#print axioms disk_time_bound
#print axioms compensated_equalityArea
#print axioms hasDerivAt_equalityArea
#print axioms equalityArea_positive_until
