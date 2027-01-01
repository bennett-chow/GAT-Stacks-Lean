/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscScale
import OriginalDiscSpectrumSources

/-! # Radial comparison at the moving-disc maximum -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Use the half bound only here, after the parabolic test.
Both directions of comparison involve the same area operator. -/
def nativeDiscRadialBoundContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U : Set E) (f : E → ℝ) (u : ℝ → E → ℝ) (x v : E) (t du ε K n A M : ℝ),
    IsOpen U → ContDiffOn ℝ 2 f U → ContDiffAt ℝ 2 (u t) x →
    (∀ z ∈ closedBall (0 : ℂ) 1, x + z • v ∈ U ∧ 0 ≤ nativeDiscLevi f (x + z • v) v) →
    HasDerivAt (fun s => u s x) du t →
    0 < t → 0 < A → 1 ≤ u t x → ε ∈ Icc (0 : ℝ) 1 →
    nativeDiscLevi (u t) x v ≤ nativeDiscLevi f x v →
    let l := nativeDiscLogWeight u K n A t
    let Q := fun p : E × E => nativeDiscMean (fun z : ℂ => f (p.1 + z • p.2)) - f p.1 -
      Real.exp (l p.1) * ‖p.2‖ ^ 2 - ε * u t p.1
    let Z := Real.exp (l x) * ‖v‖ ^ 2
    IsLocalMax Q (x, v) → Z ≤ M → ‖nativeDiscRow l x v‖ ≤ 1 / 2 →
    Z ≤ 4 * (1 + A * M) * nativeDiscLevi f x v

local notation "K₀" => closedBall (0 : ℂ) 1

private theorem radial_floor (g : ℂ → ℝ) (a : ℂ) (Z : ℝ) (hg : ContinuousOn g K₀)
    (hp : ∀ z ∈ K₀, 0 ≤ g z) (ha : ‖a‖ ≤ 1 / 2)
    (he : nativeDiscMean (fun z => (1 - ‖z‖ ^ 2) * g z) = 2 * Z) :
    Z / 2 ≤ nativeDiscMean (fun z => ‖1 - z * a‖ ^ 2 * g z) := by
  have hs : ContinuousOn (fun z : ℂ => (1 - ‖z‖ ^ 2) * g z) K₀ :=
    (continuous_const.sub (continuous_norm.pow 2)).continuousOn.mul hg
  have ht : ContinuousOn (fun z : ℂ => ‖1 - z * a‖ ^ 2 * g z) K₀ :=
    (show Continuous (fun z : ℂ => ‖1 - z * a‖ ^ 2) by fun_prop).continuousOn.mul hg
  have h := native_disc_rules.2.2.2
    (fun z => (1 / 4 : ℝ) * ((1 - ‖z‖ ^ 2) * g z)) _ (continuousOn_const.mul hs) ht
    (fun z hz => by
      have hz' : ‖z‖ ≤ 1 := by simpa using hz
      have hza : ‖z * a‖ ≤ 1 / 2 := by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg a) hz').trans ha
      have hi := norm_sub_norm_le (1 : ℂ) (z * a)
      rw [norm_one] at hi
      have hh : 1 / 2 ≤ ‖1 - z * a‖ := by linarith
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ‖z‖]) (hp z hz))
  rw [native_disc_rules.2.1, he] at h
  linarith only [h]

private theorem radial_ceiling (g l u c A ε Z M : ℝ)
    (hg : 0 ≤ g) (hu : u ≤ g) (hl : l ≤ c * u)
    (hc : 0 ≤ c) (hc' : c ≤ 2 * A) (he : ε ∈ Icc (0 : ℝ) 1)
    (hz : 0 ≤ Z) (hm : Z ≤ M) (h : Z / 2 ≤ g + Z * l + ε * u) :
    Z ≤ 4 * (1 + A * M) * g := by
  have h₁ := hl.trans
    ((mul_le_mul_of_nonneg_left hu hc).trans (mul_le_mul_of_nonneg_right hc' hg))
  have h₂ := mul_le_mul_of_nonneg_left h₁ hz
  have h₃ := mul_le_mul_of_nonneg_right hm (mul_nonneg (hc.trans hc') hg)
  have h₄ := (mul_le_mul_of_nonneg_left hu he.1).trans (mul_le_of_le_one_left hg he.2)
  linarith only [h, h₂, h₃, h₄]

open private levi_at from OriginalDiscMetricSources

/-- The displacement is now nondegenerate in the single
radial direction. Compare the same two area averages. -/
theorem native_disc_radial_bound : nativeDiscRadialBoundContract := by
  intro E _ _ U f u x v t du ε K n A M ho hf hu hh hd ht ha hx he hb l Q Z hm hz hr
  let g := fun z : ℂ => nativeDiscLevi f (x + z • v) v
  have hp (z) (h : z ∈ K₀) : 0 ≤ g z := (hh z h).2
  have hg : ContinuousOn g K₀ := by
    intro z h
    exact ((levi_at f (x + z • v) v (hf.contDiffAt (ho.mem_nhds (hh z h).1))).comp
      (f := fun p : ℂ => x + p • v) (by fun_prop)).continuousWithinAt
  obtain ⟨h₁, h₂, hl, _, hq⟩ := native_disc_weight u K n A t du x ht ha hx hu hd
  obtain ⟨hs, hR⟩ := native_disc_space U f l (u t) x v ε ho hf hl hu
    (fun z h => (hh z h).1) hm
  let a := nativeDiscRow l x v
  have hv : (fun z : ℂ => nativeDiscLevi f (x + z • v) (v - (z * a) • v)) =
      fun z => ‖1 - z * a‖ ^ 2 * g z := by
    funext z
    unfold g
    rw [← native_disc_scale, sub_smul, one_smul]
  have hlower := radial_floor g a Z hg hp hr hR
  rw [← hv] at hlower
  have hi := hlower.trans (hs v)
  simp only [zero_smul, add_zero] at hi
  have h0 := hp 0 (mem_closedBall_self zero_le_one)
  simp only [g, zero_smul, add_zero] at h0
  exact radial_ceiling _ _ _ _ A ε Z M h0 hb (sub_nonneg.mp (hq v).1)
    (ha.le.trans h₁) h₂ he (by unfold Z; positivity) hz hi

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_radial_bound))

end DifferentialGeometry.PDE.RicciFlow
end
