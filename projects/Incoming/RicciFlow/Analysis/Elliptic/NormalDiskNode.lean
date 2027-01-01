/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.NormalVolume
import RicciFlow.Analysis.Elliptic.PlaneEquation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp

/-! # From the local scalar equation to the normal disk identity

Choose the new background potential to absorb the local reference density.
Then the log determinant is a scaled difference of two local potentials.
The distinguished coordinate points along the normalized metric dual.
-/

open Filter InnerProductSpace Laplacian Real
open scoped Topology ContDiff

namespace Matrix.IsNormalPotential

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [DecidableEq ι]
  {G : E → Matrix ι ι ℂ} {F A : E → ℝ} {u v : ι → E}

/-- In normal coordinates apply the equation on the distinguished line.
The two sides use one quarter of the new and old local potentials. -/
theorem volume_equation (normal : IsNormalPotential G F u v) (k : ι) (h : ℝ)
    (ha : ContDiff ℝ ∞ A)
    (eq : (fun x => Real.log (G x).det.re) =ᶠ[𝓝 0] fun x => (2 / h) * (F x - A x)) :
    axisSum (u k) (v k) (fun x => Real.log (G x).det.re) =
      2 / h * (1 - planeLaplacian (u k) (v k) A 0) := by
  rw [axisSum_of_equation normal.potential ha eq, ← normal.diagonal k]
  simp [normal.center]

/-- Match the disk lengths of the extended dual with the kth diagonal
entry along each real axis. Only the two axis restrictions are used. -/
theorem disk_length_sum (normal : IsNormalPotential G F u v) (k : ι) {S : ℝ}
    (hs : 0 < S) {d : ι → ℂ → ℝ} (hc : ∀ i, ContDiffAt ℝ 2 (d i) 0)
    (h₁ : ∀ i, (fun t : ℝ => d i (t • (1 : ℂ))) =ᶠ[𝓝 0]
      fun t => S * (G (t • u i) k k).re)
    (h₂ : ∀ i, (fun t : ℝ => d i (t • Complex.I)) =ᶠ[𝓝 0]
      fun t => S * (G (t • v i) k k).re) :
    (∑ i, Δ (fun z => Real.log (d i z)) 0) =
      axisSum (u k) (v k) (fun x => Real.log (G x).det.re) := by
  rw [← normal.traced_log_length k hs]
  apply Finset.sum_congr rfl
  intro i _
  have hd : d i 0 = S := by
    simpa [normal.center] using (h₁ i).eq_of_nhds
  rw [← axisSum_complex ((hc i).log (by rw [hd]; exact hs.ne'))]
  apply axisSum_congr
  · filter_upwards [h₁ i] with t e using congrArg Real.log e
  · filter_upwards [h₂ i] with t e using congrArg Real.log e

/-- The precise contraction in the rank-one trace calculation, obtained
without assuming a Ricci tensor identity. Q is the old form on the
unnormalized dual, whose new squared norm is S. -/
theorem directional_ricci (normal : IsNormalPotential G F u v) (k : ι)
    {S Q h : ℝ} (hs : 0 < S) (ha : ContDiff ℝ ∞ A)
    (old : Q = S * planeLaplacian (u k) (v k) A 0)
    (eq : (fun x => Real.log (G x).det.re) =ᶠ[𝓝 0] fun x => (2 / h) * (F x - A x))
    {d : ι → ℂ → ℝ} (hc : ∀ i, ContDiffAt ℝ 2 (d i) 0)
    (h₁ : ∀ i, (fun t : ℝ => d i (t • (1 : ℂ))) =ᶠ[𝓝 0]
      fun t => S * (G (t • u i) k k).re)
    (h₂ : ∀ i, (fun t : ℝ => d i (t • Complex.I)) =ᶠ[𝓝 0]
      fun t => S * (G (t • v i) k k).re) :
    (∑ i, -(Δ (fun z => Real.log (d i z)) 0)) = 2 * ((Q / S - 1) / h) := by
  rw [Finset.sum_neg_distrib, normal.disk_length_sum k hs hc h₁ h₂,
    normal.volume_equation k h ha eq, old, mul_div_cancel_left₀ _ hs.ne']
  ring

end Matrix.IsNormalPotential
