/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.NormalAxis
import RicciFlow.Analysis.Elliptic.NormalVolume
import RicciFlow.Analysis.Elliptic.DivisorCorrection

/-! # The logarithmic determinant law on a complex coordinate disk -/

open Filter InnerProductSpace Laplacian
open scoped ContDiff Topology

namespace Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}

/-- A germ of equality on one coordinate disk computes the two-axis sum.
The function on the right may be defined only by smooth extension. -/
theorem axisSum_of_disk {f : E → ℝ} {g : ℂ → ℝ} {u v : E}
    (eq : ∀ᶠ z in 𝓝 (0 : ℂ), f (axisMap u v z) = g z)
    (hg : ContDiffAt ℝ 2 g 0) :
    axisSum u v f = Δ g 0 := by
  have lim (w : ℂ) : Tendsto (fun t : ℝ => t • w) (𝓝 0) (𝓝 0) := by
    simpa using! (continuous_id.smul continuous_const : Continuous (fun t : ℝ => t • w)).tendsto 0
  rw [← axisSum_complex hg]
  apply axisSum_congr
  · filter_upwards [(lim 1).eventually eq] with t ht
    simpa [axisMap, Complex.real_smul] using ht
  filter_upwards [(lim Complex.I).eventually eq] with t ht
  simpa [axisMap, Complex.real_smul] using ht

/-- The determinant law uses every signed coefficient. The later
correction uses only the positive parts. -/
theorem signed_log_sum (a : Fin d → ℝ) {f : Fin d → ℂ → ℝ}
    (hf : ∀ i, ContDiffAt ℝ 2 (f i) 0) :
    ContDiffAt ℝ 2 (∑ i, a i • f i) 0 ∧
    Δ (∑ i, a i • f i) 0 = 4 * ∑ i, a i * (Δ (f i) 0 / 4) := by
  have calcSum (s : Finset (Fin d)) :
      ContDiffAt ℝ 2 (∑ i ∈ s, a i • f i) 0 ∧
      Δ (∑ i ∈ s, a i • f i) 0 = 4 * ∑ i ∈ s, a i * (Δ (f i) 0 / 4) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, mul_zero]
      refine ⟨contDiffAt_const, ?_⟩
      change Δ (fun _ : ℂ => (0 : ℝ)) 0 = 0
      rw [laplacian_const]; rfl
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      have smooth : ContDiffAt ℝ 2 (a i • f i) 0 := (hf i).const_smul (a i)
      refine ⟨smooth.add ih.1, ?_⟩
      rw [smooth.laplacian_add ih.1, laplacian_smul _ (hf i), ih.2, smul_eq_mul]
      ring
  exact calcSum _

/-- Differentiate on the disk where the scalar equation holds. Here P
is one quarter of a primitive for the solved metric, so its Laplacian
on a unit axis is one. -/
theorem axisSum_log_law {f : E → ℝ} {u v : E} {P R : ℂ → ℝ} {L : ℝ}
    {a : Fin d → ℝ} {s : Fin d → ℂ → ℝ}
    (hp : ContDiffAt ℝ 2 P 0) (unit : Δ P 0 = 1) (hr : ContDiffAt ℝ 2 R 0)
    (hs : ∀ i, ContDiffAt ℝ 2 (s i) 0)
    (eq : ∀ᶠ z in 𝓝 (0 : ℂ), f (axisMap u v z) =
      4 * L * P z + R z + ∑ i, a i * s i z) :
    axisSum u v f = 4 * L + Δ R 0 + 4 * ∑ i, a i * (Δ (s i) 0 / 4) := by
  obtain ⟨smooth, lap⟩ := signed_log_sum a hs
  have h : ContDiffAt ℝ 2 ((4 * L) • P) 0 := hp.const_smul (4 * L)
  have h' : ContDiffAt ℝ 2 ((4 * L) • P + R) 0 := h.add hr
  have h'' : ContDiffAt ℝ 2 ((4 * L) • P + R + ∑ i, a i • s i) 0 := h'.add smooth
  rw [axisSum_of_disk _ h'',
    h'.laplacian_add smooth, h.laplacian_add hr, laplacian_smul _ hp,
    lap, unit, smul_eq_mul, mul_one]
  filter_upwards [eq] with z hz
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] using hz

end Real
