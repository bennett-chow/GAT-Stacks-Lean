/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Parabolic.AbstractSemigroup.Spectral.Semigroup

/-! # Spectral heat pairing and its exact energy defect -/
noncomputable section
open scoped RealInnerProductSpace InnerProductSpace BigOperators
open DifferentialGeometry.Analysis.Parabolic
namespace RicciFlow.Analysis.Parabolic
variable {ι X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

private theorem hasSum_heat_pairing (b : HilbertBasis ι ℝ X) {lam : ι → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) {t : ℝ} (ht : 0 ≤ t) (u : X) :
    HasSum (fun i => heatCoeff lam t i * ⟪b i, u⟫_ℝ ^ 2)
      ⟪u, abstractSpectralSemigroup b hlam t u⟫_ℝ := by
  have h := b.hasSum_inner_mul_inner u (abstractSpectralSemigroup b hlam t u)
  have heq : (fun i => ⟪u, b i⟫_ℝ * ⟪b i, abstractSpectralSemigroup b hlam t u⟫_ℝ) =
      (fun i => heatCoeff lam t i * ⟪b i, u⟫_ℝ ^ 2) := by
    funext i
    have hc := abstractSpectralSemigroup_repr_apply b hlam ht u i
    simp only [b.repr_apply_apply] at hc
    rw [hc, real_inner_comm u (b i)]
    ring
  rwa [heq] at h

/-- The heat pairing is the weighted sum of squared coefficients in the actual
Hilbert basis defining the semigroup. -/
theorem spectral_heat_pairing (b : HilbertBasis ι ℝ X) {lam : ι → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) {t : ℝ} (ht : 0 ≤ t) (u : X) :
    ⟪u, abstractSpectralSemigroup b hlam t u⟫_ℝ =
      ∑' i, Real.exp (-(lam i) * t) * ⟪b i, u⟫_ℝ ^ 2 :=
  (hasSum_heat_pairing b hlam ht u).tsum_eq.symm

/-- For a finite-energy vector, the heat pairing loses at most time times its
actual spectral energy. This uses the same basis and eigenvalues as the semigroup. -/
theorem spectral_heat_energy_defect (b : HilbertBasis ι ℝ X) {lam : ι → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) {t : ℝ} (ht : 0 ≤ t) (u : X)
    (hE : Summable (fun i => lam i * ⟪b i, u⟫_ℝ ^ 2)) :
    0 ≤ ‖u‖ ^ 2 - ⟪u, abstractSpectralSemigroup b hlam t u⟫_ℝ ∧
      ‖u‖ ^ 2 - ⟪u, abstractSpectralSemigroup b hlam t u⟫_ℝ ≤
        t * ∑' i, lam i * ⟪b i, u⟫_ℝ ^ 2 := by
  have hself : HasSum (fun i => ⟪b i, u⟫_ℝ ^ 2) (‖u‖ ^ 2) := by
    convert b.hasSum_inner_mul_inner u u using 1
    · funext i
      rw [real_inner_comm u (b i), pow_two]
    · exact (real_inner_self_eq_norm_sq u).symm
  have hd := hself.sub (hasSum_heat_pairing b hlam ht u)
  have hn (i : ι) : 0 ≤ ⟪b i, u⟫_ℝ ^ 2 - heatCoeff lam t i * ⟪b i, u⟫_ℝ ^ 2 := by
    have := (heatCoeff_mem_unit_interval hlam ht i).2
    nlinarith [sq_nonneg ⟪b i, u⟫_ℝ]
  have hu (i : ι) :
      ⟪b i, u⟫_ℝ ^ 2 - heatCoeff lam t i * ⟪b i, u⟫_ℝ ^ 2 ≤
        t * (lam i * ⟪b i, u⟫_ℝ ^ 2) := by
    have he : 1 - heatCoeff lam t i ≤ lam i * t := by
      have := Real.add_one_le_exp (-(lam i) * t)
      dsimp only [heatCoeff]
      linarith
    calc
      _ = (1 - heatCoeff lam t i) * ⟪b i, u⟫_ℝ ^ 2 := by ring
      _ ≤ (lam i * t) * ⟪b i, u⟫_ℝ ^ 2 := mul_le_mul_of_nonneg_right he (sq_nonneg _)
      _ = _ := by ring
  constructor
  · rw [← hd.tsum_eq]
    exact tsum_nonneg hn
  · calc
      _ = ∑' i, (⟪b i, u⟫_ℝ ^ 2 - heatCoeff lam t i * ⟪b i, u⟫_ℝ ^ 2) := hd.tsum_eq.symm
      _ ≤ ∑' i, t * (lam i * ⟪b i, u⟫_ℝ ^ 2) :=
        hd.summable.tsum_le_tsum hu (hE.mul_left t)
      _ = _ := tsum_mul_left
end RicciFlow.Analysis.Parabolic
