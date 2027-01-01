/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Spectral.EnergyDefect
import RicciFlow.Analysis.Sobolev.Nash.FiniteTime

/-! # A local heat-pairing estimate implies the spectral Nash bound -/
noncomputable section
open scoped RealInnerProductSpace InnerProductSpace BigOperators
open DifferentialGeometry.Analysis.Parabolic
open RicciFlow.Analysis.Parabolic
namespace RicciFlow.Analysis.Sobolev
variable {ι X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Only the heat pairing of this vector must be controlled. In applications the
vector may be supported in a fixed ball; no truncated operator is asserted to be
a semigroup. The energy is the actual eigenvalue-weighted coefficient sum. -/
theorem spectral_nash_of_local_heat_pairing (b : HilbertBasis ι ℝ X)
    {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) (u : X)
    (hE : Summable (fun i => lam i * ⟪b i, u⟫_ℝ ^ 2))
    {B C p T : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hp : 0 < p) (hT : 0 < T)
    (hpair : ∀ t : ℝ, 0 < t → t ≤ T →
      ⟪u, abstractSpectralSemigroup b hlam t u⟫_ℝ ≤ C * t ^ (-p) * B) :
    (‖u‖ ^ 2) ^ (p + 1) ≤ 2 ^ (p + 1) * C *
      ((∑' i, lam i * ⟪b i, u⟫_ℝ ^ 2) + ‖u‖ ^ 2 / T) ^ p * B := by
  apply finite_time_nash (sq_nonneg _) (tsum_nonneg fun i => mul_nonneg (hlam i)
    (sq_nonneg _)) hB hC hp hT
  intro t ht htT
  have hdefect := (spectral_heat_energy_defect b hlam ht.le u hE).2
  have hbound := hpair t ht htT
  linarith
end RicciFlow.Analysis.Sobolev
