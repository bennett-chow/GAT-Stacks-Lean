/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.TensorRicci

/-! # The three scalar inequalities on a unit disk of the solved metric -/

open Filter InnerProductSpace Laplacian
open scoped Topology

namespace Real

variable {d : ℕ} {u ℓ P logdet v ratio : ℂ → ℝ} {s : Fin d → ℂ → ℝ}
  {a : Fin d → ℝ} {L A c t : ℝ}

/-- On the disk, Q is the background primitive, v the previous input
and R the log smooth volume including the coordinate volume factor.
The logarithm ratio compares the solved and smooth volumes. Only its
transformation law under change of coordinates is required here.
The old form may be bounded below by a negative multiple of the
reference metric. The loss L * D is fixed during this smoothing. -/
def IsResolvedDiskLaw (logdet P u ℓ v ratio : ℂ → ℝ)
    (L A c t : ℝ) : Prop :=
  ∃ (Q R : ℂ → ℝ) (A₀ D : ℝ),
    ContDiffAt ℝ 2 Q 0 ∧ ContDiffAt ℝ 2 v 0 ∧ ContDiffAt ℝ 2 R 0 ∧
    ContDiffAt ℝ 2 u 0 ∧ ContDiffAt ℝ 2 ℓ 0 ∧
    (∀ᶠ z in 𝓝 (0 : ℂ), 4 * P z = Q z + u z ∧
      logdet z = R z + ratio z) ∧
    Δ R 0 ≤ 4 * (A₀ * t) ∧ -(4 * (D * t)) ≤ Δ (Q + v) 0 ∧
    A = A₀ + L * D ∧ 4 * (c * t) ≤ Δ (Q + ℓ) 0

/-- Subtract the old full primitive from the smooth log volume.
The previous potential has the favorable sign precisely when L ≥ 0. -/
theorem IsResolvedDiskLaw.split (law : IsResolvedDiskLaw logdet P u ℓ v ratio L A c t)
    (density : ∀ z, ratio z = L * (u z - v z) + ∑ i, a i * s i z)
    (hp : ContDiffAt ℝ 2 P 0) (unit : Δ P 0 = 1) (hl : 0 ≤ L) :
    ContDiffAt ℝ 2 ℓ 0 ∧ ContDiffAt ℝ 2 u 0 ∧
    4 * (c * t - 1) ≤ Δ ℓ 0 - Δ u 0 ∧
    ∃ W : ℂ → ℝ, ContDiffAt ℝ 2 W 0 ∧ -(A * t) ≤ -Δ W 0 / 4 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), logdet z = 4 * L * P z + W z + ∑ i, a i * s i z := by
  obtain ⟨Q, R, A₀, D, hq, hv, hr, hu, he, eq, curv, old, rfl, pole⟩ := law
  have four : (4 : ℝ) • P =ᶠ[𝓝 0] Q + u := eq.mono fun _ h => h.1
  have mass := (laplacian_congr_nhds four).eq_of_nhds
  rw [laplacian_smul _ hp, unit, smul_eq_mul, hq.laplacian_add hu] at mass
  rw [hq.laplacian_add he] at pole
  have smooth : ContDiffAt ℝ 2 (Q + v) 0 := hq.add hv
  have scaled : ContDiffAt ℝ 2 (L • (Q + v)) 0 := smooth.const_smul L
  refine ⟨he, hu, by linarith, R - L • (Q + v), hr.sub scaled, ?_, ?_⟩
  · rw [hr.laplacian_sub scaled, laplacian_smul _ smooth, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left old hl]
  filter_upwards [eq] with z hz
  rw [hz.2, density z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
  linear_combination -L * hz.1

end Real
