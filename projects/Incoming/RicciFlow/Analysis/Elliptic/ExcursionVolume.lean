/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.RiseBudget
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! # Transfer of excursion estimates to a smooth volume

The reference volume of a coordinate patch may have unbounded
density with respect to the adapted volume. Only absolute continuity
and finiteness are used.
-/

open Set Filter
open scoped ENNReal Topology

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ ρ : Measure X} [IsFiniteMeasure μ]
  [IsFiniteMeasure ρ]

/-- Absolute continuity transfers smallness of measure uniformly
over all sets. Neither density nor reciprocal density need be bounded. -/
theorem small_volume_of_density (ac : ρ ≪ μ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A : Set X, μ.real A < δ → ρ.real A < ε := by
  have fin : (∫⁻ x, ρ.rnDeriv μ x ∂μ) ≠ ∞ := by
    rw [Measure.lintegral_rnDeriv ac]
    exact measure_ne_top _ _
  obtain ⟨D, hd, small⟩ :=
    exists_pos_setLIntegral_lt_of_measure_lt fin (ENNReal.ofReal_pos.mpr he).ne'
  obtain ⟨d, pd, lt⟩ := exists_between hd
  have ne := (lt.trans_le le_top).ne
  refine ⟨d.toReal, ENNReal.toReal_pos pd.ne' ne, fun A ha => ?_⟩
  have below := (ENNReal.toReal_lt_toReal (measure_ne_top μ A) ne).mp ha
  have v := small A (below.trans lt)
  rw [Measure.setLIntegral_rnDeriv ac] at v
  exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top ρ A)).mp v

/-- At every fixed positive height the excursions become small
in the second volume, uniformly over all the time grids. -/
theorem small_mesh_excursions {T : Type*} {p : Filter T} {t : T → ℝ} {M d ε : ℝ}
    {v : X → ℝ} {u : T → ℕ → X → ℝ} (ac : ρ ≪ μ) (ht : Tendsto t p (𝓝 0))
    (paths : ∀ᶠ a in p, ∀ i, HasTimedPath μ M (t a) v (u a i))
    (hd : 0 < d) (he : 0 < ε) :
    ∀ᶠ a in p, ∀ i, ρ.real {x | d ≤ max (u a i x - v x) 0} < ε := by
  obtain ⟨δ, hδ, small⟩ := small_volume_of_density ac he
  have lim : Tendsto (fun a => 2 * t a * M) p (𝓝 0) := by
    simpa using (ht.const_mul 2).mul_const M
  filter_upwards [paths, lim.eventually (gt_mem_nhds (mul_pos hd hδ))] with a path near
  intro i
  exact small _ (lt_of_mul_lt_mul_left ((path i).excursion d |>.trans_lt near) hd.le)

end MeasureTheory
