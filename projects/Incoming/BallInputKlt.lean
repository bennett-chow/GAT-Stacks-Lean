/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu, Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Elliptic.KltDescent

/-! # The incoming adapted density in the smooth resolution volume

Keep the same normal crossings charts. Replace the Jacobian by one when
the target measure is the smooth volume on the resolution itself.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace MMPCheck.Projective

variable {M : Type*} [MeasurableSpace M] {V : Measure M} {W J : M → ℝ}
    {N d : ℕ} {φ : Fin N → (Fin d → ℂ) → M} {a b : Fin N → Fin d → ℝ}

/-- The incoming exponent still exceeds one if the volume in the denominator
is the smooth resolution volume. The proof also records that the same open
set has full measure for this volume. -/
theorem resolution_density_of_klt (atlas : HasKltCharts V W J φ a b)
    {U : Set M} (hU : MeasurableSet U)
    (keep : ∀ k z, (∀ i, 0 < ‖z i‖ ∧ ‖z i‖ < 1) → φ k z ∈ U) :
    (∀ᵐ x ∂V, x ∈ U) ∧ ∃ p : ℝ, 1 < p ∧ MemLp W (ENNReal.ofReal p) V := by
  constructor
  · apply Eventually.filter_mono (ae_mono atlas.cover)
    refine ae_finsetSum_measure_iff.mpr fun k _ => ?_
    apply (ae_map_iff (p := fun x => x ∈ U) (atlas.maps k).aemeasurable hU).mpr
    exact Eventually.mono ae_polydisk_area fun z hz => keep k z hz
  have own : HasKltCharts V W (fun _ => 1) φ a (fun _ _ => 0) := by
    refine ⟨atlas.adapted, measurable_const, atlas.maps, atlas.cover, atlas.discrepancy, ?_⟩
    intro k
    obtain ⟨_, u, _, _, hu, _, _, pos, fac⟩ := atlas.charts k
    refine ⟨1, u, fun _ => 1, fun _ _ => 1, hu, continuousOn_const,
      fun _ => continuousOn_const, ?_, ?_⟩
    · exact fun z hz => ⟨(pos z hz).1, one_pos, 0, one_ne_zero⟩
    filter_upwards [fac] with z hz
    exact ⟨hz.1, by simp⟩
  obtain ⟨p, hp, exp⟩ := Real.exists_klt_exponent (fun _ : Fin N × Fin d => (0 : ℝ))
    (a := fun z => a z.1 z.2) (fun z => atlas.discrepancy z.1 z.2)
  have hint := own.moment hp (fun k i => exp (k, i))
  simp only [div_one, ENNReal.ofReal_one] at hint
  change Integrable (fun x => W x ^ p) (V.withDensity 1) at hint
  rw [withDensity_one] at hint
  have hp₀ := zero_lt_one.trans hp
  refine ⟨p, hp, (integrable_norm_rpow_iff atlas.adapted.aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hp₀).ne' ENNReal.ofReal_ne_top).mp ?_⟩
  apply hint.congr
  filter_upwards [atlas.positive] with x hx
  rw [Real.norm_of_nonneg hx.1.le, ENNReal.toReal_ofReal hp₀.le]

end MMPCheck.Projective
