/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ScalarTraceSolitonThreshold
import RicciFlow.Bamler.Structure.AlmostSelfsimilar

/-! # A uniform later-pole band and a small transferred-error threshold -/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

namespace RicciFlow.Bamler.Structure

/-- A later-pole selfsimilarity band containing the first pole's final unit interval. -/
def crossPoleSolitonBand (β : ℝ) : ℝ :=
  min (|β| / 2) (min (1 / 2) (1 / (2 * (|β⁻¹| + 1))))

theorem crossPoleSolitonBand_spec {β : ℝ} (hβ : 0 < β) :
    crossPoleSolitonBand β ∈ Ioo (0 : ℝ) 1 ∧ crossPoleSolitonBand β ≤ β / 2 ∧
      β⁻¹ + 1 ≤ (crossPoleSolitonBand β)⁻¹ := by
  have hη : 0 < crossPoleSolitonBand β := by
    unfold crossPoleSolitonBand
    rw [abs_of_pos hβ]
    positivity
  have hh := min_le_right (|β| / 2) (min (1 / 2) (1 / (2 * (|β⁻¹| + 1))))
  have hhalf : crossPoleSolitonBand β ≤ 1 / 2 := hh.trans (min_le_left _ _)
  have hupper : crossPoleSolitonBand β ≤ 1 / (2 * (β⁻¹ + 1)) := by
    simpa only [crossPoleSolitonBand, abs_of_pos (inv_pos.mpr hβ)] using
      hh.trans (min_le_right _ _)
  have hinv := inv_anti₀ hη hupper
  simp only [one_div, inv_inv] at hinv
  have hX : 0 < β⁻¹ + 1 := by positivity
  refine ⟨⟨hη, hhalf.trans_lt (by norm_num)⟩, ?_, ?_⟩
  · simpa only [crossPoleSolitonBand, abs_of_pos hβ] using
      (min_le_left (|β| / 2) (min (1 / 2) (1 / (2 * (|β⁻¹| + 1)))))
  · linarith only [hinv, hX]

/-- Positive terminal separation places the entire first-pole unit interval
inside one later-pole selfsimilarity band, independently of the good-time cutoff. -/
theorem unit_interval_subset_later_soliton_band {T U β : ℝ}
    (hβ : 0 < β) (hsep : β ≤ U - T) (hgap : U - T ≤ β⁻¹) :
    Icc (T - 1) T ⊆
      Icc (splittingStart U (crossPoleSolitonBand β) 1)
        (splittingEnd U (crossPoleSolitonBand β) 1) := by
  have hη := crossPoleSolitonBand_spec hβ
  intro t ht
  simp only [splittingStart, splittingEnd, one_pow, mul_one]
  constructor
  · linarith only [ht.1, hgap, hη.2.2]
  · linarith only [ht.2, hsep, hη.2.1, hβ]

/-- The actual common scalar/trace modulus can be made small after the
comparison coefficient, target cutoff and later-pole band have been chosen. -/
theorem exists_crossScalarError_threshold (n : ℕ) (Y C : ℝ) {η ζ : ℝ}
    (hη : 0 < η) (hζ : 0 < ζ) :
    ∃ δ₀ > 0, δ₀ ≤ η / 2 ∧ ∀ δ ∈ Ioc (0 : ℝ) δ₀,
      C * weightedScalarTraceSolitonError n Y η δ ≤ min 1 ζ := by
  have hh : Tendsto (fun δ => C * weightedScalarTraceSolitonError n Y η δ)
      (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_weightedScalarTraceSolitonError_zero n Y η).const_mul C
  have he : ∀ᶠ δ in 𝓝 (0 : ℝ), C * weightedScalarTraceSolitonError n Y η δ < min 1 ζ :=
    hh.eventually (gt_mem_nhds (lt_min zero_lt_one hζ))
  obtain ⟨ρ, hρ, hbound⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨min (η / 2) (ρ / 2), lt_min (half_pos hη) (half_pos hρ), min_le_left _ _, ?_⟩
  intro δ hδ
  apply (hbound ?_).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hδ.1.le]
  exact (hδ.2.trans (min_le_right _ _)).trans_lt (half_lt_self hρ)

/-- A numerical threshold selected before the flow from the proved limit. -/
def crossScalarErrorThreshold (n : ℕ) (Y η C ζ : ℝ) : ℝ :=
  if h : 0 < η ∧ 0 < ζ then
    Classical.choose (exists_crossScalarError_threshold n Y C h.1 h.2)
  else 0

theorem crossScalarErrorThreshold_spec (n : ℕ) (Y C : ℝ) {η ζ : ℝ}
    (hη : 0 < η) (hζ : 0 < ζ) :
    0 < crossScalarErrorThreshold n Y η C ζ ∧
      crossScalarErrorThreshold n Y η C ζ ≤ η / 2 ∧
      ∀ δ ∈ Ioc (0 : ℝ) (crossScalarErrorThreshold n Y η C ζ),
        C * weightedScalarTraceSolitonError n Y η δ ≤ min 1 ζ := by
  have hh : 0 < η ∧ 0 < ζ := ⟨hη, hζ⟩
  simpa only [crossScalarErrorThreshold, dite_eq_left hh] using
    Classical.choose_spec (exists_crossScalarError_threshold n Y C hη hζ)

end RicciFlow.Bamler.Structure
