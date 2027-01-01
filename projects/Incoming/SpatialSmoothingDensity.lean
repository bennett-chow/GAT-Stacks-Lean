/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu restart argument.
-/
import RicciFlow.Analysis.Elliptic.NormalizedSmoothing

/-! # The two normalizations of the smooth spatial densities

The comparison equation uses D divided by the mass of f. The auxiliary
elliptic estimates use a density of mass one on the reference probability.
Both bounds follow from the same crossing charts.
-/

open Filter MeasureTheory Real Set
open scoped Topology

namespace MMPCheck

/-- The moment and log bounds hold for every smoothing. The positive
limit of D is used only in controlling the logarithmic shift. -/
theorem spatial_smoothing_normalization
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] (hn : μ ≠ 0)
    {f : ℕ → X → ℝ} {g : X → ℝ} (data : HasKltSmoothing μ f g)
    (cf : ∀ j, Continuous (f j)) (hf : ∀ j x, 0 < f j x)
    {D : ℕ → ℝ} {d : ℝ} (hd : 0 < d) (hD : ∀ j, 0 < D j)
    (vol : Tendsto D atTop (𝓝 d)) :
    ∃ p K R : ℝ, 1 < p ∧ 0 ≤ K ∧ 0 ≤ R ∧ ∀ j,
      let M := ∫ x, f j x ∂μ
      let F := fun x => (1 / M) * f j x
      0 < M ∧ |log (D j / M)| ≤ R ∧ (∫ x, F x ∂μ) = 1 ∧
        (∫ x, F x ^ p ∂μ) ^ (1 / p) ≤ K := by
  let M := fun j => ∫ x, f j x ∂μ
  have mass (j) : 0 < M j := by
    have hi : Integrable (f j) μ :=
      (cf j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [show M j = ∫ x, f j x ∂μ from rfl,
      integral_pos_iff_support_of_nonneg (fun x => (hf j x).le) hi]
    exact (Measure.measure_univ_pos.mpr hn).trans_le
      (measure_mono fun x _ => (hf j x).ne')
  obtain ⟨R, _, _, _, shift⟩ := data.normalized hn hf vol hd
    (c := fun j => D j / M j) (fun j => div_pos (hD j) (mass j)) (fun _ => rfl)
  obtain ⟨_, ε, L, he, moment⟩ := data.normalized hn hf
    (D := fun _ => 1) tendsto_const_nhds zero_lt_one
    (c := fun j => 1 / M j) (fun j => one_div_pos.mpr (mass j)) (fun _ => rfl)
  have hp : 1 < 1 + ε := lt_add_of_pos_right _ he
  have hL : 0 ≤ L := le_trans (integral_nonneg fun x =>
    rpow_nonneg (mul_pos (one_div_pos.mpr (mass 0)) (hf 0 x)).le _) (moment 0).2
  refine ⟨1 + ε, L ^ (1 / (1 + ε)), R, hp, rpow_nonneg hL _,
    (abs_nonneg _).trans (shift 0).1, ?_⟩
  intro j
  refine ⟨mass j, (shift j).1, ?_, ?_⟩
  · change (∫ x, (1 / M j) * f j x ∂μ) = 1
    rw [integral_const_mul]
    exact div_mul_cancel₀ _ (mass j).ne'
  exact rpow_le_rpow (integral_nonneg fun x =>
    rpow_nonneg (mul_pos (one_div_pos.mpr (mass j)) (hf j x)).le _) (moment j).2
    (by positivity)

end MMPCheck
