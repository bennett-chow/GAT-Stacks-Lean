/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Actual inner-cylinder moments from a retained unit cutoff -/
noncomputable section
open Set MeasureTheory Filter
namespace RicciFlow.Analysis.Parabolic
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

/-- A cutoff equal to one on an inner cylinder identifies its actual higher
power and transfers product integrability and the integral bound. The inner
spatial set may be any measurable set; no boundary regularity is required. -/
theorem inner_cylinder_power_le_cutoff
    {u : ℝ → X → ℝ} {w : X → ℝ} {χ : ℝ → ℝ}
    {a b c p β : ℝ} (hac : a ≤ c) {K : Set X} (hK : MeasurableSet K)
    (hu : ∀ t ∈ Icc c b, ∀ x ∈ K, 0 ≤ u t x)
    (hχ : ∀ t ∈ Icc c b, χ t = 1) (hw : ∀ x ∈ K, w x = 1)
    (hi : Integrable (fun z : ℝ × X => |χ z.1 * (u z.1 z.2 ^ p * w z.2)| ^ β)
      ((volume.restrict (Icc a b)).prod μ)) :
    IntegrableOn (fun z : ℝ × X => u z.1 z.2 ^ (p * β)) (Icc c b ×ˢ K) (volume.prod μ) ∧
    (∫ z in Icc c b ×ˢ K, u z.1 z.2 ^ (p * β) ∂volume.prod μ) ≤
      (∫ t in Icc a b, ∫ x, |χ t * (u t x ^ p * w x)| ^ β ∂μ) := by
  let F (z : ℝ × X) := |χ z.1 * (u z.1 z.2 ^ p * w z.2)| ^ β
  have hsub : Icc c b ×ˢ K ⊆ Icc a b ×ˢ univ :=
    prod_mono (Icc_subset_Icc_left hac) (subset_univ K)
  have hmeasure : (volume.prod μ).restrict (Icc c b ×ˢ K) ≤
      (volume.restrict (Icc a b)).prod μ := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact Measure.restrict_mono hsub le_rfl
  have heq : (fun z : ℝ × X => u z.1 z.2 ^ (p * β)) =ᵐ[
      (volume.prod μ).restrict (Icc c b ×ˢ K)] F := by
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod hK)] with z hz
    dsimp only [F]
    rw [hχ z.1 hz.1, hw z.2 hz.2, mul_one, one_mul,
      abs_of_nonneg (Real.rpow_nonneg (hu z.1 hz.1 z.2 hz.2) p),
      ← Real.rpow_mul (hu z.1 hz.1 z.2 hz.2)]
  refine ⟨(hi.mono_measure hmeasure).congr heq.symm, ?_⟩
  rw [integral_congr_ae heq]
  calc
    _ ≤ ∫ z, F z ∂(volume.restrict (Icc a b)).prod μ :=
      integral_mono_measure hmeasure (Eventually.of_forall fun z =>
        Real.rpow_nonneg (abs_nonneg _) _) hi
    _ = _ := integral_prod F hi

end RicciFlow.Analysis.Parabolic
