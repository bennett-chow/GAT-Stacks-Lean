/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# local Hausdorff mass of an actual normal graph

The horizontal inverse estimate and the forward Lipschitz estimate are derived
from the actual graph. The ambient set may be truncated or nonmeasurable, and
only its part in the displayed ball needs to belong to the graph image.
The exponent is any natural number; the geometric application uses `finrank P`.
All constants use Mathlib's diameter-normalized Hausdorff measure verbatim.
-/

open Set Metric MeasureTheory
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Submodule
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Horizontal distance does not increase when passing from normal-graph
points to their parameters. No regularity of the graph is required. -/
theorem normalGraph_parameter_dist_le
    (P : Submodule ℝ E) (q : E) (g : P → Pᗮ) (v w : P) :
    dist v w ≤ dist (q + (v : E) + (g v : E)) (q + (w : E) + (g w : E)) := by
  have hi : inner ℝ ((v - w : P) : E) ((g v - g w : Pᗮ) : E) = 0 :=
    P.inner_right_of_mem_orthogonal (v - w).property (g v - g w).property
  have hh := norm_add_sq_eq_norm_sq_add_norm_sq_real hi
  have heq : q + (v : E) + (g v : E) - (q + (w : E) + (g w : E)) =
      ((v - w : P) : E) + ((g v - g w : Pᗮ) : E) := by
    simp only [Submodule.coe_sub]
    abel
  simp only [dist_eq_norm, heq]
  simp only [Submodule.norm_coe] at hh
  nlinarith [norm_nonneg (v - w),
    norm_nonneg (((v - w : P) : E) + ((g v - g w : Pᗮ) : E)),
    sq_nonneg ‖g v - g w‖]

theorem lipschitzOnWith_normalGraph
    (P : Submodule ℝ E) (q : E) {g : P → Pᗮ} {U : Set P} {K : ℝ≥0}
    (hg : LipschitzOnWith K g U) :
    LipschitzOnWith (1 + K) (fun v : P => q + (v : E) + (g v : E)) U := by
  apply LipschitzOnWith.of_dist_le_mul
  intro v hv w hw
  have hg' : ‖g v - g w‖ ≤ (K : ℝ) * ‖v - w‖ := by
    simpa only [dist_eq_norm] using hg.dist_le_mul v hv w hw
  have heq : q + (v : E) + (g v : E) - (q + (w : E) + (g w : E)) =
      ((v - w : P) : E) + ((g v - g w : Pᗮ) : E) := by
    simp only [Submodule.coe_sub]
    abel
  simp only [dist_eq_norm, heq, NNReal.coe_add, NNReal.coe_one]
  calc
    ‖((v - w : P) : E) + ((g v - g w : Pᗮ) : E)‖ ≤
        ‖v - w‖ + ‖g v - g w‖ := by
      simpa only [Submodule.norm_coe] using
        norm_add_le ((v - w : P) : E) ((g v - g w : Pᗮ) : E)
    _ ≤ ‖v - w‖ + (K : ℝ) * ‖v - w‖ := add_le_add_right hg' _
    _ = (1 + (K : ℝ)) * ‖v - w‖ := by ring

variable [MeasurableSpace E] [BorelSpace E]

/-- Local graph mass, including arbitrary ambient truncations. The base-ball
radius is exactly the ambient radius because the horizontal inverse contracts.
Neither the truncated set nor the graph domain needs to be measurable. -/
theorem hausdorffMeasure_inter_ball_normalGraph_le
    (P : Submodule ℝ E) (q : E) {g : P → Pᗮ} {U : Set P} {K : ℝ≥0}
    (hg : LipschitzOnWith K g U) (k : ℕ) (v₀ : P) (s : ℝ) {T : Set E}
    (hT : T ∩ ball (q + (v₀ : E) + (g v₀ : E)) s ⊆
      (fun v : P => q + (v : E) + (g v : E)) '' U) :
    (Measure.hausdorffMeasure (k : ℝ) : Measure E)
        (T ∩ ball (q + (v₀ : E) + (g v₀ : E)) s) ≤
      ((1 + K : ℝ≥0) : ℝ≥0∞) ^ k *
        (Measure.hausdorffMeasure (k : ℝ) : Measure P) (ball v₀ s) := by
  let G : P → E := fun v => q + (v : E) + (g v : E)
  have hc : T ∩ ball (G v₀) s ⊆ G '' (U ∩ ball v₀ s) := by
    intro z hz
    obtain ⟨v, hv, rfl⟩ := hT hz
    exact ⟨v, ⟨hv, (normalGraph_parameter_dist_le P q g v v₀).trans_lt hz.2⟩, rfl⟩
  have hG : LipschitzOnWith (1 + K) G (U ∩ ball v₀ s) :=
    (lipschitzOnWith_normalGraph P q hg).mono inter_subset_left
  calc
    (Measure.hausdorffMeasure (k : ℝ) : Measure E) (T ∩ ball (G v₀) s) ≤
        (Measure.hausdorffMeasure (k : ℝ) : Measure E) (G '' (U ∩ ball v₀ s)) :=
      measure_mono hc
    _ ≤ ((1 + K : ℝ≥0) : ℝ≥0∞) ^ k *
        (Measure.hausdorffMeasure (k : ℝ) : Measure P) (U ∩ ball v₀ s) := by
      simpa only [ENNReal.rpow_natCast] using
        hG.hausdorffMeasure_image_le (d := (k : ℝ)) (Nat.cast_nonneg k)
    _ ≤ ((1 + K : ℝ≥0) : ℝ≥0∞) ^ k *
        (Measure.hausdorffMeasure (k : ℝ) : Measure P) (ball v₀ s) := by
      exact mul_le_mul_right (measure_mono inter_subset_right) _

end Submodule
