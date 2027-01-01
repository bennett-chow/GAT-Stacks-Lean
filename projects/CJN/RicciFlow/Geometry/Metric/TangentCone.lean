/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.Geometry.Metric.PointedRescaling
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! Subsequential tangents with the CN arXiv v10 Section 2.1, equation (2.2), convention.
No uniqueness, cone structure or general tangent existence is built into the definition. -/

noncomputable section
open Set Filter Metric
open scoped Topology
namespace Metric

/-- Subsequential metric tangent, with the convention of CN (2.2).
No cone structure, existence or uniqueness is included in this definition. -/
def IsTangentCone {X : Type*} [mX : PseudoMetricSpace X] (p : X)
    {Y : Type*} [PseudoMetricSpace Y] (q : Y) : Prop :=
  ∃ r : ℕ → ℝ, ∃ hr : ∀ n, 0 < r n,
    Tendsto r atTop (𝓝 0) ∧
      @TendstoPointedGromovHausdorff (fun _ => X)
        (fun n => mX.rescale (r n)⁻¹ (inv_pos.mpr (hr n))) (fun _ => p) Y _ q
end Metric

namespace Metric
open Filter
open scoped Topology

/-- A real normed space, based anywhere, has itself based at zero as a subsequential tangent. -/
theorem isTangentCone_normedSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : E) : IsTangentCone p (0 : E) := by
  let r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hr : ∀ n, 0 < r n := fun n => by dsimp [r]; positivity
  refine ⟨r, hr, tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
  apply @tendstoPointedGromovHausdorff_of_isometries (fun _ => E)
    (fun n => (inferInstance : PseudoMetricSpace E).rescale (r n)⁻¹ (inv_pos.mpr (hr n)))
    (fun _ => p) E inferInstance (0 : E) (fun n x => (r n)⁻¹ • (x - p))
  · intro n
    apply (@isometry_iff_dist_eq E E
      ((inferInstance : PseudoMetricSpace E).rescale (r n)⁻¹ (inv_pos.mpr (hr n)))
      inferInstance _).mpr
    intro x y
    change dist ((r n)⁻¹ • (x - p)) ((r n)⁻¹ • (y - p)) = (r n)⁻¹ * dist x y
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hr n)), dist_sub_right]
  · intro n
    simp
  · intro n y
    refine ⟨r n • y + p, ?_⟩
    simp [smul_smul, (hr n).ne']
end Metric
