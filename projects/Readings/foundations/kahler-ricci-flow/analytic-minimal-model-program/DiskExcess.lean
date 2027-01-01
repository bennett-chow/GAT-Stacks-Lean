/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.EigenvalueMean
import RicciFlow.Analysis.Elliptic.LeviMean

/-! # Passing the eigenvalue estimate through the disk test -/

open Filter MeasureTheory Set Complex
open scoped Topology ContDiff

namespace Real.LeviMean

variable {X Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
  {n : ℕ} {S : Set X} {d : LeviMean Y} {V : ℕ → Y → ℝ}
  {g : ℕ → X → Fin n → ℝ} {c l b : ℝ}

/-- The disk restrictions of the perturbed potential with its background
and a fixed reference primitive. The extra term in the mean excess tends
to zero on this disk. Only c must be shared across the patch. -/
def HasResolvedDisk (d : LeviMean Y) (V : ℕ → Y → ℝ)
    (g : ℕ → X → Fin n → ℝ) (S : Set X) (c : ℝ) : Prop :=
  ∃ (ν : Measure Circle) (r : ℂ → ℝ) (e : ℕ → ℝ) (f : ℕ → ℂ → ℝ),
    IsProbabilityMeasure ν ∧ ν.IsMulRightInvariant ∧ ContDiff ℝ ∞ r ∧
    c * d.scale ≤ (∫ i : Circle, r i ∂ν) - r 0 ∧ Tendsto e atTop (𝓝 0) ∧
    ∀ j, ContinuousOn (V j) d.carrier ∧ ContDiff ℝ ∞ (f j) ∧
      (∫ i : Circle, f j i ∂ν) - f j 0 =
        (∫ y, V j y ∂d.μ) + d.background - V j d.center + e j ∧
      ∀ z : ℂ, ‖z‖ < 1 → ∃ x ∈ S, ∃ t : Fin n → ℝ, (∀ i, 0 ≤ t i) ∧
        diskLevi r z ≤ ∑ i, t i ∧ diskLevi (f j) z = ∑ i, g j x i * t i

/-- The margin l c is independent of the disk. The threshold index
can depend on both the disk and the allowed error. -/
theorem HasResolvedDisk.margin (disk : d.HasResolvedDisk V g S c) (hl : 0 < l)
    (hg : ∀ j, ∀ x ∈ S, ∀ i, g j x i ∈ Icc l b) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ j in atTop, ContinuousOn (V j) d.carrier ∧ V j d.center + l * c * d.scale ≤
      (∫ y, V j y ∂d.μ) + d.background + ε := by
  obtain ⟨ν, r, e, f, prob, inv, hr, scale, lim, all⟩ := disk
  filter_upwards [lim.eventually (gt_mem_nhds he)] with j hj
  obtain ⟨cv, hf, eq, axis⟩ := all j
  have excess := eigenvalue_mean hl (hg j) hf hr axis ν
  rw [eq] at excess
  refine ⟨cv, ?_⟩
  change e j < ε at hj
  linarith [mul_le_mul_of_nonneg_left scale hl.le]

end Real.LeviMean
