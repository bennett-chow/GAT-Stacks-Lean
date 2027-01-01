/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.SectionChart

/-! # Compact bounds for the smoothing in one divisor chart -/

open Metric Set Filter
open scoped Topology

namespace MeasureTheory

variable {Z ι : Type*} [TopologicalSpace Z] [Fintype ι]
  {u : Z → ℝ} {ρ : ι → Z → ℝ} {a : ι → ℝ}
  {d : ℕ} {φ : (Fin d → ℂ) → Z} {α : Fin d → ℝ}

/-- The same upper bound works at every parameter. The only pointwise
limit needed here is that of the positive coefficient. -/
theorem IsDivisorChart.bounds (chart : IsDivisorChart ρ a φ α)
    (data : HasDivisorWeights u ρ a) {δ : ℕ → ℝ}
    (hs : ∀ j, δ j ∈ Icc 0 1) (ht : Tendsto δ atTop (𝓝 0)) :
    ∃ (m M : Fin d → ℝ) (A : ℝ), (∀ i, 0 < m i) ∧ 0 ≤ A ∧
    ∀ᵐ z ∂polydiskArea (Fin d), ∃ (w : Fin d → ℝ) (U : ℕ → ℝ) (v : ℝ),
      (∀ i, w i ∈ Icc (m i) (M i)) ∧ (∀ j, U j ∈ Ioc 0 A) ∧ 0 < v ∧
      Tendsto U atTop (𝓝 v) ∧
      sectionVolume u ρ a 0 (φ z) = v * ∏ i, (w i * ‖z i‖ ^ 2) ^ α i ∧
      ∀ j, sectionVolume u ρ a (δ j) (φ z) =
        U j * ∏ i, (w i * ‖z i‖ ^ 2 + δ j) ^ α i := by
  obtain ⟨w, U, cw, pw, cu, pu, eq⟩ := chart.split data
  let K := closedBall (0 : Fin d → ℂ) 1
  have ck : IsCompact K := isCompact_closedBall _ _
  have ne : K.Nonempty := ⟨0, mem_closedBall_self zero_le_one⟩
  have zt : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  choose x hx low using fun i => ck.exists_isMinOn ne (cw i)
  choose y _ up using fun i => ck.exists_isMaxOn ne (cw i)
  obtain ⟨p, hp, top⟩ := (ck.prod isCompact_Icc).exists_isMaxOn
    (ne.prod ⟨0, zt⟩) cu
  refine ⟨fun i => w i (x i), fun i => w i (y i), U p, fun i => pw i _ (hx i),
    (pu p hp).le, ?_⟩
  filter_upwards [ae_polydisk_area] with z nz
  have mem : z ∈ K := by
    rw [show K = closedBall 0 1 from rfl, mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => (nz i).2.le
  refine ⟨fun i => w i z, fun j => U (z, δ j), U (z, 0), fun i => ⟨low i mem, up i mem⟩,
    fun j => ⟨pu _ ⟨mem, hs j⟩, top ⟨mem, hs j⟩⟩, pu _ ⟨mem, zt⟩, ?_,
    by simpa only [add_zero] using eq z mem 0 zt, fun j => eq z mem _ (hs j)⟩
  exact (cu _ ⟨mem, zt⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_const_nhds.prodMk_nhds ht, Eventually.of_forall fun j => ⟨mem, hs j⟩⟩)

end MeasureTheory
