/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560WorldlineRebind
import RicciFlow.Bamler.Structure.Thm1560SlabRadiusVolumeProof
import RicciFlow.Bamler.Structure.Thm1528WindowFamilyExtensionProof
import RicciFlow.Bamler.Structure.Thm1528SublevelCoverProof
import RicciFlow.Bamler.Structure.RegularPartSliceEngineSetting
import DifferentialGeometry.Geometry.Curvature.DimensionOne.Flat

/-! # The slab radius is infinite in dimension one

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.60 (Claim 15.65), the child
`Thm1560SlabRadiusLargeDeltaStatement` of `thm1560Worldline_of_chartLeaves` at `n = 1`. For
`n ≠ 1` and `Δ = 4` the child is `thm1560SlabRadiusLargeDelta_four_of_ne_one`; `n = 1` is the
only case it misses (the binder `hbig1` of `thm1560Worldline_four_of_chartLeaves`).

## Proof

On a one-dimensional manifold the Riemann tensor vanishes identically
(`metricRm04At_eq_zero_of_finrank_le_one`, foundation), so every slab radius `selbrSlabRadius`
is `⊤` (`curvatureRadius_eq_top_of_flat`). For `z` at a negative time, the window `(t(z) - 1, 0)`
of a far tail of `φ ∘ ψ` has its `Setting` (`IsLimitRowSlabLimit.exists_setting_restrict` on the
subsequence `isLimitRowSlabLimit_subseq`), and `z` is the limit of a window family
(`selbr_exists_window_family_at`). Along it the slab radii (all `⊤`) tend to `r̃(z)` by the
window clause of `r̃`, so `r̃(z) = ⊤`. This holds for every `Δ`, without Assumption 15.6.

## Results

* `selbrSlabRadius_eq_top_of_finrank_le_one` — every slab radius is `⊤` in dimension `≤ 1`;
* `thm1560SlabRadiusLargeDelta_dimOne` — the child at `n = 1`, for every `Δ`;
* `thm1560SlabRadiusLargeDelta_dimOne_four` — the instance `hbig1`;
* `thm1560Worldline_four_of_chartLeaves'` — `thm1560Worldline_four_of_chartLeaves` with `hbig1`
  discharged.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Slab radii over a one-dimensional model are infinite**: the slab row is flat. -/
theorem selbrSlabRadius_eq_top_of_finrank_le_one [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{u} E Y) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (hE : Module.finrank ℝ E ≤ 1) (i : ℕ) (x : (Z i).M) (s : ℝ) :
    selbrSlabRadius Z R i x s = ⊤ := by
  unfold selbrSlabRadius
  refine curvatureRadius_eq_top_of_flat _ (fun s _ y => ?_) _ _
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  change metricRm04
    ((limitRowWindowNashSupportRow' Z id R 0 0 i).toNashSupportRow.solution.base.metric s) y = 0
  rw [metricRm04_apply]
  exact metricRm04At_eq_zero_of_finrank_le_one _ hE y

/-- **The slab radius `r̃` is `⊤` in dimension one**, for every `Δ`: the child
`Thm1560SlabRadiusLargeDeltaStatement` at `n = 1`. -/
theorem thm1560SlabRadiusLargeDelta_dimOne {Δ : ℕ} :
    Thm1560SlabRadiusLargeDeltaStatement.{u} E 1 Δ := by
  intro _ hn _ _ Y Z hlim φ R C hZ ψ Rad hRad z hz
  have hE : Module.finrank ℝ E ≤ 1 := hn.le
  set a : ℝ := (z.time : ℝ) - 1 with ha
  have hsw : (z.time : ℝ) ∈ Ioo a 0 := ⟨by linarith, hz⟩
  obtain ⟨N, hN⟩ :=
    IsLimitRowSlabLimit.exists_setting_restrict hlim (isLimitRowSlabLimit_subseq hZ hRad.1) a
  obtain ⟨hlt, hS⟩ := hN N le_rfl
  obtain ⟨X, hX0, hXc⟩ := selbr_exists_window_family_at hlt hS
    (limitRowWindowPoint Z (φ ∘ ψ) R N a z.time.2 hsw z.point)
  have hT := hRad.2 z a N hlt hS X (by rw [hX0]; rfl) hXc
  exact tendsto_nhds_unique hT (tendsto_const_nhds.congr fun k =>
    (selbrSlabRadius_eq_top_of_finrank_le_one Z R hE _ _ _).symm)

/-- **The binder `hbig1` of `thm1560Worldline_four_of_chartLeaves`** (`n = 1`, `Δ = 4`). -/
theorem thm1560SlabRadiusLargeDelta_dimOne_four :
    Thm1560SlabRadiusLargeDeltaStatement.{0} (EuclideanSpace ℝ (Fin 1)) 1 4 :=
  thm1560SlabRadiusLargeDelta_dimOne

/-- **The binder `h1560W` of the 2.16′ closers over the chart-transfer leaves, `hbig1`
discharged**: `thm1560Worldline_four_of_chartLeaves` with
`thm1560SlabRadiusLargeDelta_dimOne_four`. -/
theorem thm1560Worldline_four_of_chartLeaves'
    (htr : ∀ n : ℕ, Thm1560RowBallChartTransferStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hmass : ∀ n : ℕ, Thm1560BackwardCutoffMassStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hstar : ∀ (n : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))],
      NashRowStarCoverStatement'.{0} (EuclideanSpace ℝ (Fin n))) :
    ∀ n : ℕ, Thm1560WorldlineStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4 :=
  thm1560Worldline_four_of_chartLeaves htr thm1560SlabRadiusLargeDelta_dimOne_four hmass hstar

end RicciFlow.Bamler.Structure
