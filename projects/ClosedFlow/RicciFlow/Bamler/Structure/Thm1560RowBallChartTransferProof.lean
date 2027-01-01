/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560RowCentreVaryingProof
import RicciFlow.Bamler.Structure.Thm1560SlabRadiusDimOneProof

/-! # The row-ball chart transfer `htr`, closed

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_tdrrm` (h), l.4862–4864,
with `Lem_tdrrm` (a), (g) and Bamler II, Theorem 9.31 (journal Theorem 9.21).

`thm1560RowBallChartTransfer` proves the frozen `Thm1560RowBallChartTransferStatement`
(`Thm1560RowBallSharpProof.lean`) with no children, by composing existing proved reductions:

* `thm1560RowBallChartTransfer_of_convergenceMaps` (`Thm1560RowSliceChartMapsProof.lean`):
  `htr` over the convergence-maps child B1 (the slice-chart neighbourhood child A is the proved
  `thm1560RowSliceChartNbhd`; the `lipschitz`, `nest` fields come from the generic
  `locallyLipschitz_of_metric_upper_on_opens`, `ball_subset_image_of_metric_lower_center`; the
  `volume_le` field from `SliceChartTransfer.volume_le`);
* `thm1560RowSliceChartConvergenceMaps_of_centre` (`Thm1560RowSliceChartConvergenceMapsProof.lean`):
  B1 over the varying-time centre child B1b (B1a is the proved `thm1560RowSliceSlabMetric`);
* `thm1560RowCentreVarying` (`Thm1560RowCentreVaryingProof.lean`): B1b, with no children.

`thm1560Worldline_four_of_massStar` discharges the binder `htr` of
`thm1560Worldline_four_of_chartLeaves'`.
-/

set_option autoImplicit false
noncomputable section
universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The row-ball chart transfer** (`htr`, Bamler III l.4862–4864, Bamler II Theorem 9.31),
with no children: `thm1560RowBallChartTransfer_of_convergenceMaps` over
`thm1560RowSliceChartConvergenceMaps_of_centre thm1560RowCentreVarying`. -/
theorem thm1560RowBallChartTransfer : Thm1560RowBallChartTransferStatement.{u} E :=
  thm1560RowBallChartTransfer_of_convergenceMaps
    (thm1560RowSliceChartConvergenceMaps_of_centre thm1560RowCentreVarying)

/-- **`htr` in every Euclidean dimension**, the form bound by
`thm1560Worldline_four_of_chartLeaves'`. -/
theorem thm1560RowBallChartTransfer_euclidean :
    ∀ n : ℕ, Thm1560RowBallChartTransferStatement.{0} (EuclideanSpace ℝ (Fin n)) :=
  fun _ => thm1560RowBallChartTransfer

/-- **The binder `h1560W` of the 2.16′ closers over `hmass` and `hstar` only**:
`thm1560Worldline_four_of_chartLeaves'` with `htr` discharged by
`thm1560RowBallChartTransfer_euclidean`. -/
theorem thm1560Worldline_four_of_massStar
    (hmass : ∀ n : ℕ, Thm1560BackwardCutoffMassStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hstar : ∀ (n : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))],
      NashRowStarCoverStatement'.{0} (EuclideanSpace ℝ (Fin n))) :
    ∀ n : ℕ, Thm1560WorldlineStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4 :=
  thm1560Worldline_four_of_chartLeaves' thm1560RowBallChartTransfer_euclidean hmass hstar

end RicciFlow.Bamler.Structure
