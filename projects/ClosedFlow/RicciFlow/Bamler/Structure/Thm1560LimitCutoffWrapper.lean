/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560RegularStarDischarged
import RicciFlow.Bamler.Structure.Thm1560RowGeometryClosed
import RicciFlow.Bamler.Structure.Thm1560SlabRadiusContinuityClosed
import RicciFlow.Bamler.Structure.Thm1560SlabRadiusFloorProof
import RicciFlow.Bamler.Structure.SpacetimeChartSmoothingProof
import RicciFlow.Bamler.Structure.Thm1560CutoffSmoothingChildren
import RicciFlow.Bamler.Structure.Thm1560RowBallSharpProof

/-! # Lemma 15.27 on the limit at `Δ = 2`, over the row-ball chart transfer

Bamler III, arXiv:2009.03243v2, Theorem 15.60 (proof, Claim 15.65), using Lemma 15.16
(`Lem_tdrrm`) and Lemma 15.27 (`Lem_eta_r_on_RR`). This file wires the proved children:

* `thm1560CutoffSmoothing`: the smoothing step of Lemma 15.27(b), unconditional.
* `thm1560SlabRadiusLargeDelta_two`: the large-`Δ` child at `Δ = 2`, vacuous since
  `n + 2 < 2` fails.
* `thm1560LimitCutoff_of_chartTransfer`: `Thm1560LimitCutoffStatement E n 2` over the single
  open child `Thm1560RowBallChartTransferStatement`.
-/

set_option autoImplicit false
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The smoothing step of Lemma 15.27(b)** (Bamler III, l.4980), unconditional. -/
theorem thm1560CutoffSmoothing : Thm1560CutoffSmoothingStatement.{u} :=
  thm1560CutoffSmoothing_of_children spacetimeLipschitzSmoothing smoothGradientTimeBoundsComp

/-- **The large-`Δ` slab-radius child at `Δ = 2`**: vacuous, since `n + 2 < 2` is false. -/
theorem thm1560SlabRadiusLargeDelta_two {n : ℕ} :
    Thm1560SlabRadiusLargeDeltaStatement.{u} E n 2 := by
  intro _ _ _ hΔ
  omega

/-- **Lemma 15.27 on the limit `R.flow` at `Δ = 2`** (Bamler III, `Lem_eta_r_on_RR`, l.4952),
over the row-ball chart transfer child. -/
theorem thm1560LimitCutoff_of_chartTransfer {n : ℕ}
    (htr : Thm1560RowBallChartTransferStatement.{u} E) :
    Thm1560LimitCutoffStatement.{u} E n 2 :=
  thm1560LimitCutoff_closed
    (thm1560LimitRadius_of_children thm1560SlabRadiusPos thm1560SlabRadiusContinuous
      (thm1560SlabRadiusSliceLipschitz_of_continuous thm1560SlabRadiusContinuous)
      (thm1560SlabRadiusTime_of_continuous thm1560SlabRadiusContinuous)
      thm1560SlabRadiusUnscathed
      (thm1560SlabRadiusSuperlevel_of_volume (thm1560SlabRadiusSuperlevelVolume_closed htr))
      (thm1560SlabRadiusVolume_closed thm1560SlabRadiusLargeDelta_two))
    thm1560CutoffSmoothing

end RicciFlow.Bamler.Structure
