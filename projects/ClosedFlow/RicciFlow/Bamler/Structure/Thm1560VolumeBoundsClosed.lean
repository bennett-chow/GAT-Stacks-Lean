/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowRegularStarClosed
import RicciFlow.Bamler.Structure.Thm1560RowPStarVolumeLimitProof
import RicciFlow.Bamler.Structure.Thm1560LimitPStarVolumeProof
import RicciFlow.Bamler.Structure.Thm1560PStarSliceVolumeProof
import RicciFlow.Bamler.Structure.Thm1560SlabRadiusVolumeProof
import RicciFlow.Bamler.Structure.Thm1560SlabSublevelCoverProof
import RicciFlow.Bamler.Structure.Thm1560SuperlevelVolumeProof
import RicciFlow.Bamler.Structure.Thm1560NashBallVolumeProof
import RicciFlow.Bamler.Structure.Thm1560NashBallKidsProof
import RicciFlow.Bamler.Structure.Thm1560RowBallTransferProof
import RicciFlow.Bamler.Structure.Thm1560RowBallSharpProof

/-! # Theorem 15.60: the volume bounds, composed

Bamler III, arXiv:2009.03243v2, Lemma 15.9(b) (`Lem_limit_HK_bound`) and Lemma 15.27(a)
(`Lem_eta_r_on_RR`, l.4954–4958). Compositions of the proved pieces:

* `thm1560LimitPStarVolume`: Lemma 15.9(b), unconditionally (it carries `ℛ ⊆ ℛ*` as its own
  premise);
* the `P*` cell and slice bounds over the primed small-scale Nash lower bound alone, through
  `limitRowRegularStar_of_lowerBound`;
* Lemma 15.27(a) (`Thm1560SlabRadiusVolumeStatement`) over the lower bound and the large-`Δ`
  child;
* the superlevel volume child over the lower bound and the row ball chart transfer.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Lemma 15.9(b) on limit rows, unconditionally** (premise `ℛ ⊆ ℛ*` built in). -/
theorem thm1560LimitPStarVolume : Thm1560LimitPStarVolumeStatement.{u} E :=
  thm1560LimitPStarVolume_of_children thm1560RowPStarVolumeLimit

/-- The `P*` cell slice-volume bound over the small-scale Nash lower bound. -/
theorem thm1560PStarCellSliceVolume_of_lowerBound
    (hlow : ∀ [NeZero (Module.finrank ℝ E)], NashSmallScaleLowerBoundStatement'.{u} E) :
    Thm1560PStarCellSliceVolumeStatement.{u} E :=
  thm1560PStarCellSliceVolume_of_children (limitRowRegularStar_of_lowerBound E hlow)
    thm1560LimitPStarVolume

/-- Finiteness of `P*` slice volumes over the small-scale Nash lower bound. -/
theorem thm1560PStarSliceVolumeFinite_of_lowerBound
    (hlow : ∀ [NeZero (Module.finrank ℝ E)], NashSmallScaleLowerBoundStatement'.{u} E) :
    Thm1560PStarSliceVolumeFiniteStatement.{u} E :=
  thm1560PStarSliceVolumeFinite_of_children (limitRowRegularStar_of_lowerBound E hlow)
    thm1560LimitPStarVolume

/-- **Lemma 15.27(a)** over the small-scale Nash lower bound and the large-`Δ` child. -/
theorem thm1560SlabRadiusVolume_of_lowerBound {n Δ : ℕ}
    (hbig : Thm1560SlabRadiusLargeDeltaStatement.{u} E n Δ)
    (hlow : ∀ [NeZero (Module.finrank ℝ E)], NashSmallScaleLowerBoundStatement'.{u} E) :
    Thm1560SlabRadiusVolumeStatement.{u} E n Δ :=
  thm1560SlabRadiusVolume_of_children (thm1560SlabRadiusSublevelCover n Δ) hbig
    (thm1560PStarCellSliceVolume_of_lowerBound hlow)

/-- The superlevel volume child over the small-scale Nash lower bound and the row ball chart
transfer (Theorem 9.31 near a compact ball). -/
theorem thm1560SlabRadiusSuperlevelVolume_of_lowerBound
    (hlow : ∀ [NeZero (Module.finrank ℝ E)], NashSmallScaleLowerBoundStatement'.{u} E)
    (hc : Thm1560RowBallChartTransferStatement.{u} E) :
    Thm1560SlabRadiusSuperlevelVolumeStatement.{u} E :=
  thm1560SlabRadiusSuperlevelVolume_of_children (thm1560PStarSliceVolumeFinite_of_lowerBound hlow)
    (thm1560NashFloorBallVolume_of_children thm1560WindowRadiusFrequent
      (thm1560RowBallVolumeLimit_of_sharp (limitRowRegularStar_of_lowerBound E hlow)
        (thm1560RowBallSharpTransfer_of_chartTransfer hc)))

end RicciFlow.Bamler.Structure
