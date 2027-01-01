/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560RowGeometryClosed
import RicciFlow.Bamler.Structure.Thm1560RegularStarDischarged
import RicciFlow.Bamler.Structure.Thm1528WindowChildrenClosed
import RicciFlow.Bamler.Structure.Thm1528StarEmptyDimOneProof
import RicciFlow.Bamler.Structure.Thm1560BackwardNonSurvivorProof
import RicciFlow.Bamler.Structure.Thm1560NashConstancyProof
import RicciFlow.Bamler.Structure.Thm1560SurvivorTransportProof
import RicciFlow.Bamler.Structure.Thm1560LimitCutoffWrapper
import RicciFlow.Bamler.Structure.Thm1560WorldlineWiring
import RicciFlow.Bamler.Structure.NashSmallScalePrime
import RicciFlow.Bamler.Structure.NashNullAe
import RicciFlow.Bamler.Structure.NashRowPoleMass
import RicciFlow.Bamler.Structure.LimitRowRegularStarProved
import RicciFlow.Bamler.Structure.Thm1560RicciFlatAssembly
import RicciFlow.Bamler.Structure.LimitRowAlongRouteClosed
import RicciFlow.Bamler.Structure.WeakBckwdsFlatDevelopmentWARebind

/-! # Claim 15.65 (`Thm1560WorldlineStatement`) over its leaves

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.60, Claim 15.65
(`Cl_traj_dt_exist_unti_t_star`, l.5512–5572). Assembly glue only: no new statements.

`thm1560Worldline_of_children'''` (`Thm1560RowGeometryClosed.lean`) is rebound as follows.

* `Thm1560RicciFlatStatement` (`thm1560RicciFlat_of_glue_star` over the proved gluing
  `limitRowSpacetimeGlueAlong` and `ℛ ⊆ ℛ*`, `limitRowRegularStar`) and
  `Thm1560KernelIdentityStatement` (`thm1560KernelIdentity`) are proved.
* Local survival: `thm1560LocalSurvival_closed` with the proved window radius
  (`thm1560WindowRadius`), radius selection (`thm1528RadiusSelection`) and Theorem 15.28(a) at
  `Δ = 4`, which is unconditional in every dimension (`thm1528Cover_four`: `n ≥ 2` by
  `thm1528Cover_of_pole_le` with `limitRowWindowRadiusTransfer`, `n = 1` by
  `thm1528Cover_dimOne`, `n = 0` vacuous).
* Nash constancy: `thm1560NashConstancy_of_children` with the proved survivor transport and the
  non-survivor null child from `thm1560NonSurvivorNull_of_cover`, whose cutoff child is
  `thm1560LimitCutoff_closed` over `Thm1560LimitRadiusStatement` and the proved smoothing step.
* Theorem 15.45(c) on the limit: `thm1560SmallScaleNash_of_windowSmallScale` over the window form,
  which is `nashTransferSmallScale'_of_children` over the proved lower bound and
  `nashSmallScaleNullAe'_of_children` (proved pole mass, open `NashRowStarCoverStatement'`).

Remaining leaves: `Thm1560LimitRadiusStatement E n 4`, `Thm1560BackwardCutoffMassStatement E n 4`
and `NashRowStarCoverStatement' E`. The limit radius is further reduced
(`thm1560LimitRadius_of_chartTransfer`) to `Thm1560RowBallChartTransferStatement E` and, at
`Δ = 4`, the large-`Δ` slab-radius child in dimension one only
(`thm1560Worldline_four_of_chartLeaves`).
-/

set_option autoImplicit false
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Theorem 15.28(a) at `Δ = 4` in every dimension**, unconditionally: for `n ≥ 2` through the
pole-truncated Proposition 15.26 (`thm1528Cover_of_pole_le`, `4 ≤ n + 2`) with the proved radius
transfer, for `n = 1` by `thm1528Cover_dimOne`, and for `n = 0` vacuously
(`NeZero (finrank E)` with `finrank E = 0`). -/
theorem thm1528Cover_four {n : ℕ} : Thm1528CoverStatement.{u} E n 4 := by
  rcases n with _ | _ | n
  · intro hne hn
    exact absurd hn (NeZero.ne _)
  · exact thm1528Cover_dimOne
  · exact thm1528Cover_of_pole_le (by omega) limitRowWindowRadiusTransfer

/-- **Local two-sided survival (Claim 15.65) at `Δ = 4`**, unconditionally:
`thm1560LocalSurvival_closed` with the proved window radius, radius selection and
`thm1528Cover_four`. -/
theorem thm1560LocalSurvival_four {n : ℕ} : Thm1560LocalSurvivalStatement.{u} E n 4 :=
  thm1560LocalSurvival_closed thm1560WindowRadius thm1528Cover_four thm1528RadiusSelection

/-- **Nash constancy along worldlines over Theorem 15.28(a) and the two cutoff leaves.** The
survivor transport is proved (`thm1560SurvivorTransport`); non-survivors are null by
`thm1560NonSurvivorNull_of_cover` with the proved radius selection and the limit cutoff
`thm1560LimitCutoff_closed` (over `hrad` and the proved smoothing step). -/
theorem thm1560NashConstancy_of_leaves {n Δ : ℕ} (hcov : Thm1528CoverStatement.{u} E n Δ)
    (hrad : Thm1560LimitRadiusStatement.{u} E n Δ)
    (hmass : Thm1560BackwardCutoffMassStatement.{u} E n Δ) :
    Thm1560NashConstancyStatement.{u} E n Δ :=
  thm1560NashConstancy_of_children
    (thm1560NonSurvivorNull_of_cover hcov thm1528RadiusSelection
      (thm1560LimitCutoff_closed hrad thm1560CutoffSmoothing) hmass)
    thm1560SurvivorTransport

/-- **Theorem 15.45(c) on the limit flow over the primed `𝒮*` cover of the given sequence**
(Theorem 15.28(a), primed rows): the window form `NashTransferSmallScaleStatement'` from the
proved lower bound and `nashSmallScaleNullAe'_of_children` with the proved pole mass. -/
theorem thm1560SmallScaleNash_of_rowStarCover {n Δ : ℕ}
    (hstar : ∀ [NeZero (Module.finrank ℝ E)], NashRowStarCoverStatement'.{u} E) :
    Thm1560SmallScaleNashStatement.{u} E n Δ :=
  thm1560SmallScaleNash_of_windowSmallScale fun {_} =>
    nashTransferSmallScale'_of_children (nashSmallScaleNullAe'_of_children nashRowPoleMass' hstar)
      (nashSmallScaleLowerBound'_proved E)

/-- **Claim 15.65 at any `Δ` over Theorem 15.28(a) and the three leaves.** -/
theorem thm1560Worldline_of_coverLeaves {n Δ : ℕ} (hcov : Thm1528CoverStatement.{u} E n Δ)
    (hrad : Thm1560LimitRadiusStatement.{u} E n Δ)
    (hmass : Thm1560BackwardCutoffMassStatement.{u} E n Δ)
    (hstar : ∀ [NeZero (Module.finrank ℝ E)], NashRowStarCoverStatement'.{u} E) :
    Thm1560WorldlineStatement.{u} E n Δ :=
  thm1560Worldline_of_children'''
    (thm1560RicciFlat_of_glue_star limitRowSpacetimeGlueAlong (limitRowRegularStar E))
    thm1560KernelIdentity (thm1560NashConstancy_of_leaves hcov hrad hmass)
    (thm1560LocalSurvival_closed thm1560WindowRadius hcov thm1528RadiusSelection)
    (thm1560SmallScaleNash_of_rowStarCover hstar)

/-- **Claim 15.65 (`Thm1560WorldlineStatement`) at `Δ = 4` over its leaves**: the limit radius
of Lemma 15.27(a) (`hrad`), the backward cutoff mass bound (`hmass`) and the primed `𝒮*` cover
of the given sequence (`hstar`). Local survival, Ricci flatness, the kernel identity, the survivor
transport and Theorem 15.28(a) at `Δ = 4` are proved. -/
theorem thm1560Worldline_of_leaves {n : ℕ} (hrad : Thm1560LimitRadiusStatement.{u} E n 4)
    (hmass : Thm1560BackwardCutoffMassStatement.{u} E n 4)
    (hstar : ∀ [NeZero (Module.finrank ℝ E)], NashRowStarCoverStatement'.{u} E) :
    Thm1560WorldlineStatement.{u} E n 4 :=
  thm1560Worldline_of_coverLeaves thm1528Cover_four hrad hmass hstar

/-- **The binder `h1560W` of the 2.16′ closers** (`∀ n, Thm1560WorldlineStatement (ℝⁿ) n 4`)
over the three leaves in every dimension. -/
theorem thm1560Worldline_four_of_leaves
    (hrad : ∀ n : ℕ, Thm1560LimitRadiusStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hmass : ∀ n : ℕ, Thm1560BackwardCutoffMassStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hstar : ∀ (n : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))],
      NashRowStarCoverStatement'.{0} (EuclideanSpace ℝ (Fin n))) :
    ∀ n : ℕ, Thm1560WorldlineStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4 :=
  fun n => thm1560Worldline_of_leaves (hrad n) (hmass n) (hstar n)

/-! ## The limit radius at `Δ = 4` over the row-ball chart transfer -/

/-- **Lemma 15.27(a) on the limit (`Thm1560LimitRadiusStatement`) over the row-ball chart
transfer and the large-`Δ` slab-radius child**: `thm1560LimitRadius_of_children` with the five
proved property children, the superlevel child from `htr` and the volume child from `hbig`
(as in `thm1560LimitCutoff_of_chartTransfer` at `Δ = 2`). -/
theorem thm1560LimitRadius_of_chartTransfer {n Δ : ℕ}
    (htr : Thm1560RowBallChartTransferStatement.{u} E)
    (hbig : Thm1560SlabRadiusLargeDeltaStatement.{u} E n Δ) :
    Thm1560LimitRadiusStatement.{u} E n Δ :=
  thm1560LimitRadius_of_children thm1560SlabRadiusPos thm1560SlabRadiusContinuous
    (thm1560SlabRadiusSliceLipschitz_of_continuous thm1560SlabRadiusContinuous)
    (thm1560SlabRadiusTime_of_continuous thm1560SlabRadiusContinuous)
    thm1560SlabRadiusUnscathed
    (thm1560SlabRadiusSuperlevel_of_volume (thm1560SlabRadiusSuperlevelVolume_closed htr))
    (thm1560SlabRadiusVolume_closed hbig)

/-- **The large-`Δ` slab-radius child at `Δ = 4` away from dimension one**: vacuous, since
`n + 2 < 4` forces `n ≤ 1` and `n = finrank E ≠ 0`. -/
theorem thm1560SlabRadiusLargeDelta_four_of_ne_one {n : ℕ} (hn1 : n ≠ 1) :
    Thm1560SlabRadiusLargeDeltaStatement.{u} E n 4 := by
  intro _ hn _ hΔ
  have h0 := NeZero.ne (Module.finrank ℝ E)
  omega

/-- **Claim 15.65 at `Δ = 4` over the chart-transfer leaves**: `thm1560Worldline_of_leaves` with
the limit radius from `thm1560LimitRadius_of_chartTransfer`. -/
theorem thm1560Worldline_of_chartLeaves {n : ℕ}
    (htr : Thm1560RowBallChartTransferStatement.{u} E)
    (hbig : Thm1560SlabRadiusLargeDeltaStatement.{u} E n 4)
    (hmass : Thm1560BackwardCutoffMassStatement.{u} E n 4)
    (hstar : ∀ [NeZero (Module.finrank ℝ E)], NashRowStarCoverStatement'.{u} E) :
    Thm1560WorldlineStatement.{u} E n 4 :=
  thm1560Worldline_of_leaves (thm1560LimitRadius_of_chartTransfer htr hbig) hmass hstar

/-- **The large-`Δ` slab-radius child at `Δ = 4` in every dimension, from dimension one**:
`thm1560SlabRadiusLargeDelta_four_of_ne_one` for `n ≠ 1`. -/
theorem thm1560SlabRadiusLargeDelta_four_of_dimOne
    (hbig1 : Thm1560SlabRadiusLargeDeltaStatement.{0} (EuclideanSpace ℝ (Fin 1)) 1 4) :
    ∀ n : ℕ, Thm1560SlabRadiusLargeDeltaStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4 := by
  intro n
  by_cases h : n = 1
  · subst h
    exact hbig1
  · exact thm1560SlabRadiusLargeDelta_four_of_ne_one h

/-- **The binder `h1560W` of the 2.16′ closers over the chart-transfer leaves**: the row-ball
chart transfer in every dimension, the large-`Δ` slab-radius child at `n = 1` only, the backward
cutoff mass and the primed `𝒮*` cover. -/
theorem thm1560Worldline_four_of_chartLeaves
    (htr : ∀ n : ℕ, Thm1560RowBallChartTransferStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hbig1 : Thm1560SlabRadiusLargeDeltaStatement.{0} (EuclideanSpace ℝ (Fin 1)) 1 4)
    (hmass : ∀ n : ℕ, Thm1560BackwardCutoffMassStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hstar : ∀ (n : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))],
      NashRowStarCoverStatement'.{0} (EuclideanSpace ℝ (Fin n))) :
    ∀ n : ℕ, Thm1560WorldlineStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4 :=
  fun n => thm1560Worldline_of_chartLeaves (htr n)
    (thm1560SlabRadiusLargeDelta_four_of_dimOne hbig1 n) (hmass n) (hstar n)

end RicciFlow.Bamler.Structure
