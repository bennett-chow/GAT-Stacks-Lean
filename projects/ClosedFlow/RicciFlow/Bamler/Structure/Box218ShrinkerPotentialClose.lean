/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.OrthonormalFrameFamilyProof
import RicciFlow.Bamler.Structure.Box218ChartHessPairingContSplit
import RicciFlow.Bamler.Structure.Box218ChartMetricRicciPairingContProof
import RicciFlow.Bamler.Structure.Box218ChartDefectPosProof
import RicciFlow.Bamler.Structure.Box218ChartVolumeLocalLowerProof
import RicciFlow.Bamler.Structure.Box218FlowDensityPosProof
import RicciFlow.Bamler.Structure.Box218RowWEntropyProof
import RicciFlow.Bamler.Structure.Box218RowSliceMeasureDensityProof

/-! # Box 2.18, R2 (shrinker potential): composition of the proved children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Theorem 2.18 (l.746–772), (2.19)
(l.748–752), proof via Theorem 15.69 (l.5581).

Composition only; nothing new is proved here.

Unconditional (hypothesis-free):

* (Dl-3) `box218ChartDefectLowerSemicont` from (Ls-1) `orthonormalFrameFamily`, (Ls-2a)
  `box218ChartRicciPairingCont`, (Ls-2b) `box218ChartHessPairingCont`, (Ls-2c)
  `box218ChartMetricPairingCont`.
* (Ae-2a) `box218ChartDefectLocalLower` from (Dl-3) and (Dl-4) `box218ChartDefectPos`.
* (Ae-2) `box218ChartDefectUpgrade` from (Ae-2a) and (Ae-2b) `box218ChartVolumeLocalLower`.

Over the open leaves only (the proved (A1-row-W) `box218RowWEntropy`, (F-m-ρ)
`box218RowSliceMeasureDensity`, (Ae-2) and (P1-a1) `box218FlowDensityPos` discharged):

* (A1-lim) `Box218RowNashTendstoStatement`: Bamler III Theorem 2.14 (N2), row Nash entropies
  converge to the limit Nash entropy.
* (F-a) `Box218ChartRowPullbackStatement`: chart pullback of the row slice integrands
  (Bamler II Theorem 9.31).
* (F-m-D) `Box218RowSolitonDefectJointMeasurableStatement`: the row soliton defect is jointly
  measurable on the slab (or (F-m) `Box218RowSliceDefectMeasurableStatement` in the `_sliceMeas`
  siblings).

The closers are (Ae-1) `box218LimitPerelmanDefectBound_of_openLeaves`, (P1-b)
`box218FlowSolitonAe_of_openLeaves` and R2 `box218ShrinkerPotential_of_openLeaves`.
-/

set_option autoImplicit false

namespace RicciFlow.Bamler.Structure

/-! ## Unconditional nodes -/

/-- **(Dl-3) `Box218ChartDefectLowerSemicontStatement`**, unconditionally: J491's glue over the
four proved children (Ls-1), (Ls-2a), (Ls-2b), (Ls-2c). -/
theorem box218ChartDefectLowerSemicont : Box218ChartDefectLowerSemicontStatement :=
  box218ChartDefectLowerSemicont_of_children orthonormalFrameFamily.{0, 0}
    box218ChartRicciPairingCont box218ChartHessPairingCont box218ChartMetricPairingCont

/-- **(Ae-2a) `Box218ChartDefectLocalLowerStatement`**, unconditionally: J486's glue over (Dl-3)
and (Dl-4). -/
theorem box218ChartDefectLocalLower : Box218ChartDefectLocalLowerStatement :=
  box218ChartDefectLocalLower_of_children box218ChartDefectLowerSemicont box218ChartDefectPos

/-- **(Ae-2) `Box218ChartDefectUpgradeStatement`**, unconditionally: J475's glue over (Ae-2a)
and (Ae-2b), with (P1-a1) proved. -/
theorem box218ChartDefectUpgrade : Box218ChartDefectUpgradeStatement :=
  box218ChartDefectUpgrade_of_localLowers box218ChartDefectLocalLower box218ChartVolumeLocalLower

/-! ## (Ae-1) over its open leaves -/

/-- **(Ae-1) `Box218LimitPerelmanDefectBoundStatement`** over the open leaves (A1-lim), (F-a) and
(F-m-D); (A1-row-W) and (F-m-ρ) are proved. -/
theorem box218LimitPerelmanDefectBound_of_openLeaves (hN : Box218RowNashTendstoStatement)
    (hF : Box218ChartRowPullbackStatement) (hD : Box218RowSolitonDefectJointMeasurableStatement) :
    Box218LimitPerelmanDefectBoundStatement :=
  box218LimitPerelmanDefectBound_of_fatouLeaves_density box218RowWEntropy hN hF
    box218RowSliceMeasureDensity hD

/-- **(Ae-1)** over (A1-lim), (F-a) and (F-m); (A1-row-W) is proved. -/
theorem box218LimitPerelmanDefectBound_of_openLeaves_sliceMeas
    (hN : Box218RowNashTendstoStatement) (hF : Box218ChartRowPullbackStatement)
    (hM : Box218RowSliceDefectMeasurableStatement) : Box218LimitPerelmanDefectBoundStatement :=
  box218LimitPerelmanDefectBound_of_fatouLeaves box218RowWEntropy hN hF hM

/-! ## (P1-b) over its open leaves -/

/-- **(P1-b) `Box218FlowSolitonAeStatement`** over (A1-lim), (F-a) and (F-m-D): (Ae-2) is
proved (`box218ChartDefectUpgrade`). -/
theorem box218FlowSolitonAe_of_openLeaves (hN : Box218RowNashTendstoStatement)
    (hF : Box218ChartRowPullbackStatement) (hD : Box218RowSolitonDefectJointMeasurableStatement) :
    Box218FlowSolitonAeStatement :=
  box218FlowSolitonAe_of_children (box218LimitPerelmanDefectBound_of_openLeaves hN hF hD)
    box218ChartDefectUpgrade

/-- **(P1-b)** over (A1-lim), (F-a) and (F-m). -/
theorem box218FlowSolitonAe_of_openLeaves_sliceMeas (hN : Box218RowNashTendstoStatement)
    (hF : Box218ChartRowPullbackStatement) (hM : Box218RowSliceDefectMeasurableStatement) :
    Box218FlowSolitonAeStatement :=
  box218FlowSolitonAe_of_children
    (box218LimitPerelmanDefectBound_of_openLeaves_sliceMeas hN hF hM) box218ChartDefectUpgrade

/-! ## R2 over its open leaves -/

/-- **(R2) `Box218ShrinkerPotentialStatement`** over the open leaves (A1-lim) Theorem 2.14 (N2),
(F-a) chart pullback and (F-m-D) joint measurability of the row defect. -/
theorem box218ShrinkerPotential_of_openLeaves (hN : Box218RowNashTendstoStatement)
    (hF : Box218ChartRowPullbackStatement) (hD : Box218RowSolitonDefectJointMeasurableStatement) :
    Box218ShrinkerPotentialStatement :=
  box218ShrinkerPotential_of_flowSolitonAe (box218FlowSolitonAe_of_openLeaves hN hF hD)

/-- **(R2)** over (A1-lim), (F-a) and (F-m). -/
theorem box218ShrinkerPotential_of_openLeaves_sliceMeas (hN : Box218RowNashTendstoStatement)
    (hF : Box218ChartRowPullbackStatement) (hM : Box218RowSliceDefectMeasurableStatement) :
    Box218ShrinkerPotentialStatement :=
  box218ShrinkerPotential_of_flowSolitonAe (box218FlowSolitonAe_of_openLeaves_sliceMeas hN hF hM)

end RicciFlow.Bamler.Structure
