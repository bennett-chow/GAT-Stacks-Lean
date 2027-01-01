/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoConeSameChartsFillCapture
import RicciFlow.Bamler.Structure.CodimTwoConeSameChartsFillMetric

/-! **OFF-ROUTE for Prop 16.1 (Lane C, 2026-11-30).** The same-chart transfers (Coord, Radial,
Metric, Exhaustion), their fills and `CodimTwoRegularChartStaticExtendUniformStatementGen` are
not on the Prop 16.1 route: `hConeLimG` is proved at a single age
(`codimTwoConeSliceLimitGen`, `Prop161Proved.lean`, via `codimTwoConeSliceLimitGen_of_singleAge`),
which needs no every-age family and no age propagation. Kept for reference; not deleted. -/

/-! # The unprimed same-chart transfers over the filled capture

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_eps_reg_codim_2`
(lines 5915–5935).

The coordinate, radial and metric transfer binders with the capture child replaced by its two
children `CodimTwoConeSameChartsAgeCaptureStatementGen` and
`CodimTwoRegularChartStaticExtendUniformStatementGen`
(`codimTwoConeSameChartsPatchCapture_of_children`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The coordinate transfer** over the at-age capture, the uniform static extension, the time
transport and the coordinate slice limits. -/
theorem codimTwoConeSameChartsCoordTransfer_of_fill {n : ℕ}
    (hage : CodimTwoConeSameChartsAgeCaptureStatementGen.{u} E n)
    (hext : CodimTwoRegularChartStaticExtendUniformStatementGen.{u} E n)
    (htrans : LimitRowSpacetimeSliceTransportStatement.{u} E)
    (hslice : ∀ j, CodimTwoConeSliceCoordLimitStatementGen.{u} E n j) :
    CodimTwoConeSameChartsCoordTransferStatementGen.{u} E n :=
  codimTwoConeSameChartsCoordTransfer_of_capture
    (codimTwoConeSameChartsPatchCapture_of_children hage hext) htrans hslice

/-- **The radial transfer** over the at-age capture, the uniform static extension, the time
transport and the radial slice limit. -/
theorem codimTwoConeSameChartsRadialTransfer_of_fill {n : ℕ}
    (hage : CodimTwoConeSameChartsAgeCaptureStatementGen.{u} E n)
    (hext : CodimTwoRegularChartStaticExtendUniformStatementGen.{u} E n)
    (htrans : LimitRowSpacetimeSliceTransportStatement.{u} E)
    (hslice : CodimTwoConeSliceRadialLimitStatementGen.{u} E n) :
    CodimTwoConeSameChartsRadialTransferStatementGen.{u} E n :=
  codimTwoConeSameChartsRadialTransfer_of_capture
    (codimTwoConeSameChartsPatchCapture_of_children hage hext) htrans hslice

/-- **The metric transfer** over the at-age capture, the uniform static extension, the varying
metric transport and the static limit metric. -/
theorem codimTwoConeSameChartsMetricTransfer_of_fill {n : ℕ}
    (hage : CodimTwoConeSameChartsAgeCaptureStatementGen.{u} E n)
    (hext : CodimTwoRegularChartStaticExtendUniformStatementGen.{u} E n)
    (hmet : LimitRowSpacetimeSliceMetricTransportStatement'.{u} E)
    (hstat : CodimTwoConeSliceMetricStaticStatementGen.{u} E n) :
    CodimTwoConeSameChartsMetricTransferStatementGen.{u} E n :=
  codimTwoConeSameChartsMetricTransfer_of_capture
    (codimTwoConeSameChartsPatchCapture_of_children hage hext) hmet hstat

end RicciFlow.Bamler.Structure
