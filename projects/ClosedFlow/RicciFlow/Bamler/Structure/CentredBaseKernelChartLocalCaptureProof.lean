/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredBaseKernelChartTimeShiftChildren
import RicciFlow.Bamler.Structure.CentredBaseKernelChartSliceIdentification
import RicciFlow.Bamler.Structure.CentredBaseKernelChartLimitIdentify

/-! # The local capture child of the time shift, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7123–7125; Bamler II, arXiv:2008.09298v2, Definition 6.10 and Theorem 9.31(c).

`centredBaseKernelChartLocalCapture` proves `CentredBaseKernelChartLocalCaptureStatement`
(`CentredBaseKernelChartTimeShiftChildren.lean`), with no open child.

*Route.* `centredLimitPointsConverge_chart_capture` gives `r > 0` for the chart point
`c₁(y₁, s)`: row points eventually `r`-close to row points converging to `c₁(y₁, s)` converge
only to points `c₁(y', s)` (a parabolic ball about `c₁(y₁, s)` lies in the open chart image, and
the past kernels of the two limits are `W₁`-within `r`). Equicontinuity of the slice charts
(`SliceConvergence.exists_open_edist_chart_lt`) gives a neighbourhood `U` of `x` whose chart
points are eventually `r`-close to those of `x`. For `x' ∈ U ∩ K` the hypothesis at `x'` gives a
limit, which therefore is `c₁(y', s)`.

No `hBoot`, Box210 nullity, `Thm214Nash`, `NoncollapsedRFLimit*` consumer, all-`φ` or all-`Δ`
input, and no `ℛ = ℛ*`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The local capture child, proved** (`CentredBaseKernelChartLocalCaptureStatement`; see the
module docstring). -/
theorem centredBaseKernelChartLocalCapture :
    CentredBaseKernelChartLocalCaptureStatement.{u} E := by
  intro _ _ A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c s _ _ Lc K _ κ₁ hκ₁ hid x hx
    c₁ hs₁ y₁ hcv
  obtain ⟨r, hr, hcap⟩ := centredLimitPointsConverge_chart_capture hlim c₁ y₁ hs₁
  obtain ⟨U, hUo, hxU, hev⟩ := Lc.exists_open_edist_chart_lt x hr
  filter_upwards [hUo.mem_nhds hxU] with x' hx'U hx'K
  obtain ⟨c', hs', y'', hcv'⟩ := hid x' hx'K
  have h₀ := hcv id strictMono_id (fun _ => x) (fun _ => hx) tendsto_const_nhds
  have h₀' := hcv' id strictMono_id (fun _ => x') (fun _ => hx'K) tendsto_const_nhds
  have hj : Tendsto (fun n => κ (κ₁ (id n))) atTop atTop :=
    (hκ.comp (hκ₁.comp strictMono_id)).tendsto_atTop
  obtain ⟨y', hy'⟩ := hcap _ _ _ _ h₀ h₀' ((hj.eventually hev).mono fun n hn =>
    (riemannianEDistOf_comm _ _ _).le.trans (hn x' hx'U).le)
  refine ⟨y', fun ψ hψ xs hxsK hxs => ?_⟩
  rw [← hy']
  exact hcv' ψ hψ xs hxsK hxs

end RicciFlow.Bamler.Structure
