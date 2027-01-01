/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitCentreChartProof
import RicciFlow.Bamler.Structure.CentredLimitCentreSubconvergeProof
import RicciFlow.Bamler.Structure.LimitRowRegularScaleSliceVarying

/-! # Child 2 of the chart child of the Claim of `Lem_improve_rrm_10`: the dimension, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, the Claim
(TeX line 7112); Bamler II Definition 9.30, Theorem 9.31(a), Lemma 9.23.

`centredLimitCentreDim` proves the frozen `CentredLimitCentreDimStatement`
(`CentredLimitCentreChartProof.lean`) outright, by route (a) of its docstring:

* the floors at age `a = 1/2` at every centre (`CentredPastRows.limitRow_centre_floor`: the
  radius floor from `CentredPastRows.radius` and the kernel-potential floor from the diagonal
  Harnack bound) feed the proved, hypothesis-free `limitRowRegularScaleLimitSlice'`
  (`LimitRowRegularScaleSliceVarying.lean`) with `s ≡ 1/2` along the given `κ`;
* the convergence predicate `LimitRowAlongPointsConverge` has the body of
  `CentredLimitPointsConverge`, so the witness passes after rewriting `-(1/2) = -1/2`;
* `SliceManifold.mem_range_coe_iff` turns `x∞ ∈ ℛ_{-1/2}` into a regular chart `c` with
  `-1/2 ∈ c.openTimes ⊆ c.times`, `dim c = dim E = 4` and `c(a, -1/2) = x∞`.

No `hCharts`, Prop 17.3, Cor 17.2 frontier, `Unif`, `hOther`, `hBoot`, Nash transfer,
`NoncollapsedRFLimit*` statement, `ℛ = ℛ*`, `Box210NullEvery`, fixed-time nullity,
`prop161_frontier`, `cor162_canonical_frontier`, `CentredPastRadiusFloor`,
`WindowCurvatureBound`, `Enlarged*` or `CurvatureDecay` input is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child 2 of the chart child of the Claim, proved** (Bamler III line 7112; Bamler II
Definition 9.30, Theorem 9.31(a)): every within-`C` limit `x∞` of the centres `(pᵢ, zᵢ)` along
`φ ∘ κ` is the point at time `-1/2` of a regular chart of `R` of dimension `4`. -/
theorem centredLimitCentreDim : CentredLimitCentreDimStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ xinf hx
  obtain ⟨ρ, hρ, hfl⟩ := h.limitRow_centre_floor Y hent
  obtain ⟨xs, hxs, hc⟩ := hx
  have hmem := limitRowRegularScaleLimitSlice' (E := E) Y (h.limitRow Y hent)
    (h.limitRow_tolerance_tendsto Y hent) φ R C hlim (1 / 2) (by norm_num) ρ hρ κ hκ
    (fun _ => 1 / 2) tendsto_const_nhds (fun k => p (φ (κ k))) (fun k => hfl (φ (κ k))) xinf
    ⟨xs, fun n => ⟨(hxs n).1.trans (by norm_num), (hxs n).2⟩, hc⟩
  obtain ⟨c, ⟨hop, hd⟩, a, hca⟩ := MetricFlow.SliceManifold.mem_range_coe_iff.1 hmem
  have hneg : (-(1 / 2) : ℝ) = -1 / 2 := by norm_num
  have ht : (-1 / 2 : ℝ) ∈ c.times := hneg ▸ hop.1
  refine ⟨c, a, ht, hd.trans hdim, Eq.trans ?_ hca⟩
  exact congrArg (fun s' => c.toSpaceTime (a, s')) (Subtype.ext hneg.symm)

end RicciFlow.Bamler.Structure
