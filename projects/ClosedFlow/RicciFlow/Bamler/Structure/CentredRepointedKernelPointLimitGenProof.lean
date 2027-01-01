/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredBaseKernelFloorGenSplit
import RicciFlow.Bamler.Structure.RepointedKernelDensityPointLimitChildren

/-! # (BP-Gen) Change of basepoint at moving regular points, in dimension `n`, proved

Bamler II, arXiv:2008.09298v2, Theorem 9.31(c),(e) (`Thm_smooth_convergence`, l.5430) and
Definition 6.10; Bamler III, arXiv:2009.03243v2, proof of `Lem_improve_rrm_10`
(`SYNChangeBaseConv`, l.7123) and `Cor_RRstar_RR` (l.5264).

Target: `CentredRepointedKernelPointLimitStatementGen E n`
(`CentredBaseKernelFloorGenSplit.lean`, job J133).

**An adapter, not a port.** The `n = 4` closure `centredRepointedKernelPointLimit_of_density`
(`CentredRepointedKernelPointLimit.lean:136`) only instantiates the density statement
`RepointedKernelDensityPointLimitStatement`, which is stated for an arbitrary sequence of
`LimitRow`s (no `CentredPastRows`, no `E ≃ ℝ⁴`) and is proved by
`repointedKernelDensityPointLimit` (`RepointedKernelDensityPointLimitChildren.lean:342`). Here it
is instantiated at the dimension-`n` rows `h.pastLimitRow Y hent`, whose kernel is
`(h.pastPoleSource i).kernel` and whose pole time is `sᵢ + 1/2`, so the base point `(pᵢ, sᵢ)` sits
at shifted time `-1/2`. Neither the dimension `n` nor the splitting maps are read.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Bamler.Entropy
open Bamler Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **(BP-Gen) over the generic density statement.** The dimension-`n` rows are limit rows with
kernel `(h.pastPoleSource i).kernel` and pole time `sᵢ + 1/2`; the base points `(pᵢ, sᵢ)` sit at
shifted time `-1/2`. Port of `centredRepointedKernelPointLimit_of_density`. -/
theorem centredRepointedKernelPointLimitGen_of_density {n : ℕ}
    (hD : RepointedKernelDensityPointLimitStatement.{u} E) :
    CentredRepointedKernelPointLimitStatementGen.{u} E n := by
  intro _ _ _ A X y s p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hconv c' t ht hle ht2
    v hv κ' hκ' x y' hx
  have key := hD Y (h.pastLimitRow Y hent) (h.pastLimitRow_tolerance_tendsto Y hent) φ R C hlim
    κ hκ (fun _ => -1 / 2) (fun j => p (φ (κ j))) (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) hconv
    (show (-1 / 2 : ℝ) < 0 by norm_num) c' t ht hle ht2 v hv κ' hκ' x y' hx
  refine key.congr fun j => ?_
  have hz : s (φ (κ (κ' j))) + 1 / 2 + -1 / 2 = s (φ (κ (κ' j))) := by ring
  exact congrArg (fun r => (h.pastPoleSource (φ (κ (κ' j)))).kernel (p (φ (κ (κ' j)))) r (x j)
    (s (φ (κ (κ' j))) + 1 / 2 + t)) hz

/-- **(BP-Gen), proved**, from `repointedKernelDensityPointLimit`. -/
theorem centredRepointedKernelPointLimitGen {n : ℕ} :
    CentredRepointedKernelPointLimitStatementGen.{u} E n :=
  centredRepointedKernelPointLimitGen_of_density repointedKernelDensityPointLimit

/-- **(α1′-Gen) over (α-Gen) and (β-Gen)**, (BP-Gen) and (γ-Gen) being proved. -/
theorem centredLimitWindowCoordinateGen'_of_floorOpen {n : ℕ}
    (hα : CentredPoleChartSubconvergeStatementGen.{u} E n)
    (hβ : CentredBaseKernelLimitConvergenceStatementGen.{u} E n) :
    CentredLimitWindowCoordinateStatementGen'.{u} E n :=
  centredLimitWindowCoordinateGen'_of_floorChildren hα centredRepointedKernelPointLimitGen hβ

end RicciFlow.Bamler.Structure
