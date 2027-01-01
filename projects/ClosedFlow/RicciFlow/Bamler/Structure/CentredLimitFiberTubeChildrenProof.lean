/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitFiberTubeGenSplit
import RicciFlow.Bamler.Structure.SliceSplitIdentitiesProof
import RicciFlow.Bamler.Structure.RetractionProperLevelProof
import RicciFlow.Bamler.Structure.ParallelLevelTubeFiberProof
import RicciFlow.Bamler.Structure.ParallelLevelTubeBallProof
import RicciFlow.Bamler.Structure.ParallelLevelTubeRetractionProof

/-! # The three dimension-generic children of 7a-3, discharged

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7139–7142. The three dimension-generic children of `CentredLimitFiberTubeChildren.lean` are
already proved in this checkout (Lane A, 2026-11-30):

* `SliceSplitIdentitiesStatement` (:177) is `sliceSplitIdentities`
  (`SliceSplitIdentitiesProof.lean`; the slice maps are local isometries, gradients and
  Hessians are natural under them);
* `ParallelLevelTubeStatement` (:345) is `parallelLevelTube_of_children` over the proved
  `parallelLevelTubeFiber`, `parallelLevelTubeRetraction`, `parallelLevelTubeBall`
  (also recorded as `parallelLevelTube` in `Prop171FourFrontierV13.lean`);
* `RetractionProperLevelStatement` (:384) is `retractionProperLevel_proved`
  (`RetractionProperLevelProof.lean`).

The generic chart identities `chartSliceIdentitiesLimit`, `strongSplittingSliceGram`,
`strongSplittingSliceHessian_of_two_le` do not give `SliceSplitIdentitiesStatement`: they pass
identities from rows to limit charts and through time, while (i-a) moves them from charts to the
slice manifold.

Here they are fed into the dimension-`n` assemblies of `CentredLimitFiberTubeGenSplit.lean`
(J221), used at `(n, n - 2)`: 7a-3 in dimension `n` now rests on (a3-i) and (a3-ii) only, and
the fiber survival (a3) on (a3-i), (a3-ii) and (a3-iii).
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child 7a-3(ii-a), the parallel level tube, with no hypotheses** (generic Riemannian;
Bamler III line 7142, "the normal exponential map `Σ⁰∞ × B²_ρ → ℛ_{-1/2}`"): the assembly
`parallelLevelTube_of_children` over its three proved children. -/
theorem parallelLevelTube_proved : ParallelLevelTubeStatement.{u} :=
  parallelLevelTube_of_children parallelLevelTubeFiber parallelLevelTubeRetraction
    parallelLevelTubeBall

/-- **7a-3 in dimension `n` over (a3-i) and (a3-ii) alone.** The three dimension-generic
children of the `n = 4` tube tree are proved (`sliceSplitIdentities`, `parallelLevelTube_proved`,
`retractionProperLevel_proved`), so `centredLimitFiberTubeGen_of_children` rests on the slice
fiber floor and the uniform component survival only. -/
theorem centredLimitFiberTubeGen_of_floorSurvival {n : ℕ}
    (hfl : CentredLimitSliceFiberFloorStatementGen.{u} E n)
    (hsv : CentredLimitSliceComponentSurvivalStatementGen.{u} E n) :
    CentredLimitFiberTubeStatementGen.{u} E n :=
  centredLimitFiberTubeGen_of_children sliceSplitIdentities hfl hsv parallelLevelTube_proved
    retractionProperLevel_proved

/-- **(a3) in dimension `n` over (a3-i), (a3-ii) and (a3-iii) alone** (Bamler III lines
7139–7142): `centredLimitFiberTubeSurvivalGen_of_slice` with its three dimension-generic
children discharged. -/
theorem centredLimitFiberTubeSurvivalGen_of_floorSurvival {n : ℕ}
    (hfl : CentredLimitSliceFiberFloorStatementGen.{u} E n)
    (hsv : CentredLimitSliceComponentSurvivalStatementGen.{u} E n)
    (hcomp : CentredLimitComponentForwardSurvivalStatementGen.{u} E n) :
    CentredLimitFiberTubeSurvivalStatementGen.{u} E n :=
  centredLimitFiberTubeSurvivalGen_of_slice sliceSplitIdentities hfl hsv parallelLevelTube_proved
    retractionProperLevel_proved hcomp

end RicciFlow.Bamler.Structure
