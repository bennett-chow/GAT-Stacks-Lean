/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitGenConeTimeScaling
import RicciFlow.Bamler.Structure.ConeLimitGenConeTranslation

/-! # The dimension-`n` cone flow isometry, closed

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_limit_from_almost_cone`,
last step. The mirror of `ConeLimitConeFlowIsometryClosed`: the local flow metric pairing on
`n`-manifolds is `localFlow_metric_pairing_hasDerivAt` (model generic), so the time-scaling
child holds, and with the translation isometry the cone flow isometry holds.
-/

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The local flow metric pairing on `n`-manifolds, proved outright. -/
theorem localFlowMetricPairingGen (n : ℕ) : LocalFlowMetricPairingStatementGen.{u} n :=
  fun _ _ _ _ _ g W Φ _ hU hjoint hΦ _ hx s v w =>
    RicciFlow.Analysis.Manifold.LocalFlowMetricPairing.localFlow_metric_pairing_hasDerivAt
      g W Φ hU hjoint hΦ hx s v w

/-- **Cone flow time scaling, dimension `n`**, proved. -/
theorem coneFlowTimeScalingGen {n k : ℕ} : ConeFlowTimeScalingStatementGen.{u} E n k :=
  coneFlowTimeScaling_of_childGen (localFlowMetricPairingGen n)

/-- **The cone flow isometry, dimension `n`**, proved. -/
theorem coneFlowIsometryGen {n k m : ℕ} : ConeFlowIsometryStatementGen.{u} E n k m :=
  coneFlowIsometry_of_childrenGen coneFlowTimeScalingGen coneFlowTranslationIsometryGen

end RicciFlow.Bamler.Structure
