import RicciFlow.Analysis.Manifold.LocalFlowMetricPairing
import RicciFlow.Bamler.Structure.ConeLimitConeFlowTimeScaling

/-! Axiom audit (Chat C): the local flow metric pairing child, proved outright. -/

universe u

open RicciFlow.Analysis.Manifold.LocalFlowMetricPairing in
example : RicciFlow.Bamler.Structure.LocalFlowMetricPairingStatement.{u} :=
  fun _ _ _ _ _ g W Φ _ hU hjoint hΦ _ hx s v w =>
    localFlow_metric_pairing_hasDerivAt g W Φ hU hjoint hΦ hx s v w

#print axioms RicciFlow.Analysis.Manifold.LocalFlowMetricPairing.localFlow_metric_pairing_hasDerivAt
