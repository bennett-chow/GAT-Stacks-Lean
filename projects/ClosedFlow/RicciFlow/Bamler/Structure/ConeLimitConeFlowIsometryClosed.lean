import RicciFlow.Analysis.Manifold.LocalFlowMetricPairing
import RicciFlow.Bamler.Structure.ConeLimitConeFlowTimeScaling
import RicciFlow.Bamler.Structure.ConeLimitConeFlowTranslation

/-! # The cone flow isometry, closed (Bamler III, Prop 17.3, cone engine)

`ConeFlowIsometryStatement` was closed over two children, time scaling and translation
isometry (`coneFlowIsometry_of_children`, `ConeLimitConeFlowIsometry.lean`). The translation
child is `coneFlowTranslationIsometry`; the time-scaling child is closed over the local flow
metric pairing, proved as `localFlow_metric_pairing_hasDerivAt`. -/

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The local flow metric pairing child, proved outright. -/
theorem localFlowMetricPairing : LocalFlowMetricPairingStatement.{u} :=
  fun _ _ _ _ _ g W Φ _ hU hjoint hΦ _ hx s v w =>
    RicciFlow.Analysis.Manifold.LocalFlowMetricPairing.localFlow_metric_pairing_hasDerivAt
      g W Φ hU hjoint hΦ hx s v w

/-- **Cone flow time scaling**, proved. -/
theorem coneFlowTimeScaling {k : ℕ} : ConeFlowTimeScalingStatement.{u} E k :=
  coneFlowTimeScaling_of_child localFlowMetricPairing

/-- **The cone flow isometry**, proved. -/
theorem coneFlowIsometry {k m : ℕ} : ConeFlowIsometryStatement.{u} E k m :=
  coneFlowIsometry_of_children coneFlowTimeScaling coneFlowTranslationIsometry

end RicciFlow.Bamler.Structure

#print axioms RicciFlow.Bamler.Structure.coneFlowIsometry
