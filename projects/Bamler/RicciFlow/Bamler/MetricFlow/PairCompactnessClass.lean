/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairQuotientMetric
import RicciFlow.Bamler.MetricFlow.ConjugateVarianceBoundary
import RicciFlow.Bamler.Compactness.MassDistributionClass
/-! # Exact controlled metric-flow-pair class -/
universe u v w
open Set MeasureTheory Filter TopologicalSpace
open scoped ENNReal Topology
open Set MeasureTheory Filter TopologicalSpace
open scoped ENNReal Topology
namespace Bamler.MetricFlowPair
variable {I : Set ℝ}
/-- Exact representative conditions of journal Definition7.1, using the accepted
closed-ball formulation of its terminal metric-measure class. The left-limit
alternative uses the actual time-domain left filter and retains scale V*r^2. -/
structure CompactnessBounds (P : MetricFlowPair.{u} I) (J : Set ℝ)
    (H V : NNReal) (b : ℝ → ℝ) (r : ℝ) : Prop where
  /-- Every prescribed time is an actual time. -/
  fully : P.IsFullyDefinedOn J
  /-- The actual representative is H-concentrated. -/
  concentrated : P.flow.IsHConcentrated H
  /-- The actual terminal slice obeys the controlled metric-measure bound when retained. -/
  terminal : ∀ hT : sSup I ∈ J, Compactness.HasVarianceMassBounds
    (P.conjugate.probability ⟨sSup I, fully hT⟩) r V b
  /-- Otherwise the actual left-limit variance obeys the exact scaled bound. -/
  left_limit : sSup I ∉ J → P.conjugate.leftVarianceLimsup (sSup I) ≤
    ENNReal.ofReal ((V : ℝ) * r ^ 2)
end Bamler.MetricFlowPair
namespace Bamler.MetricFlowPairSpace
/-- Journal Definition7.1: EXISTENCE of one actual fully-J-defined concentrated
representative satisfying the exact terminal or left-limit variance alternative.
The ambient class, equivalence relation, extended metric and topology are the
already established ones. Source parameters r>0 and 0<b<=1 give its source class. -/
def compactnessClass (I J : Set ℝ) (H V : NNReal) (b : ℝ → ℝ) (r : ℝ) :
    Set (MetricFlowPairSpace.{u} I J) :=
  {q | ∃ P : MetricFlowPair.{u} I, ∃ h : P.CompactnessBounds J H V b r,
    ofPair P h.fully = q}
end Bamler.MetricFlowPairSpace
