/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairCompactnessLimit
import RicciFlow.Bamler.MetricFlow.PairConvergenceRealization
import Mathlib.Topology.Sequences
/-! # Journal Lemma 7.13: closedness of the exact controlled class -/
universe u v w
open Set MeasureTheory Filter TopologicalSpace
open scoped ENNReal Topology
namespace Bamler.MetricFlowPairSpace
variable {I J : Set ℝ}
/-- Full journal Lemma7.13: the exact Definition7.1 class is CLOSED in the
EXISTING quotient and its canonical intrinsic extended-metric topology for any
order-connected ambient real set bounded above. Source admissible parameters
r>0 and 0<b<=1 are included; the direct-inequality class is closed even without
these restrictions. J need not be finite. Actual representatives, common
correspondence and a controlled representative of each sequential limit are
constructed. Empty and singleton ambient sets are not excluded. -/
theorem isClosed_compactnessClass (hI : OrdConnected I) (hbounded : BddAbove I)
    (H V : NNReal) (b : ℝ → ℝ) (r : ℝ) :
    IsClosed (compactnessClass.{u} I J H V b r) := by
  apply IsSeqClosed.isClosed
  intro p q hp hpq
  choose P hP hPeq using hp
  obtain ⟨Q, hQ, hQeq⟩ := exists_representative q
  have hd : Tendsto (fun n => MetricFlowPair.fDistance (P n) Q J) atTop (𝓝 0) := by
    have he := tendsto_iff_edist_tendsto_0.mp hpq
    convert he using 1
    funext n
    rw [← hPeq n, ← hQeq]
    rfl
  obtain ⟨C, hc, hs, _, hconv⟩ := MetricFlowPair.exists_convergesWithin
    P Q J (fun n => (hP n).fully) hQ hd
  let : ∀ t, CompleteSpace (C.Space t) := hc
  let : ∀ t, SeparableSpace (C.Space t) := hs
  obtain ⟨R, hR, e, he⟩ := hconv.exists_compactnessBounds_aeIsometry hI hbounded hP
  refine ⟨R, hR, ?_⟩
  exact ((ofPair_eq_iff Q R hQ hR.fully).mpr ⟨e, he⟩).symm.trans hQeq
end Bamler.MetricFlowPairSpace
