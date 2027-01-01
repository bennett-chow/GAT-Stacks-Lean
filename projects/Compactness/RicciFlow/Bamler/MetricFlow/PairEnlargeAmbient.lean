/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairFamilyComparison
import RicciFlow.Bamler.MetricFlow.CorrespondenceAmbientTime
import RicciFlow.Bamler.MetricFlow.ComparisonEnlargeAmbientTime
/-! # Add null ambient times without changing the actual pair -/
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlowPair
universe u
variable {A I J : Set ℝ}
/-- Enlarge the ambient time domain by a null set, leaving the actual flow,
time domain, probabilities and full support unchanged. -/
noncomputable def enlargeAmbient (P : MetricFlowPair.{u} A) (hAI : A ⊆ I)
    (hnull : volume (I \ A) = 0) : MetricFlowPair.{u} I where
  times := P.times
  subset := P.subset.trans hAI
  null_compl := by
    apply measure_mono_null (t := (I \ A) ∪ (A \ P.times)) _
      (measure_union_null hnull P.null_compl)
    intro t ht
    by_cases ha : t ∈ A
    · exact Or.inr ⟨ha,ht.2⟩
    · exact Or.inl ⟨ht.1,ha⟩
  flow := P.flow
  conjugate := P.conjugate
  fullSupport := P.fullSupport

/-- Adding null ambient times cannot increase intrinsic distance. Construct
actual enlarged comparisons with the SAME radius and all original couplings. -/
theorem fDistance_enlargeAmbient_le (P Q : MetricFlowPair.{u} A)
    (hAI : A ⊆ I) (hnull : volume (I \ A) = 0) :
    (P.enlargeAmbient hAI hnull).fDistance (Q.enlargeAmbient hAI hnull) J ≤
      P.fDistance Q J := by
  apply le_fDistance
  intro C _hC
  apply MetricFlow.Correspondence.le_fDistanceWithin
  intro r D
  obtain ⟨E,_,hE⟩ := C.exists_exact_ambient_time_extension hAI
  subst C
  have hvol : volume (I \ A) + volume D.exceptional ≤ ENNReal.ofReal (r^2) := by
    simpa only [hnull,zero_add] using D.volume_le
  have D' := D.enlargeAmbientTime hAI (NullMeasurableSet.of_null hnull) le_rfl hvol
  exact fDistance_le_of_family_comparison
    (fun b => (binaryFamily P Q b).enlargeAmbient hAI hnull) E D'
end Bamler.MetricFlowPair
