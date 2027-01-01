/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairControlledRepresentative
import RicciFlow.Bamler.MetricFlow.PairEnlargeAmbient
import RicciFlow.Topology.Order.RemoveSupremum
/-! # Controlled representatives over their exact actual intervals -/
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlowPair
universe u
variable {I J : Set ℝ} {H V : NNReal} {b : ℝ → ℝ} {r : ℝ}
/-- View the same actual flow and probabilities as a fully defined pair
over its own actual time domain. -/
noncomputable def onActualTimes (P : MetricFlowPair.{u} I) : MetricFlowPair.{u} P.times :=
  ofConjugateHeatFlow P.flow P.conjugate P.fullSupport
/-- Enlarging this rebased pair to the original ambient domain recovers
the original pair EXACTLY, including all kernels and distinguished probabilities. -/
theorem onActualTimes_enlargeAmbient (P : MetricFlowPair.{u} I) :
    P.onActualTimes.enlargeAmbient P.subset P.null_compl = P := by
  cases P
  rfl
/-- The exact controlled bounds hold over the actual domain when its
supremum is unchanged and its retained terminal time was prescribed in J. -/
theorem CompactnessBounds.onActualTimes {P : MetricFlowPair.{u} I}
    (hP : P.CompactnessBounds J H V b r)
    (hsup : sSup P.times = sSup I) (hTop : sSup I ∈ P.times → sSup I ∈ J) :
    P.onActualTimes.CompactnessBounds P.times H V b r := by
  refine ⟨Subset.rfl,hP.concentrated,?_,?_⟩
  · intro hT
    have ht : sSup I ∈ J := hTop (hsup ▸ hT)
    have he : (⟨sSup P.times,hT⟩ : P.times) = ⟨sSup I,hP.fully ht⟩ := Subtype.ext hsup
    change Compactness.HasVarianceMassBounds (P.conjugate.probability ⟨sSup P.times,hT⟩) r V b
    rw [he]
    exact hP.terminal ht
  · intro hT
    change P.conjugate.leftVarianceLimsup (sSup P.times) ≤ _
    rw [hsup]
    exact hP.left_limit (fun ht => hT (hsup.symm ▸ hP.fully ht))
/-- An empty actual time domain satisfies the fully retained controlled
bounds after rebasing, including the exact empty-filter left limsup. -/
theorem onActualTimes_compactnessBounds_of_empty (P : MetricFlowPair.{u} I)
    (hempty : P.times = ∅) : P.onActualTimes.CompactnessBounds P.times H V b r := by
  have hn (t : P.times) : False := by simpa only [hempty,mem_empty_iff_false] using t.2
  refine ⟨Subset.rfl,?_,?_,?_⟩
  · intro s t hst x y
    exact (hn s).elim
  · intro hT
    exact (hn ⟨sSup P.times,hT⟩).elim
  · intro _
    apply P.conjugate.leftVarianceLimsup_le_of_variance_bound (H := H)
    intro t _
    exact (hn t).elim
open Classical in
/-- Construct the exact common interval from Remark7.2 and an actual fully
defined controlled pair over it. Enlarging by the null ambient complement
gives a representative equivalent to the original pair while retaining J. -/
theorem CompactnessBounds.exists_fully_controlled_representative
    {P : MetricFlowPair.{u} I} (hP : P.CompactnessBounds J H V b r)
    (hI : OrdConnected I) (hbounded : BddAbove I) :
    ∃ (A : Set ℝ) (hAI : A ⊆ I) (hnull : volume (I \ A) = 0)
      (R : MetricFlowPair.{u} A),
      A = (if sSup I ∈ J then I else I \ {sSup I}) ∧
      OrdConnected A ∧ BddAbove A ∧ J ⊆ A ∧
      R.CompactnessBounds A H V b r ∧ P.IsAEIsometricOn (R.enlargeAmbient hAI hnull) J := by
  obtain ⟨Q,hQt,hQ,hPQ⟩ := hP.exists_full_representative hI hbounded
  refine ⟨Q.times,Q.subset,Q.null_compl,Q.onActualTimes,hQt,?_,hbounded.mono Q.subset,
    hQ.fully,?_,?_⟩
  · rw [hQt]
    split
    · exact hI
    · exact hI.sdiff_top hbounded
  · by_cases hn : Q.times.Nonempty
    · apply hQ.onActualTimes
      · rw [hQt]
        split
        · rfl
        · apply hI.csSup_sdiff_top hbounded
          simpa only [hQt,ite_eq_right ‹sSup I ∉ J›] using hn
      · intro ht
        by_contra h
        rw [hQt,ite_eq_right h] at ht
        exact ht.2 rfl
    · exact Q.onActualTimes_compactnessBounds_of_empty (not_nonempty_iff_eq_empty.mp hn)
  · simpa only [onActualTimes_enlargeAmbient] using hPQ
end Bamler.MetricFlowPair
