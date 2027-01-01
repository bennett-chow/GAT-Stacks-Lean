/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityTimeGapInterpolationVariation

/-! # A common integrable time cost bounds all finite collections of gaps -/
noncomputable section
open Set Filter MeasureTheory
namespace RicciFlow.VolumeDichotomy

/-- A per-gap endpoint estimate against one nonnegative integrable time cost
controls every finite gap family. Disjointness is proved by the construction. -/
theorem timeGapEndpointPairs_finite_bound_of_integrable_cost
    {S : Set ℝ} (hS : IsCompact S) {F w : ℝ → ℝ} {a b : ℝ}
    (hsub : S ⊆ Icc a b) (hw : IntegrableOn w (Icc a b) volume)
    (hw0 : ∀ t ∈ Icc a b, 0 ≤ w t)
    (hcost : ∀ p : timeGapEndpointPairs S,
      |F p.1.2 - F p.1.1| ≤ ∫ t in Ioo p.1.1 p.1.2, w t) :
    ∀ P : Finset (timeGapEndpointPairs S),
      ∑ p ∈ P, |F p.1.2 - F p.1.1| ≤ ∫ t in Icc a b, w t := by
  intro P
  have hgapSub (p : timeGapEndpointPairs S) : Ioo p.1.1 p.1.2 ⊆ Icc a b := by
    intro t ht
    exact ⟨(hsub p.2.1).1.trans ht.1.le, ht.2.le.trans (hsub p.2.2.1).2⟩
  have hfull : Pairwise (fun p q : timeGapEndpointPairs S =>
      Disjoint (Ioo p.1.1 p.1.2) (Ioo q.1.1 q.1.2)) :=
    (timeGapEndpointPairs_pairwiseDisjoint hS).subtype _ _
  have hunionSub : (⋃ p ∈ P, Ioo p.1.1 p.1.2) ⊆ Icc a b := by
    intro t ht
    obtain ⟨p, _, htp⟩ := mem_iUnion₂.mp ht
    exact hgapSub p htp
  calc
    _ ≤ ∑ p ∈ P, ∫ t in Ioo p.1.1 p.1.2, w t := Finset.sum_le_sum (fun p _ => hcost p)
    _ = ∫ t in ⋃ p ∈ P, Ioo p.1.1 p.1.2, w t := by
      symm
      exact integral_biUnion_finset P (fun _ _ => measurableSet_Ioo)
        (fun _ _ _ _ hpq => hfull hpq) (fun p _ => hw.mono_set (hgapSub p))
    _ ≤ ∫ t in Icc a b, w t :=
      setIntegral_mono_set hw (ae_restrict_of_forall_mem measurableSet_Icc hw0)
        (ae_of_all volume hunionSub)

/-- A global time cost proves the actual derivative's integrability. -/
theorem timeGapInterpolateDerivative_intervalIntegrable_of_cost
    {S : Set ℝ} (hS : IsCompact S) {F d w : ℝ → ℝ} {a b : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≤ b) (hsub : S ⊆ Icc a b)
    (hd : IntegrableOn d S volume) (hw : IntegrableOn w (Icc a b) volume)
    (hw0 : ∀ t ∈ Icc a b, 0 ≤ w t)
    (hcost : ∀ p : timeGapEndpointPairs S,
      |F p.1.2 - F p.1.1| ≤ ∫ t in Ioo p.1.1 p.1.2, w t) :
    IntervalIntegrable (timeGapInterpolateDerivative S F d) volume a b :=
  timeGapInterpolateDerivative_intervalIntegrable hS ha hb hab hsub hd
    (timeGapEndpointPairs_summable_of_finite_bound
      (timeGapEndpointPairs_finite_bound_of_integrable_cost hS hsub hw hw0 hcost))

end RicciFlow.VolumeDichotomy
