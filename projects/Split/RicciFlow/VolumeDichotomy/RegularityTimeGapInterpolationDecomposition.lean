/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityTimeGapInterpolation
import Mathlib.Topology.Bases

/-! # The complementary intervals constructed by nearest retained times

Countability and the gap cover are conclusions of the canonical construction.
They are not assumptions in the interpolation or its FTC.
-/
noncomputable section
open Set
namespace RicciFlow.VolumeDichotomy

/-- Endpoint pairs of the bounded complementary intervals of `S`. -/
def timeGapEndpointPairs (S : Set ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 < p.2 ∧ Disjoint S (Ioo p.1 p.2)}

/-- Distinct complementary intervals with retained endpoints are disjoint. -/
theorem timeGapEndpointPairs_pairwiseDisjoint {S : Set ℝ} (hS : IsCompact S) :
    (timeGapEndpointPairs S).PairwiseDisjoint (fun p => Ioo p.1 p.2) := by
  intro p hp q hq hpq
  apply Set.disjoint_left.mpr
  intro u hup huq
  obtain ⟨hpl, hpr⟩ := timeGap_endpoints_on_gap hS hp.1 hp.2.1 hp.2.2.2 hup
  obtain ⟨hql, hqr⟩ := timeGap_endpoints_on_gap hS hq.1 hq.2.1 hq.2.2.2 huq
  exact hpq (Prod.ext (hpl.symm.trans hql) (hpr.symm.trans hqr))

/-- The actual complementary interval family is countable. -/
theorem timeGapEndpointPairs_countable {S : Set ℝ} (hS : IsCompact S) :
    (timeGapEndpointPairs S).Countable :=
  (timeGapEndpointPairs_pairwiseDisjoint hS).countable_of_isOpen
    (fun _ _ => isOpen_Ioo) (fun _ hp => nonempty_Ioo.mpr hp.2.2.1)

/-- The canonical construction covers every missing time in the interval. -/
theorem timeGapEndpointPairs_cover {S : Set ℝ} (hS : IsCompact S)
    {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) :
    Icc a b \ S = Icc a b ∩ ⋃ p ∈ timeGapEndpointPairs S, Ioo p.1 p.2 := by
  ext s
  constructor
  · intro hs
    obtain ⟨hlS, hrS, _, _, _, _⟩ := timeGap_bracket hS ha hb hs.1
    obtain ⟨hls, hsr⟩ := timeGap_strict_bracket hS ha hb hs.1 hs.2
    refine ⟨hs.1, mem_iUnion.mpr ⟨(timeGapLeft S s, timeGapRight S s), ?_⟩⟩
    exact mem_iUnion.mpr ⟨⟨hlS, hrS, hls.trans hsr,
      timeGap_open_disjoint hS ha hb hs.1⟩, hls, hsr⟩
  · rintro ⟨hs, hgap⟩
    obtain ⟨p, hp, hsp⟩ := mem_iUnion₂.mp hgap
    exact ⟨hs, fun hsS => (Set.disjoint_left.mp hp.2.2.2 hsS) hsp⟩

/-- If the retained set is contained in the selected interval, its missing
times are exactly the disjoint countable union of the constructed open gaps. -/
theorem timeGapEndpointPairs_cover_of_subset {S : Set ℝ} (hS : IsCompact S)
    {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hsub : S ⊆ Icc a b) :
    Icc a b \ S = ⋃ p ∈ timeGapEndpointPairs S, Ioo p.1 p.2 := by
  rw [timeGapEndpointPairs_cover hS ha hb]
  apply inter_eq_right.mpr
  intro s hs
  obtain ⟨p, hp, hsp⟩ := mem_iUnion₂.mp hs
  exact ⟨(hsub hp.1).1.trans hsp.1.le, hsp.2.le.trans (hsub hp.2.1).2⟩

end RicciFlow.VolumeDichotomy
