/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Order.Compact

/-!
# Sweeping the exterior by necks with a marked bounded side

For the exhaustion in Proposition 3.8 of Bamler–Chow–Deng–Ma–Zhang, comparing two
nearby middle sections requires distinguishing their bounded sides. A compact cap
whose frontier lies in a level of the soliton potential contains a local extremum.
The normalization marks this point by scalar curvature one, whereas the comparison
bands have small curvature. The marked points may initially depend on the neck.

The first theorem gives the local extremum with no smoothness assumptions. The
second compares the two sides after the open band is removed and uses a compact path
from a single marked point to show that the bands cover the exterior of any one cap.
-/

open Set Filter Topology
noncomputable section

namespace BryantBlueprint.SphericalEnd

variable {X T : Type*} [TopologicalSpace X]

/-- A real continuous function constant on the frontier of a nonempty relatively
compact open set has a local extremum in that open set. -/
theorem exists_localExtr_of_eqOn_frontier {U : Set X} (ho : IsOpen U) (hn : U.Nonempty)
    (hc : IsCompact (closure U)) {f : X → ℝ} (hf : Continuous f) {a : ℝ}
    (hb : ∀ x ∈ frontier U, f x = a) : ∃ x ∈ U, IsLocalExtr f x := by
  have eq (x : X) (hx : x ∈ closure U) (hnx : x ∉ U) : f x = a :=
    hb x ⟨hx, fun h => hnx (interior_subset h)⟩
  by_cases hlow : ∃ x ∈ U, f x < a
  · obtain ⟨x, hx, hxa⟩ := hlow
    obtain ⟨y, hy, hm⟩ := hc.exists_isMinOn (hn.mono subset_closure) hf.continuousOn
    have hya := (hm (subset_closure hx)).trans_lt hxa
    have hyU : y ∈ U := by_contra fun h => hya.ne (eq y hy h)
    exact ⟨y, hyU, Or.inl (hm.isLocalMin (Filter.mem_of_superset (ho.mem_nhds hyU)
      subset_closure))⟩
  by_cases hhigh : ∃ x ∈ U, a < f x
  · obtain ⟨x, hx, hxa⟩ := hhigh
    obtain ⟨y, hy, hm⟩ := hc.exists_isMaxOn (hn.mono subset_closure) hf.continuousOn
    have hya := hxa.trans_le (hm (subset_closure hx))
    have hyU : y ∈ U := by_contra fun h => hya.ne (eq y hy h).symm
    exact ⟨y, hyU, Or.inr (hm.isLocalMax (Filter.mem_of_superset (ho.mem_nhds hyU)
      subset_closure))⟩
  obtain ⟨x, hx⟩ := hn
  have h : ∀ z ∈ U, f z = a := fun z hz => le_antisymm
    (le_of_not_gt fun h => hhigh ⟨z, hz, h⟩) (le_of_not_gt fun h => hlow ⟨z, hz, h⟩)
  refine ⟨x, hx, Or.inl ?_⟩
  filter_upwards [ho.mem_nhds hx] with y hy
  exact (h x hx).le.trans (h y hy).ge

/-- The bounded component, exterior component and quantitative comparison region of
a separated neck. After removing the open comparison band, both sides remain
preconnected and the exterior still fails to have compact closure. -/
structure NeckSides (X : Type*) [TopologicalSpace X] where
  middle : Set X
  cap : Set X
  exterior : Set X
  band : Set X
  isOpen_cap : IsOpen cap
  isOpen_exterior : IsOpen exterior
  disjoint_sides : Disjoint cap exterior
  union_sides : cap ∪ exterior = middleᶜ
  middle_subset_band : middle ⊆ band
  compact_cap : IsCompact (closure cap)
  connected_cap_trim : IsPreconnected (cap \ band)
  connected_exterior_trim : IsPreconnected (exterior \ band)
  noncompact_exterior_trim : ¬ IsCompact (closure (exterior \ band))

namespace NeckSides

/-- Outside a comparison band, a second neck with middle contained in that band has
the same bounded side provided its cap meets the complement of the band. -/
theorem mem_cap_iff_of_middle_subset_band (N P : NeckSides X) (hsub : P.middle ⊆ N.band)
    (hmark : (P.cap \ N.band).Nonempty) {x : X} (hx : x ∉ N.band) :
    x ∈ N.cap ↔ x ∈ P.cap := by
  have trim (s : Set X) : s \ N.band ⊆ P.cap ∪ P.exterior := by
    rw [P.union_sides]
    exact fun _ h hP => h.2 (hsub hP)
  have hout : N.exterior \ N.band ⊆ P.exterior :=
    ((N.connected_exterior_trim.subset_or_subset P.isOpen_cap P.isOpen_exterior P.disjoint_sides
      (trim N.exterior))).resolve_left fun h => N.noncompact_exterior_trim
        (P.compact_cap.of_isClosed_subset isClosed_closure (closure_mono h))
  have mem (x : X) (hx : x ∉ N.band) : x ∈ N.cap ∪ N.exterior := by
    rw [N.union_sides]
    exact fun h => hx (N.middle_subset_band h)
  obtain ⟨p, hp, hpb⟩ := hmark
  have hpc := (mem p hpb).resolve_right fun h => disjoint_left.mp P.disjoint_sides hp
    (hout ⟨h, hpb⟩)
  have hin : N.cap \ N.band ⊆ P.cap :=
    (N.connected_cap_trim.subset_or_subset P.isOpen_cap P.isOpen_exterior P.disjoint_sides
      (trim N.cap)).resolve_right fun h => disjoint_left.mp P.disjoint_sides hp (h ⟨hpc, hpb⟩)
  exact ⟨fun h => hin ⟨h, hx⟩, fun h => (mem x hx).resolve_right fun h' =>
    disjoint_left.mp P.disjoint_sides h (hout ⟨h', hx⟩)⟩

end NeckSides

/-- A preconnected set meeting the interior of a cap lies in that cap if its
middle misses that set. This applies in particular to the image of a path. -/
theorem subset_cap_of_isPreconnected (N : NeckSides X) {K : Set X} (hK : IsPreconnected K)
    (hd : Disjoint K N.middle) (hp : (K ∩ N.cap).Nonempty) : K ⊆ N.cap := by
  have hsub : K ⊆ N.cap ∪ N.exterior := by
    rw [N.union_sides]
    exact disjoint_left.mp hd
  obtain ⟨p, hpK, hpN⟩ := hp
  exact (hK.subset_or_subset N.isOpen_cap N.isOpen_exterior N.disjoint_sides hsub).resolve_right
    fun h => disjoint_left.mp N.disjoint_sides hpN (h hpK)

/-- Escaping middle sections and a common cap point imply that every point of
the ambient space lies inside some relatively compact cap. -/
theorem exists_cap_containing_of_common_point [PathConnectedSpace X] (N : T → NeckSides X)
    (p : X) (hall : ∀ i, p ∈ (N i).cap)
    (hescape : ∀ K : Set X, IsCompact K → ∃ j, Disjoint K (N j).middle) (x : X) :
    ∃ j, x ∈ (N j).cap := by
  let γ := PathConnectedSpace.somePath p x
  obtain ⟨j, hj⟩ := hescape (range γ) (isCompact_range γ.continuous)
  have hcap := subset_cap_of_isPreconnected (N j) (isConnected_range γ.continuous).isPreconnected
    hj ⟨p, ⟨0, γ.source⟩, hall j⟩
  exact ⟨j, hcap ⟨1, γ.target⟩⟩

/-- Escaping middle sections sweep the exterior of a reference cap. The marker
set can be the critical points of the normalized soliton potential, each with
scalar curvature one. No continuously varying choice of a marked point or chart
is needed. -/
theorem exists_common_cap_point_and_compl_subset_iUnion [PathConnectedSpace X]
    [TopologicalSpace T] [PreconnectedSpace T] (N : T → NeckSides X) (E : Set X)
    (hmarked : ∀ i, ((N i).cap ∩ E).Nonempty) (havoid : ∀ i, Disjoint E (N i).band)
    (hlocal : ∀ i, ∀ᶠ j in 𝓝 i, (N j).middle ⊆ (N i).band)
    (hescape : ∀ K : Set X, IsCompact K → ∃ j, Disjoint K (N j).middle) (i₀ : T) :
    ∃ p ∈ E, (∀ i, p ∈ (N i).cap) ∧ (N i₀).capᶜ ⊆ ⋃ i, (N i).band := by
  have constancy (x : X) (hout : ∀ i, x ∉ (N i).band) {i : T} (hc : x ∈ (N i).cap) :
      ∀ j, x ∈ (N j).cap := by
    let V := {k | x ∈ (N k).cap}
    have hnear (k : T) : ∀ᶠ j in 𝓝 k, (k ∈ V ↔ j ∈ V) := by
      filter_upwards [hlocal k] with j hj
      obtain ⟨p, hp, he⟩ := hmarked j
      exact (N k).mem_cap_iff_of_middle_subset_band (N j) hj
        ⟨p, hp, disjoint_left.mp (havoid k) he⟩ (hout k)
    have ho : IsOpen V := isOpen_iff_mem_nhds.mpr fun k hk =>
      (hnear k).mono fun _ h => h.mp hk
    have hn : IsOpen Vᶜ := isOpen_iff_mem_nhds.mpr fun k hk =>
      (hnear k).mono fun _ h hj => hk (h.mpr hj)
    have hV := (show IsClopen V from ⟨isOpen_compl_iff.mp hn, ho⟩).eq_univ ⟨i, hc⟩
    exact fun j => (show j ∈ V by rw [hV]; trivial)
  obtain ⟨p, hp, he⟩ := hmarked i₀
  have hall := constancy p (fun i => disjoint_left.mp (havoid i) he) hp
  refine ⟨p, he, hall, fun x hx => ?_⟩
  by_contra hxb
  have hout : ∀ i, x ∉ (N i).band := fun i hi => hxb (mem_iUnion.mpr ⟨i, hi⟩)
  obtain ⟨j, hj⟩ := exists_cap_containing_of_common_point N p hall hescape x
  exact hx (constancy x hout hj i₀)

end BryantBlueprint.SphericalEnd
