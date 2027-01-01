/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.LocalHomologyFamilies
public import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ManifoldCompactHomology

/-! # Uniqueness up to sign on a connected compact support

Actual relative fundamental classes with local generators on a connected compact
support differ only by sign. The support may have empty interior.
-/

public section
noncomputable section

open Set Filter DifferentialGeometry.Topology
open scoped Topology

namespace Smoothability.TopOrientation

universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]

/-- Equality of actual relative germs is open in the support, without an interior assumption. -/
theorem isOpen_relativePointRestriction_eq (n : ℕ) (K : Set X)
    (a b : integralRelativeHomology n Kᶜ) :
    IsOpen {x : K | pointRestriction n K x.1 x.2 a = pointRestriction n K x.1 x.2 b} := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have hz : pointRestriction n K p.1 p.2 (a - b) = 0 := by
    rw [map_sub, hp, sub_self]
  obtain ⟨L, _, hpL, _, hzero⟩ := exists_compact_neighborhood_relative_restriction_eq_zero
    n K univ p.1 p.2 isOpen_univ (mem_univ _) (a - b) hz
  have hN : {x : K | x.1 ∈ interior L} ∈ 𝓝 p :=
    (isOpen_interior.preimage continuous_subtype_val).mem_nhds hpL
  filter_upwards [hN] with x hx
  have hxKL : x.1 ∈ K ∩ L := ⟨x.2, interior_subset hx⟩
  have he := congrArg (pointRestriction n (K ∩ L) x.1 hxKL) hzero
  change pointRestriction n (K ∩ L) x.1 hxKL
    (relativeRestriction n K (K ∩ L) inter_subset_left (a - b)) = _ at he
  rw [pointRestriction_restrict, map_zero, map_sub] at he
  exact sub_eq_zero.mp he

/-- For relative local generators, agreement is also closed in the support. -/
theorem isClopen_relativePointRestriction_eq (n : ℕ) (K : Set X)
    (a b : integralRelativeHomology n Kᶜ)
    (ha : ∀ (x : X) (hx : x ∈ K),
      Function.Bijective (fun z : ℤ => z • pointRestriction n K x hx a))
    (hb : ∀ (x : X) (hx : x ∈ K),
      Function.Bijective (fun z : ℤ => z • pointRestriction n K x hx b)) :
    IsClopen {x : K | pointRestriction n K x.1 x.2 a = pointRestriction n K x.1 x.2 b} := by
  refine ⟨?_, isOpen_relativePointRestriction_eq n K a b⟩
  rw [← isOpen_compl_iff]
  have heq : {x : K | pointRestriction n K x.1 x.2 a =
        pointRestriction n K x.1 x.2 b}ᶜ =
      {x : K | pointRestriction n K x.1 x.2 (-a) = pointRestriction n K x.1 x.2 b} := by
    ext x
    change (¬ pointRestriction n K x.1 x.2 a = pointRestriction n K x.1 x.2 b) ↔
      pointRestriction n K x.1 x.2 (-a) = pointRestriction n K x.1 x.2 b
    rw [map_neg]
    constructor
    · intro hx
      rcases AddCommGroup.eq_or_eq_neg_of_bijective_zsmul
        (pointRestriction n K x.1 x.2 a) (pointRestriction n K x.1 x.2 b)
        (ha x.1 x.2) (hb x.1 x.2) with h | h
      · exact (hx h.symm).elim
      · exact h.symm
    · intro h hx
      have hbad : (1 : ℤ) = -1 := (ha x.1 x.2).injective (by
        simpa only [one_zsmul, neg_one_zsmul] using hx.trans h.symm)
      norm_num at hbad
  rw [heq]
  exact isOpen_relativePointRestriction_eq n K (-a) b

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E X]

/-- Agreement at one point determines two relative fundamental classes on a connected support. -/
theorem compactRelativeClass_eq_of_point_eq (n : ℕ) (hn : Module.finrank ℝ E ≤ n)
    (K : Set X) (hK : IsCompact K) [PreconnectedSpace K]
    (a b : integralRelativeHomology n Kᶜ)
    (ha : ∀ (x : X) (hx : x ∈ K),
      Function.Bijective (fun z : ℤ => z • pointRestriction n K x hx a))
    (hb : ∀ (x : X) (hx : x ∈ K),
      Function.Bijective (fun z : ℤ => z • pointRestriction n K x hx b))
    (p : K) (hp : pointRestriction n K p.1 p.2 a = pointRestriction n K p.1 p.2 b) :
    a = b := by
  have h := (isClopen_relativePointRestriction_eq n K a b ha hb).eq_univ ⟨p, hp⟩
  apply integralRelativeHomology_eq_of_local_restrictions (E := E) n hn K hK a b
  intro x hx
  have hm : (⟨x, hx⟩ : K) ∈ {y : K | pointRestriction n K y.1 y.2 a =
      pointRestriction n K y.1 y.2 b} := by rw [h]; exact mem_univ _
  exact hm

/-- On a nonempty connected compact support, actual relative fundamental classes differ by sign. -/
theorem compactRelativeClass_eq_or_neg (n : ℕ) (hn : Module.finrank ℝ E ≤ n)
    (K : Set X) (hK : IsCompact K) [PreconnectedSpace K] [Nonempty K]
    (a b : integralRelativeHomology n Kᶜ)
    (ha : ∀ (x : X) (hx : x ∈ K),
      Function.Bijective (fun z : ℤ => z • pointRestriction n K x hx a))
    (hb : ∀ (x : X) (hx : x ∈ K),
      Function.Bijective (fun z : ℤ => z • pointRestriction n K x hx b)) :
    b = a ∨ b = -a := by
  obtain ⟨p⟩ := ‹Nonempty K›
  rcases AddCommGroup.eq_or_eq_neg_of_bijective_zsmul
    (pointRestriction n K p.1 p.2 a) (pointRestriction n K p.1 p.2 b)
    (ha p.1 p.2) (hb p.1 p.2) with h | h
  · exact Or.inl (compactRelativeClass_eq_of_point_eq (E := E) n hn K hK b a hb ha p h)
  · have hneg (x : X) (hx : x ∈ K) :
        Function.Bijective (fun z : ℤ => z • pointRestriction n K x hx (-a)) := by
      simpa only [Function.comp_def, map_neg, zsmul_neg] using neg_bijective.comp (ha x hx)
    exact Or.inr (compactRelativeClass_eq_of_point_eq (E := E) n hn K hK b (-a)
      hb hneg p (by simpa only [map_neg] using h))

end Smoothability.TopOrientation
