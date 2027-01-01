/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.LocalHomologyConstancy
public import Smoothability.Algebra.Group.CyclicGenerator
public import Mathlib.Topology.Connected.Clopen

/-! # Uniqueness of locally represented local homology generator families -/

public section
noncomputable section

open Set Filter DifferentialGeometry.Topology
open scoped Topology

namespace Smoothability.TopOrientation

universe u
variable {X : Type u} [TopologicalSpace X]

/-- A family of actual local homology classes is locally represented if each
point has a compact neighborhood carrying a relative class with exactly these
germs. This is the local consistency condition for a topological orientation. -/
@[expose] def IsLocallyRepresented (n : ℕ) (μ : ∀ x : X, integralLocalHomology n x) : Prop :=
  ∀ p, ∃ K : Set X, IsCompact K ∧ p ∈ interior K ∧
    ∃ a : integralRelativeHomology n Kᶜ,
      ∀ x (hx : x ∈ K), pointRestriction n K x hx a = μ x

/-- Negation preserves actual local representability. -/
theorem IsLocallyRepresented.neg {n : ℕ} {μ : ∀ x : X, integralLocalHomology n x}
    (hμ : IsLocallyRepresented n μ) : IsLocallyRepresented n (fun x => -μ x) := by
  intro p
  obtain ⟨K, hK, hp, a, ha⟩ := hμ p
  exact ⟨K, hK, hp, -a, fun x hx => by rw [map_neg, ha x hx]⟩

/-- Restricting an absolute class first to a support and then to a point is
its original absolute-to-local image. -/
theorem pointRestriction_absolute (n : ℕ) (K : Set X) (x : X) (hx : x ∈ K)
    (u : integralSingularHomology n X) :
    pointRestriction n K x hx (integralAbsoluteToRelative n Kᶜ u) =
      integralAbsoluteToRelative n ({x}ᶜ : Set X) u := by
  have h := LinearMap.congr_fun (integralAbsoluteToRelative_natural n (ContinuousMap.id X)
    (show MapsTo (ContinuousMap.id X) Kᶜ ({x}ᶜ : Set X) from
      compl_subset_compl.mpr (singleton_subset_iff.mpr hx))) u
  simpa only [LinearMap.comp_apply, integralSingularHomologyMap_id, LinearMap.id_apply,
    pointRestriction, relativeRestriction] using h.symm

variable [T2Space X] [LocallyCompactSpace X]

/-- Agreement of two locally represented families is an open condition. -/
theorem isOpen_localFamily_eq {n : ℕ} {μ ν : ∀ x : X, integralLocalHomology n x}
    (hμ : IsLocallyRepresented n μ) (hν : IsLocallyRepresented n ν) :
    IsOpen {x | μ x = ν x} := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨K, _, hpK, a, ha⟩ := hμ p
  obtain ⟨L, _, hpL, b, hb⟩ := hν p
  let a' := relativeRestriction n K (K ∩ L) inter_subset_left a
  let b' := relativeRestriction n L (K ∩ L) inter_subset_right b
  have ha' (x : X) (hx : x ∈ K ∩ L) : pointRestriction n (K ∩ L) x hx a' = μ x := by
    rw [show a' = relativeRestriction n K (K ∩ L) inter_subset_left a from rfl,
      pointRestriction_restrict, ha x hx.1]
  have hb' (x : X) (hx : x ∈ K ∩ L) : pointRestriction n (K ∩ L) x hx b' = ν x := by
    rw [show b' = relativeRestriction n L (K ∩ L) inter_subset_right b from rfl,
      pointRestriction_restrict, hb x hx.2]
  have hpKL : p ∈ interior (K ∩ L) := by rw [interior_inter]; exact ⟨hpK, hpL⟩
  have hab : pointRestriction n (K ∩ L) p (interior_subset hpKL) a' =
      pointRestriction n (K ∩ L) p (interior_subset hpKL) b' := by rw [ha', hb']; exact hp
  obtain ⟨U, hU, hpU, hUKL, hEq⟩ :=
    exists_open_pointRestrictions_eq n (K ∩ L) p hpKL a' b' hab
  filter_upwards [hU.mem_nhds hpU] with x hx
  rw [← ha' x (hUKL hx), ← hb' x (hUKL hx)]
  exact hEq x hx

/-- For generator families, agreement is also closed: the only alternative is
opposite generators, and that alternative is open by the same relative-class argument. -/
theorem isClopen_localGeneratorFamily_eq {n : ℕ}
    {μ ν : ∀ x : X, integralLocalHomology n x}
    (hμ : IsLocallyRepresented n μ) (hν : IsLocallyRepresented n ν)
    (hgμ : ∀ x, Function.Bijective (fun k : ℤ => k • μ x))
    (hgν : ∀ x, Function.Bijective (fun k : ℤ => k • ν x)) :
    IsClopen {x | μ x = ν x} := by
  refine ⟨?_, isOpen_localFamily_eq hμ hν⟩
  rw [← isOpen_compl_iff]
  have heq : {x | μ x = ν x}ᶜ = {x | -μ x = ν x} := by
    ext x
    constructor
    · intro hx
      rcases AddCommGroup.eq_or_eq_neg_of_bijective_zsmul (μ x) (ν x) (hgμ x) (hgν x)
        with h | h
      · exact (hx h.symm).elim
      · exact h.symm
    · intro h hx
      have hbad : (1 : ℤ) = -1 := (hgμ x).injective (by
        simpa only [one_zsmul, neg_one_zsmul] using hx.trans h.symm)
      norm_num at hbad
  rw [heq]
  exact isOpen_localFamily_eq hμ.neg hν

/-- On a connected space two locally represented generator families agreeing at
one point agree everywhere. No compactness or manifold structure is assumed. -/
theorem localGeneratorFamily_eq_of_eq_at [PreconnectedSpace X] {n : ℕ}
    {μ ν : ∀ x : X, integralLocalHomology n x}
    (hμ : IsLocallyRepresented n μ) (hν : IsLocallyRepresented n ν)
    (hgμ : ∀ x, Function.Bijective (fun k : ℤ => k • μ x))
    (hgν : ∀ x, Function.Bijective (fun k : ℤ => k • ν x))
    (p : X) (hp : μ p = ν p) : μ = ν := by
  have heq := (isClopen_localGeneratorFamily_eq hμ hν hgμ hgν).eq_univ ⟨p, hp⟩
  funext x
  have hx : x ∈ {x | μ x = ν x} := by rw [heq]; exact mem_univ x
  exact hx

end Smoothability.TopOrientation
