/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.LocalCompactHomology
public import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.CompactSupport

/-! # Local constancy of chart coordinates on actual local homology -/

public section

noncomputable section

open CategoryTheory Set Filter
open DifferentialGeometry.Topology
open scoped Topology

namespace Smoothability.TopOrientation

universe u

variable {X : Type u} [TopologicalSpace X]

/-- Restrict a relative class supported on `K` to the smaller support `L`. -/
@[expose]
def relativeRestriction (n : ℕ) (K L : Set X) (hLK : L ⊆ K) :
    integralRelativeHomology n Kᶜ →ₗ[ℤ] integralRelativeHomology n Lᶜ :=
  integralRelativeHomologyMap n (ContinuousMap.id X)
    (show MapsTo (ContinuousMap.id X) Kᶜ Lᶜ from compl_subset_compl.mpr hLK)

/-- The actual point restriction of a class supported on `K`. -/
@[expose]
def pointRestriction (n : ℕ) (K : Set X) (x : X) (hx : x ∈ K) :
    integralRelativeHomology n Kᶜ →ₗ[ℤ] integralLocalHomology n x :=
  relativeRestriction n K {x} (singleton_subset_iff.mpr hx)

/-- Point restriction commutes with restriction of the support. -/
theorem pointRestriction_restrict (n : ℕ) {K L : Set X} (hLK : L ⊆ K)
    (x : X) (hx : x ∈ L) (a : integralRelativeHomology n Kᶜ) :
    pointRestriction n L x hx (relativeRestriction n K L hLK a) =
      pointRestriction n K x (hLK hx) a := by
  change ((integralRelativeHomologyMap n (ContinuousMap.id X) _).comp
    (integralRelativeHomologyMap n (ContinuousMap.id X) _)) a = _
  rw [← integralRelativeHomologyMap_comp]
  rfl

variable [T2Space X] [LocallyCompactSpace X]

/-- Equal germs of two relative classes agree on all point restrictions in a smaller
open neighborhood. No manifold, orientation, or dimension assumption is used. -/
theorem exists_open_pointRestrictions_eq (n : ℕ) (K : Set X) (p : X)
    (hp : p ∈ interior K) (a b : integralRelativeHomology n Kᶜ)
    (hab : pointRestriction n K p (interior_subset hp) a =
      pointRestriction n K p (interior_subset hp) b) :
    ∃ U : Set X, IsOpen U ∧ p ∈ U ∧ ∃ hUK : U ⊆ K,
      ∀ x (hx : x ∈ U), pointRestriction n K x (hUK hx) a =
        pointRestriction n K x (hUK hx) b := by
  have hz : pointRestriction n K p (interior_subset hp) (a - b) = 0 := by
    rw [map_sub, hab, sub_self]
  obtain ⟨L, _, hpL, _, hzero⟩ := exists_compact_neighborhood_relative_restriction_eq_zero
    n K univ p (interior_subset hp) isOpen_univ (mem_univ p) (a - b) hz
  refine ⟨interior K ∩ interior L, isOpen_interior.inter isOpen_interior, ⟨hp, hpL⟩,
    fun _ hx => interior_subset hx.1, ?_⟩
  intro x hx
  have hxKL : x ∈ K ∩ L := ⟨interior_subset hx.1, interior_subset hx.2⟩
  have he := congrArg (pointRestriction n (K ∩ L) x hxKL) hzero
  change pointRestriction n (K ∩ L) x hxKL
    (relativeRestriction n K (K ∩ L) inter_subset_left (a - b)) = _ at he
  rw [pointRestriction_restrict, map_zero, map_sub] at he
  exact sub_eq_zero.mp he

section Charts

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [ChartedSpace E X]

/-- The actual local homology chart map, translated to the origin in the model space. -/
@[expose]
def chartNormalization (n : ℕ) (p x : X) (hx : x ∈ (chartAt E p).source) :
    integralLocalHomology n x ≃ₗ[ℤ] integralLocalHomology n (0 : E) :=
  ((integralLocalHomologyOpenPartialHomeomorphIso n (chartAt E p) x hx) ≪≫
    integralRelativeHomologyHomeomorphIso n (Homeomorph.subRight (chartAt E p x))
      ({chartAt E p x}ᶜ : Set E) {0}ᶜ
      (fun _ hz => sub_ne_zero.mpr hz)
      (fun z hz heq => by
        apply hz
        change z + chartAt E p x = chartAt E p x at heq
        exact add_right_cancel (heq.trans (zero_add _).symm))).toLinearEquiv

omit [LocallyCompactSpace X] in
/-- A fixed normalized chart coordinate is realized by an actual relative class on
a compact neighborhood, using only topological charts. -/
theorem exists_compact_normalized_class (n : ℕ) (p x : X)
    (hx : x ∈ (chartAt E p).source) (c : integralLocalHomology n (0 : E)) :
    ∃ (K : Set X) (hK : K ⊆ (chartAt E p).source), IsCompact K ∧ x ∈ interior K ∧
      ∃ a : integralRelativeHomology n Kᶜ, ∀ y (hy : y ∈ K),
        chartNormalization n p y (hK hy) (pointRestriction n K y hy a) = c := by
  obtain ⟨K, hK, hc, hxK, a, ha, _⟩ :=
    exists_compact_chart_neighborhood_class n (chartAt E p) x hx c
  exact ⟨K, hK, hc, hxK, a, ha⟩

omit [LocallyCompactSpace X] in
/-- The coordinate change between two topological charts is locally constant on each
local homology class. The proof uses relative classes and equality of germs, not derivatives. -/
theorem chart_transition_locally_constant (n : ℕ) (p q x : X)
    (hxp : x ∈ (chartAt E p).source) (hxq : x ∈ (chartAt E q).source)
    (c : integralLocalHomology n (0 : E)) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ hU : U ⊆ (chartAt E p).source ∩ (chartAt E q).source,
        ∀ y (hy : y ∈ U),
          chartNormalization n q y (hU hy).2
            ((chartNormalization n p y (hU hy).1).symm c) =
          chartNormalization n q x hxq ((chartNormalization n p x hxp).symm c) := by
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  let d := chartNormalization n q x hxq ((chartNormalization n p x hxp).symm c)
  obtain ⟨K, hK, _, hxK, a, ha⟩ := exists_compact_normalized_class n p x hxp c
  obtain ⟨L, hL, _, hxL, b, hb⟩ := exists_compact_normalized_class n q x hxq d
  let a' := relativeRestriction n K (K ∩ L) inter_subset_left a
  let b' := relativeRestriction n L (K ∩ L) inter_subset_right b
  have hap (y : X) (hy : y ∈ K) :
      pointRestriction n K y hy a = (chartNormalization n p y (hK hy)).symm c := by
    apply (chartNormalization n p y (hK hy)).injective
    rw [ha y hy, LinearEquiv.apply_symm_apply]
  have hxKL : x ∈ interior (K ∩ L) := by
    rw [interior_inter]
    exact ⟨hxK, hxL⟩
  have hab : pointRestriction n (K ∩ L) x (interior_subset hxKL) a' =
      pointRestriction n (K ∩ L) x (interior_subset hxKL) b' := by
    dsimp only [a', b']
    rw [pointRestriction_restrict, pointRestriction_restrict]
    apply (chartNormalization n q x hxq).injective
    rw [hap x (interior_subset hxK), hb x (interior_subset hxL)]
  obtain ⟨U, hUo, hxU, hUKL, hUeq⟩ :=
    exists_open_pointRestrictions_eq n (K ∩ L) x hxKL a' b' hab
  refine ⟨U, hUo, hxU, fun y hy => ⟨hK (hUKL hy).1, hL (hUKL hy).2⟩, ?_⟩
  intro y hy
  have heq := hUeq y hy
  dsimp only [a', b'] at heq
  rw [pointRestriction_restrict, pointRestriction_restrict] at heq
  rw [← hap y (hUKL hy).1, heq, hb y (hUKL hy).2]

end Charts

end Smoothability.TopOrientation
