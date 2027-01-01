/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Neighborhood
public import Mathlib.Topology.DiscreteSubset

/-! # Covering criteria for topological group homomorphisms

A surjective open continuous homomorphism that is locally injective is a covering map.
The kernel acts on every fibre, and local injectivity gives disjoint kernel translates.
-/

public section

open Set Topology

namespace Smoothability

variable {E G : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [Group G] [TopologicalSpace G]

omit [TopologicalSpace G] in
/-- A homomorphism from a topological group with discrete kernel is locally injective. -/
theorem locallyInjective_hom_of_discrete_kernel (p : E →* G) [DiscreteTopology p.ker] :
    IsLocallyInjective p := by
  obtain ⟨U, hU, hUK⟩ := discreteTopology_subtype_iff'.mp
    (inferInstance : DiscreteTopology (p.ker : Set E)) 1 p.ker.one_mem
  have h1U : (1 : E) ∈ U := by
    have h : (1 : E) ∈ U ∩ p.ker := by rw [hUK]; exact mem_singleton 1
    exact h.1
  obtain ⟨V, hV, hVV⟩ := exists_nhds_split_inv (hU.mem_nhds h1U)
  obtain ⟨W, hWV, hW, h1W⟩ := mem_nhds_iff.mp hV
  intro x
  refine ⟨(fun y : E => x * y) '' W, (isOpenMap_mul_left x) W hW,
    ⟨1, h1W, mul_one x⟩, ?_⟩
  rintro u ⟨y, hy, rfl⟩ v ⟨z, hz, rfl⟩ h
  have hp : p y = p z := mul_left_cancel (by simpa only [map_mul] using h)
  have hyz : y / z ∈ U ∩ p.ker := by
    refine ⟨hVV y (hWV hy) z (hWV hz), ?_⟩
    change p (y / z) = 1
    rw [map_div, hp, div_self']
  rw [hUK, mem_singleton_iff, div_eq_one] at hyz
  exact congrArg (fun t => x * t) hyz

/-- An open surjective homomorphism with local injectivity is a covering map. -/
theorem isCoveringMap_of_open_surjective_locallyInjective_hom
    (p : E →ₜ* G) (hs : Function.Surjective p) (ho : IsOpenMap p)
    (hi : IsLocallyInjective p) : IsCoveringMap p := by
  have hq : IsQuotientCoveringMap p p.toMonoidHom.ker := by
    refine { ho.isQuotientMap p.continuous hs with
      continuous_const_smul := fun k => continuous_const.mul continuous_id
      apply_eq_iff_mem_orbit := ?_
      disjoint := ?_ }
    · intro x y
      constructor
      · intro hxy
        refine ⟨⟨x * y⁻¹, ?_⟩, ?_⟩
        · change p (x * y⁻¹) = 1
          rw [map_mul p, map_inv p, hxy, mul_inv_cancel]
        · change x * y⁻¹ * y = x
          simp
      · rintro ⟨k, rfl⟩
        change p (k.val * y) = p y
        rw [map_mul p, (show p k.val = 1 from k.property), one_mul]
    · intro x
      obtain ⟨U, hU, hxU, hiU⟩ := hi x
      refine ⟨U, hU.mem_nhds hxU, fun k hk => ?_⟩
      obtain ⟨z, ⟨y, hy, rfl⟩, hz⟩ := hk
      have heq : p (k.val * y) = p y := by
        rw [map_mul p, (show p k.val = 1 from k.property), one_mul]
      have he : k.val * y = y := hiU hz hy heq
      apply Subtype.ext
      exact mul_right_cancel (he.trans (one_mul y).symm)
  exact hq.isCoveringMap

/-- A surjective open continuous group homomorphism with discrete kernel is a covering. -/
theorem isCoveringMap_of_open_surjective_discrete_kernel
    (p : E →ₜ* G) [DiscreteTopology p.toMonoidHom.ker]
    (hs : Function.Surjective p) (ho : IsOpenMap p) : IsCoveringMap p :=
  isCoveringMap_of_open_surjective_locallyInjective_hom p hs ho
    (locallyInjective_hom_of_discrete_kernel p.toMonoidHom)

/-- A surjective group homomorphism that is a local homeomorphism is a covering map. -/
theorem isCoveringMap_of_surjective_localHomeomorph_hom
    (p : E →ₜ* G) (hs : Function.Surjective p) (hl : IsLocalHomeomorph p) :
    IsCoveringMap p :=
  isCoveringMap_of_open_surjective_locallyInjective_hom p hs hl.isOpenMap hl.isLocallyInjective

variable [IsTopologicalGroup G]

/-- A continuous homomorphism with a continuous local section at the identity is open.
The section need not send the identity to the identity; its value is normalized internally. -/
theorem isOpenMap_hom_of_local_section (p : E →ₜ* G) (s : G → E)
    (hc : ContinuousAt s 1) (hs : ∀ᶠ y in 𝓝 (1 : G), p (s y) = y) : IsOpenMap p := by
  let t : G → E := fun y => s y * (s 1)⁻¹
  have ht : Filter.Tendsto t (𝓝 1) (𝓝 1) := by
    have ht' : ContinuousAt t 1 := hc.mul continuousAt_const
    simpa only [ContinuousAt, t, mul_inv_cancel] using ht'
  have hpt : ∀ᶠ y in 𝓝 (1 : G), p (t y) = y := by
    filter_upwards [hs] with y hy
    dsimp [t]
    rw [map_mul p, map_inv p, hs.self_of_nhds, hy, inv_one, mul_one]
  have hm : Filter.map p (Filter.map t (𝓝 1)) = 𝓝 (1 : G) := by
    rw [Filter.map_map]
    exact (Filter.map_congr hpt).trans Filter.map_id
  apply IsTopologicalGroup.isOpenMap_iff_nhds_one.mpr
  rw [← hm]
  exact Filter.map_mono ht

/-- A surjective continuous homomorphism with discrete kernel and an actual local section
at the identity is a covering map. -/
theorem isCoveringMap_hom_of_local_section_discrete_kernel
    (p : E →ₜ* G) [DiscreteTopology p.toMonoidHom.ker]
    (hp : Function.Surjective p) (s : G → E)
    (hc : ContinuousAt s 1) (hs : ∀ᶠ y in 𝓝 (1 : G), p (s y) = y) : IsCoveringMap p :=
  isCoveringMap_of_open_surjective_discrete_kernel p hp (isOpenMap_hom_of_local_section p s hc hs)

/-- Finite kernels in a T1 group provide the discrete-kernel hypothesis automatically. -/
theorem isCoveringMap_hom_of_local_section_finite_kernel [T1Space E]
    (p : E →ₜ* G) [Finite p.toMonoidHom.ker]
    (hp : Function.Surjective p) (s : G → E)
    (hc : ContinuousAt s 1) (hs : ∀ᶠ y in 𝓝 (1 : G), p (s y) = y) : IsCoveringMap p :=
  isCoveringMap_hom_of_local_section_discrete_kernel p hp s hc hs

end Smoothability
