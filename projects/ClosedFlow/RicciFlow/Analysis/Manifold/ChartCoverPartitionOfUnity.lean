/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Topology.Bases
import Mathlib.Topology.LocallyFinite
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Basic.Real.Basic

/-! # Partitions of unity from local bumps, for an abstract class of regular functions

This module is the topological and normalisation part of a smooth partition of unity on a space
that is not a Mathlib manifold (for example a Ricci flow spacetime, whose charts have varying
dimension). Regularity is an abstract pointwise predicate `P f x` ("`f` is regular at `x`")
that is local (`LocalFunctionClass.congr`) and closed under constants, `+`, `-` and `*`
(`LocalFunctionClass`); no division is needed.

`exists_partition_of_localBumps`: on a second countable subset `S` of `X`, if every point of
`S` carries a bump `b` with values in `[0, 1]`, regular everywhere, equal to `1` near the point
and with `closure (support b) ⊆ W β` for some `β`, then there are weights `wt β ≥ 0`, regular at
every point of `S`, with the closure in `S` of `{wt β ≠ 0} ∩ S` inside `W β`, supports locally
finite on `S`, and `∑ᶠ β, wt β = 1` on `S`.

The construction is the classical one: take countably many bumps `b n` whose sets
`{b n = 1}°` cover `S` (second countability), set `F n = b n * ∏_{j < n} (1 - b j)`, so that
`∑_{n < k} F n = 1 - ∏_{j < k} (1 - b j)`, and group the `F n` by the index `β` of their bump.
Near a point where `b m = 1` all `F n` with `n > m` vanish, which gives local finiteness and
`∑ F n = 1` there.
-/

set_option autoImplicit false

open Set Filter Topology

namespace RicciFlow.Analysis

variable {X : Type*} [TopologicalSpace X]

/-- **A local class of real functions**: a pointwise predicate `P f x` that depends only on the
germ of `f` at `x` and is closed under constants, sums, differences and products. -/
structure LocalFunctionClass (P : (X → ℝ) → X → Prop) : Prop where
  /-- `P f x` depends only on the germ of `f` at `x`. -/
  congr : ∀ {f g : X → ℝ} {x : X}, f =ᶠ[𝓝 x] g → P f x → P g x
  /-- Constants are regular. -/
  const : ∀ (c : ℝ) (x : X), P (fun _ => c) x
  /-- Sums of regular functions are regular. -/
  add : ∀ {f g : X → ℝ} {x : X}, P f x → P g x → P (f + g) x
  /-- Differences of regular functions are regular. -/
  sub : ∀ {f g : X → ℝ} {x : X}, P f x → P g x → P (f - g) x
  /-- Products of regular functions are regular. -/
  mul : ∀ {f g : X → ℝ} {x : X}, P f x → P g x → P (f * g) x

namespace LocalFunctionClass

variable {P : (X → ℝ) → X → Prop}

/-- Finite sums of regular functions are regular. -/
theorem sum (hP : LocalFunctionClass P) {α : Type*} (s : Finset α) (f : α → X → ℝ) (x : X)
    (h : ∀ i ∈ s, P (f i) x) : P (fun z => ∑ i ∈ s, f i z) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hP.const 0 x
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact hP.add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Finite products of regular functions are regular. -/
theorem prod (hP : LocalFunctionClass P) {α : Type*} (s : Finset α) (f : α → X → ℝ) (x : X)
    (h : ∀ i ∈ s, P (f i) x) : P (fun z => ∏ i ∈ s, f i z) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hP.const 1 x
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact hP.mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end LocalFunctionClass

/-- Telescoping identity: `∑_{n < k} a n ∏_{j < n} (1 - a j) = 1 - ∏_{j < k} (1 - a j)`. -/
theorem sum_range_mul_prod_one_sub (a : ℕ → ℝ) (k : ℕ) :
    ∑ n ∈ Finset.range k, a n * ∏ j ∈ Finset.range n, (1 - a j) =
      1 - ∏ j ∈ Finset.range k, (1 - a j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Finset.prod_range_succ]
    ring

/-- **Partition of unity from local bumps.** On a second countable subset `S`, if every point of
`S` carries a regular bump with values in `[0, 1]`, equal to `1` near the point and with closed
support inside some `W β`, then there is a partition of unity on `S` by regular weights,
subordinate to `W` (closures taken in `S`) with supports locally finite on `S`. -/
theorem exists_partition_of_localBumps {P : (X → ℝ) → X → Prop} (hP : LocalFunctionClass P)
    {S : Set X} [SecondCountableTopology S] {ι : Type*} (W : ι → Set X)
    (hbump : ∀ x ∈ S, ∃ β, ∃ b : X → ℝ, (∀ z, 0 ≤ b z) ∧ (∀ z, b z ≤ 1) ∧ (∀ z, P b z) ∧
      b =ᶠ[𝓝 x] 1 ∧ closure (Function.support b) ⊆ W β) :
    ∃ wt : ι → X → ℝ, (∀ β x, 0 ≤ wt β x) ∧
      (∀ β, closure {x : S | wt β x ≠ 0} ⊆ Subtype.val ⁻¹' W β) ∧
      LocallyFinite (fun β => {x : S | wt β x ≠ 0}) ∧
      (∀ x ∈ S, ∑ᶠ β, wt β x = 1) ∧ ∀ β, ∀ x ∈ S, P (wt β) x := by
  classical
  rcases isEmpty_or_nonempty S with hS | hS
  · refine ⟨fun _ _ => 0, fun _ _ => le_rfl, ?_, fun x => isEmptyElim x,
      fun x hx => isEmptyElim (⟨x, hx⟩ : S), fun _ x hx => isEmptyElim (⟨x, hx⟩ : S)⟩
    intro β y _
    exact isEmptyElim y
  choose β b hb0 hb1 hbP hbone hbW using fun x : S => hbump x x.2
  -- countably many bumps whose sets `{b = 1}°` cover `S`
  obtain ⟨s, hsc, hsU⟩ := TopologicalSpace.countable_cover_nhds
    (f := fun x : S => Subtype.val ⁻¹' {z : X | b x =ᶠ[𝓝 z] 1})
    fun x => continuous_subtype_val.continuousAt.preimage_mem_nhds
      (Filter.EventuallyEq.eventuallyEq_nhds (hbone x))
  obtain ⟨e, hse⟩ := (Set.countable_iff_exists_subset_range).1 hsc
  have hcut : ∀ x : X, x ∈ S → ∃ m, ∀ᶠ z in 𝓝 x, b (e m) z = 1 := by
    intro x hx
    have hmem : (⟨x, hx⟩ : S) ∈ ⋃ y ∈ s, Subtype.val ⁻¹' {z : X | b y =ᶠ[𝓝 z] 1} := by
      rw [hsU]
      exact mem_univ _
    obtain ⟨y, hys, hy⟩ := mem_iUnion₂.1 hmem
    obtain ⟨m, rfl⟩ := hse hys
    have hy' : b (e m) =ᶠ[𝓝 x] 1 := hy
    exact ⟨m, hy'.mono fun z hz => by simpa using hz⟩
  -- the pieces `F n = b n * ∏_{j < n} (1 - b j)`
  obtain ⟨F, hF⟩ : ∃ F : ℕ → X → ℝ,
      ∀ n z, F n z = b (e n) z * ∏ j ∈ Finset.range n, (1 - b (e j) z) := ⟨_, fun _ _ => rfl⟩
  have hF0 : ∀ n z, 0 ≤ F n z := fun n z => by
    rw [hF]
    exact mul_nonneg (hb0 _ z) (Finset.prod_nonneg fun j _ => sub_nonneg.2 (hb1 _ z))
  have hFP : ∀ n z, P (F n) z := by
    intro n z
    have hfun : F n = fun z => b (e n) z * ∏ j ∈ Finset.range n, (1 - b (e j) z) :=
      funext (hF n)
    rw [hfun]
    exact hP.mul (hbP _ z) (hP.prod _ (fun j z => 1 - b (e j) z) z
      fun j _ => hP.sub (hP.const 1 z) (hbP _ z))
  have hFvan : ∀ m n z, b (e m) z = 1 → m < n → F n z = 0 := by
    intro m n z hz hmn
    rw [hF]
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_range.2 hmn) ?_)
    rw [hz, sub_self]
  have hFsupp : ∀ n z, F n z ≠ 0 → b (e n) z ≠ 0 := fun n z h => by
    rw [hF] at h
    exact left_ne_zero_of_mul h
  have hloc : ∀ m z, b (e m) z = 1 → ∀ γ : ι,
      (∑ᶠ n, if β (e n) = γ then F n z else 0) =
        ∑ n ∈ Finset.range (m + 1), if β (e n) = γ then F n z else 0 := by
    intro m z hz γ
    refine finsum_eq_sum_of_support_subset _ fun n hn => ?_
    rw [Finset.coe_range, mem_Iio]
    by_contra hlt
    simp [hFvan m n z hz (by omega)] at hn
  have hterm : ∀ γ : ι, ∀ y ∈ S, (∑ᶠ n, if β (e n) = γ then F n y else 0) ≠ 0 →
      ∃ n, β (e n) = γ ∧ F n y ≠ 0 := by
    intro γ y hy h
    obtain ⟨m, hm⟩ := hcut y hy
    rw [hloc m y hm.self_of_nhds γ] at h
    obtain ⟨n, -, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    by_cases hγ : β (e n) = γ
    · exact ⟨n, hγ, by rwa [ite_eq_left hγ] at hn⟩
    · exact (hn (ite_eq_right hγ)).elim
  have hHfin : LocallyFinite fun n => {y : S | F n y ≠ 0} := by
    intro x
    obtain ⟨m, hm⟩ := hcut x x.2
    refine ⟨Subtype.val ⁻¹' {z | b (e m) z = 1},
      continuous_subtype_val.continuousAt.preimage_mem_nhds hm, ?_⟩
    refine (Finset.range (m + 1)).finite_toSet.subset fun n hn => ?_
    obtain ⟨y, hy0, hy1⟩ := hn
    rw [Finset.coe_range, mem_Iio]
    by_contra hlt
    exact hy0 (hFvan m n y hy1 (by omega))
  -- the weights
  refine ⟨fun γ z => ∑ᶠ n, if β (e n) = γ then F n z else 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro γ z
    refine finsum_nonneg fun n => ?_
    split_ifs
    exacts [hF0 n z, le_rfl]
  · intro γ
    have hsub : {x : S | (∑ᶠ n, if β (e n) = γ then F n x else 0) ≠ 0} ⊆
        ⋃ n, {y : S | β (e n) = γ ∧ F n y ≠ 0} := by
      intro y hy
      obtain ⟨n, hnγ, hn⟩ := hterm γ y y.2 hy
      exact mem_iUnion.2 ⟨n, hnγ, hn⟩
    refine (closure_mono hsub).trans ?_
    rw [(hHfin.subset fun n y (hy : y ∈ {y : S | β (e n) = γ ∧ F n y ≠ 0}) =>
      hy.2).closure_iUnion]
    refine iUnion_subset fun n => ?_
    by_cases hγ : β (e n) = γ
    · subst hγ
      have hsub' : {y : S | β (e n) = β (e n) ∧ F n y ≠ 0} ⊆
          Subtype.val ⁻¹' Function.support (b (e n)) := fun y hy => hFsupp n y hy.2
      refine (closure_mono hsub').trans ?_
      refine (continuous_subtype_val.closure_preimage_subset _).trans ?_
      exact preimage_mono (hbW _)
    · have hemp : {y : S | β (e n) = γ ∧ F n y ≠ 0} = ∅ := by
        ext y
        simp [hγ]
      rw [hemp, closure_empty]
      exact empty_subset _
  · intro x
    obtain ⟨m, hm⟩ := hcut x x.2
    refine ⟨Subtype.val ⁻¹' {z | b (e m) z = 1},
      continuous_subtype_val.continuousAt.preimage_mem_nhds hm, ?_⟩
    refine (((Finset.range (m + 1)).finite_toSet).image fun n => β (e n)).subset ?_
    rintro γ ⟨y, hy0, hy1⟩
    obtain ⟨n, hnγ, hn⟩ := hterm γ y y.2 hy0
    refine ⟨n, ?_, hnγ⟩
    rw [Finset.coe_range, mem_Iio]
    by_contra hlt
    exact hn (hFvan m n y hy1 (by omega))
  · intro x hx
    obtain ⟨m, hm⟩ := hcut x hx
    have hm1 := hm.self_of_nhds
    rw [finsum_congr (hloc m x hm1), finsum_sum_comm]
    · have hone : ∀ n, (∑ᶠ γ, if β (e n) = γ then F n x else 0) = F n x := fun n => by
        rw [finsum_eq_single _ (β (e n)) fun γ hγ => ite_eq_right (Ne.symm hγ), ite_eq_left rfl]
      simp_rw [hone, hF]
      have htel := sum_range_mul_prod_one_sub (fun j => b (e j) x) (m + 1)
      rw [htel, Finset.prod_eq_zero (Finset.self_mem_range_succ m) (by simp [hm1]), sub_zero]
    · intro n _
      refine (finite_singleton (β (e n))).subset fun γ hγ => ?_
      by_contra hne
      exact hγ (ite_eq_right (Ne.symm hne))
  · intro γ x hx
    obtain ⟨m, hm⟩ := hcut x hx
    refine hP.congr (hm.mono fun z hz => (hloc m z hz γ).symm) ?_
    refine hP.sum _ _ x fun n _ => ?_
    by_cases hγ : β (e n) = γ
    · simpa only [ite_eq_left hγ] using hFP n x
    · simpa only [ite_eq_right hγ] using hP.const 0 x

end RicciFlow.Analysis
