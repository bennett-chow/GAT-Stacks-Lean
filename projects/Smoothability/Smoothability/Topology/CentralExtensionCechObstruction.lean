/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.CentralExtensionCechTwist

/-! # The fixed-cover lifting criterion for a topological central extension

The initial continuous lift family is explicit: a general covering map need not admit a
continuous section over every overlap of an arbitrary cover. Once such a family is available,
the obstruction class is independent of its choice and vanishes precisely when the same
projected transitions admit continuous lifts satisfying the cocycle equation.
-/

public section
noncomputable section
open Topology

namespace Smoothability
variable {X ι A E G : Type*} [TopologicalSpace X]
  [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [Group G] [TopologicalSpace G]
  (U : ι → Set X) (S : GroupExtension (Multiplicative A) E G)
  (hS : IsEmbedding S.inl) (hc : S.inl.range ≤ Subgroup.center E)
  (g : CechContinuousCochain U G 1) (hg : IsCechOneCocycle U g)
  (l : CechContinuousCochain U E 1)
  (hl : ∀ (a : Fin 2 → ι) (x : cechOverlap U a), S.rightHom (l a x) = g a x)
  (l' : CechContinuousCochain U E 1)
  (hl' : ∀ (a : Fin 2 → ι) (x : cechOverlap U a), S.rightHom (l' a x) = g a x)

/-- The continuous kernel cochain comparing two lifts of the same projected transitions. -/
@[expose] def cechLiftDifference : CechContinuousCochain U A 1 :=
  fun a => extensionKernelCoordinate S hS (l' a * (l a)⁻¹) (by
    intro x
    simp only [ContinuousMap.mul_apply, ContinuousMap.inv_apply, map_mul, map_inv,
      hl, hl', mul_inv_cancel])

omit [IsTopologicalAddGroup A] in
/-- The comparison cochain changes the first lift into the second, on the original overlaps. -/
theorem cechLiftTwist_difference :
    cechLiftTwist U S hS (cechLiftDifference U S hS g l hl l' hl') l = l' := by
  funext a
  apply ContinuousMap.ext
  intro x
  change S.inl (Multiplicative.ofAdd (cechLiftDifference U S hS g l hl l' hl' a x)) *
    l a x = l' a x
  rw [cechLiftDifference, extensionKernelCoordinate_inl]
  simp only [ContinuousMap.mul_apply, ContinuousMap.inv_apply, inv_mul_cancel_right]

/-- Any two choices of continuous lifts have the same class in the actual full Čech complex. -/
theorem cechLiftObstructionClass_independent :
    cechLiftObstructionClass U S hS hc g hg l' hl' =
      cechLiftObstructionClass U S hS hc g hg l hl := by
  apply (cechContinuousClass_eq_iff U 1 _ _).mpr
  let b := cechLiftDifference U S hS g l hl l' hl'
  refine ⟨b, ?_⟩
  change cechContinuousDifferential (R := ℤ) U 1 b =
    cechLiftDefect U S hS g hg l' hl' - cechLiftDefect U S hS g hg l hl
  have ht := cechLiftDefect_twist U S hS hc g hg l hl b
  have he : cechLiftTwist U S hS b l = l' :=
    cechLiftTwist_difference U S hS g l hl l' hl'
  rw [cechLiftDefect_congr U S hS g hg _ _ l' hl' he] at ht
  rw [ht]
  exact (add_sub_cancel_left _ _).symm

/-- A zero obstruction class produces continuous corrected transitions with the exact same
projection and the actual triple-overlap cocycle equation. -/
theorem cechLiftObstructionClass_eq_zero_iff :
    cechLiftObstructionClass U S hS hc g hg l hl = 0 ↔
      ∃ m : CechContinuousCochain U E 1,
        (∀ (a : Fin 2 → ι) (x : cechOverlap U a), S.rightHom (m a x) = g a x) ∧
          IsCechOneCocycle U m := by
  constructor
  · intro h
    obtain ⟨b, hb⟩ := (cechContinuousClass_eq_zero_iff U 1
      (cechLiftObstructionCocycle U S hS hc g hg l hl)).mp h
    let m := cechLiftTwist U S hS (-b) l
    have hm : ∀ (a : Fin 2 → ι) (x : cechOverlap U a), S.rightHom (m a x) = g a x :=
      fun a x => (cechLiftTwist_rightHom U S hS (-b) l a x).trans (hl a x)
    refine ⟨m, hm, (cechLiftDefect_eq_zero_iff U S hS g hg m hm).mp ?_⟩
    have ht := cechLiftDefect_twist U S hS hc g hg l hl (-b)
    change cechContinuousDifferential (R := ℤ) U 1 b =
      cechLiftDefect U S hS g hg l hl at hb
    rw [map_neg, hb, add_neg_cancel] at ht
    exact ht
  · rintro ⟨m, hm, hmc⟩
    rw [← cechLiftObstructionClass_independent U S hS hc g hg l hl m hm]
    exact cechLiftObstructionClass_zero_of_cocycle U S hS hc g hg m hm hmc

end Smoothability
