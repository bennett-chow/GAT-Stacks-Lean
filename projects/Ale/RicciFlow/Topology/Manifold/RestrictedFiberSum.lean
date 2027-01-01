/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted for new contributions by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.Manifold.CompactFiberSum
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open

/-! # Fiber sums supported inside a local-diffeomorphism domain

Restriction to an open source domain preserves the actual weighted fiber sum.
Consequently its smoothness needs local invertibility only around the compact
support, not on the entire original source.
-/

noncomputable section
open Set Function TopologicalSpace
open scoped Manifold ContDiff Topology

/-- Restricting the source to a set containing every nonzero weight preserves
the literal fiber sum, without any finiteness assumption. -/
theorem Function.fiberSum_restrict_eq {X Y A : Type*} [AddCommMonoid A]
    (f : X → Y) {w : X → A} {U : Set X} (hw : support w ⊆ U) (y : Y) :
    fiberSum (fun x : U => f x) (fun x : U => w x) y = fiberSum f w y := by
  classical
  unfold fiberSum
  rw [finsum_subtype_eq_finsum_cond (f := fun x : X => if f x = y then w x else 0),
    finsum_mem_def]
  apply finsum_congr
  intro x
  by_cases hx : x ∈ U
  · simp only [indicator_of_mem hx]
  · have hz : w x = 0 := notMem_support.mp (fun hn => hx (hw hn))
    simp only [indicator_of_notMem hx, hz, ite_self]

/-- A compactly supported function remains compactly supported after
restriction to any set containing its support closure. -/
theorem HasCompactSupport.comp_subtype_val_of_tsupport_subset
    {X A : Type*} [TopologicalSpace X] [R1Space X] [Zero A]
    {w : X → A} (hw : HasCompactSupport w) {U : Set X} (hU : tsupport w ⊆ U) :
    HasCompactSupport (fun x : U => w x) := by
  have hK : IsCompact ((Subtype.val : U → X) ⁻¹' tsupport w) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hw.isCompact (by
      intro x hx
      exact ⟨⟨x, hU hx⟩, rfl⟩)
  apply HasCompactSupport.of_support_subset_isCompact hK
  intro x hx
  exact subset_tsupport w hx

/-- Restriction to a source domain containing the counting set preserves the
actual fiber cardinality, including the convention for infinite sets. -/
theorem Function.ncard_fiber_restrict_eq {X Y : Type*} (f : X → Y)
    {A U : Set X} (hA : A ⊆ U) (y : Y) :
    {x : U | (x : X) ∈ A ∧ f x = y}.ncard = {x : X | x ∈ A ∧ f x = y}.ncard := by
  exact Set.ncard_preimage_of_injective_subset_range
    (f := (Subtype.val : U → X)) (s := {x : X | x ∈ A ∧ f x = y})
    Subtype.val_injective (fun x hx => ⟨⟨x, hA hx.1⟩, rfl⟩)

/-- Smoothness of the actual fiber sum requires local invertibility only on
an open set containing the compact support closure. -/
theorem IsLocalDiffeomorphOn.contMDiff_fiberSum_of_tsupport_subset
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace H X] [ChartedSpace H' Y] [T2Space X] [T2Space Y]
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : X → Y} (U : Opens X) (hf : IsLocalDiffeomorphOn I J ∞ f U)
    {w : X → A} (hw : ContMDiff I 𝓘(ℝ, A) ∞ w)
    (hs : HasCompactSupport w) (hU : tsupport w ⊆ U) :
    ContMDiff J 𝓘(ℝ, A) ∞ (fiberSum f w) := by
  have hrest := DifferentialGeometry.isLocalDiffeomorph_restrict_open U hf
  have hwr : ContMDiff I 𝓘(ℝ, A) ∞ (fun x : U => w x) :=
    hw.comp contMDiff_subtype_val
  have hsum := hrest.contMDiff_fiberSum hwr (hs.comp_subtype_val_of_tsupport_subset hU)
  have heq : fiberSum (fun x : U => f x) (fun x : U => w x) = fiberSum f w := by
    funext y
    exact fiberSum_restrict_eq f ((subset_tsupport w).trans hU) y
  rwa [heq] at hsum
