/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Compactness.Compact

/-! # Image measure bounds: from local to compact

`eventually_measure_image_le_of_local`: let `Fᵢ : N → Xᵢ` be maps into measure spaces
`(Xᵢ, μᵢ)` and `ν` a measure on `N`. If every point of a compact `K ⊆ N` has an open
neighbourhood `O` such that for every `ε > 0`, eventually, `μᵢ(Fᵢ(A)) ≤ ν(A) + ε` for every
measurable `A ⊆ O`, then for every `ε > 0`, eventually, `μᵢ(Fᵢ(A)) ≤ ν(A) + ε` for every
measurable `A ⊆ K`.

Proof. Take a finite subcover `O_{z₁}, …, O_{z_m}` of `K` and induct on it: for a measurable
`A ⊆ O_z ∪ ⋃_{t} O`, split `A = (A ∩ O_z) ∪ (A ∖ O_z)`; the image measure is subadditive
(`measure_union_le`, no measurability of the images needed) and `ν` is additive on the two
measurable pieces (`measure_inter_add_sdiff`). Run it with `ε / (m + 1)`.
-/

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace RicciFlow.Analysis.Manifold

/-- **Local image measure bounds give a bound on a compact set.** See the module docstring. -/
theorem eventually_measure_image_le_of_local {N : Type*} [TopologicalSpace N]
    [MeasurableSpace N] [OpensMeasurableSpace N] {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) (F : ∀ i, N → X i) (ν : Measure N) {K : Set N}
    (hK : IsCompact K)
    (hloc : ∀ z ∈ K, ∃ O : Set N, IsOpen O ∧ z ∈ O ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∀ A : Set N, MeasurableSet A → A ⊆ O → μ i (F i '' A) ≤ ν A + ENNReal.ofReal ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ A : Set N, MeasurableSet A → A ⊆ K →
      μ i (F i '' A) ≤ ν A + ENNReal.ofReal ε := by
  classical
  choose! O hOo hzO hO using hloc
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover O fun z hz => (hOo z hz).mem_nhds (hzO z hz)
  set ε' : ℝ := ε / (t.card + 1) with hε'
  have hε'0 : 0 < ε' := by positivity
  -- the induction over the finite subcover
  have key : ∀ s : Finset N, (∀ z ∈ s, z ∈ K) → ∀ᶠ i in atTop, ∀ A : Set N, MeasurableSet A →
      A ⊆ (⋃ z ∈ s, O z) → μ i (F i '' A) ≤ ν A + s.card * ENNReal.ofReal ε' := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      refine Eventually.of_forall fun i A _ hA => ?_
      have hA0 : A = ∅ := by simpa using hA
      subst hA0
      simp
    | insert z s hzs ih =>
      intro hs
      have hzK : z ∈ K := hs z (Finset.mem_insert_self z s)
      filter_upwards [ih fun y hy => hs y (Finset.mem_insert_of_mem hy), hO z hzK ε' hε'0]
        with i hi hiz A hA hAs
      have h1 : A ∩ O z ⊆ O z := inter_subset_right
      have h2 : A \ O z ⊆ ⋃ y ∈ s, O y := by
        intro x hx
        have := hAs hx.1
        simp only [Finset.set_biUnion_insert, mem_union] at this
        exact this.resolve_left hx.2
      have hOm : MeasurableSet (O z) := (hOo z hzK).measurableSet
      calc μ i (F i '' A) = μ i (F i '' (A ∩ O z) ∪ F i '' (A \ O z)) := by
            rw [← image_union, inter_union_sdiff]
        _ ≤ μ i (F i '' (A ∩ O z)) + μ i (F i '' (A \ O z)) := measure_union_le _ _
        _ ≤ (ν (A ∩ O z) + ENNReal.ofReal ε') + (ν (A \ O z) + s.card * ENNReal.ofReal ε') :=
            add_le_add (hiz _ (hA.inter hOm) h1) (hi _ (hA.diff hOm) h2)
        _ = ν A + (insert z s).card * ENNReal.ofReal ε' := by
            rw [Finset.card_insert_of_notMem hzs, ← measure_inter_add_sdiff A hOm]
            push_cast
            ring
  filter_upwards [key t htK] with i hi A hA hAK
  refine (hi A hA (hAK.trans hcov)).trans (add_le_add le_rfl ?_)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hε', mul_div_assoc']
  rw [div_le_iff₀ (by positivity)]
  nlinarith

end RicciFlow.Analysis.Manifold
