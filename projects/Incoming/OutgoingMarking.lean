/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu, Bennett Chow (Codex-assisted)
-/
import TwoSidedCheck
import DifferentialGeometry.Topology.MetricSpace.DenseExtension
import Mathlib.Tactic.Choose
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-! # Extend the outgoing marking in the compact embedded target

Only the ambient distance needs a linear bound. The inverse on the image
is continuous in the actual limiting metric. The construction leaves the
given family of markings unchanged at every nonpositive time.
-/

open Filter Set
open scoped ENNReal NNReal Topology

namespace MMPCheck.Projective

variable {G Y B : Type*} [MetricSpace Y] [CompactSpace Y] [MetricSpace B]

/-- Extend into the compact image. The target can be singular. -/
theorem outgoing_marking {Z : Type*} [MetricSpace Z] [CompactSpace Z]
    (a : G → Z) (b : G → Y) (ι : Y → B)
    (ha : DenseRange a) (hb : DenseRange b)
    (hi : Continuous ι) (hj : Function.Injective ι)
    (C : ℝ≥0) (horiz : ∀ x y,
      edist (ι (b x)) (ι (b y)) ≤ (C : ℝ≥0∞) * edist (a x) (a y)) :
    ∃ π : Z → Y, Continuous π ∧ (∀ x, π (a x) = b x) ∧ Function.Surjective π ∧
      LipschitzWith C (ι ∘ π) ∧
      ∀ ψ : Z → Y, Continuous ψ → (∀ x, ψ (a x) = b x) → ψ = π := by
  let e := (hi.isClosedEmbedding hj).isEmbedding.toHomeomorph
  have : CompactSpace (range ι) := e.compactSpace
  obtain ⟨F, hF, htrace⟩ := ha.exists_lipschitz_extension (e ∘ b) (K := C)
    (fun x y => horiz x y)
  let π := e.symm ∘ F
  have hc : Continuous π := e.symm.continuous.comp hF.continuous
  have ht (x : G) : π (a x) = b x := by
    simp only [π, Function.comp_apply, htrace, e.symm_apply_apply]
  have hsub : range b ⊆ range π := by
    rintro _ ⟨x, rfl⟩
    exact ⟨a x, ht x⟩
  refine ⟨π, hc, ht, fun y => closure_minimal hsub (isCompact_range hc).isClosed (hb y), ?_, ?_⟩
  · have h : ι ∘ π = Subtype.val ∘ F := by
      funext z
      exact congrArg Subtype.val (e.apply_symm_apply (F z))
    rw [h]
    exact fun x y => hF x y
  intro ψ hψ hψa
  funext z
  exact ha.induction_on z (isClosed_eq hψ hc) (fun x => (hψa x).trans (ht x).symm)

/-- Keep all incoming values and obtain a two-sided onto family. The final
two clauses are the marking and horizontal hypotheses for outgoing centers. -/
theorem outgoing_marking_family {Z : ℝ → Type*} [∀ t, MetricSpace (Z t)]
    [∀ t, CompactSpace (Z t)]
    (π₀ : ∀ t, Z t → Y) (a : ∀ t, G → Z t) (b : G → Y) (ι : Y → B)
    (onto : ∀ᶠ t in 𝓝[<] (0 : ℝ), Function.Surjective (π₀ t))
    (incoming : markedAt π₀ (𝓝[<] 0))
    (ha : ∀ᶠ t in 𝓝[>] (0 : ℝ), DenseRange (a t)) (hb : DenseRange b)
    (hi : Continuous ι) (hj : Function.Injective ι)
    (C : ℝ≥0) (horiz : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x y,
      edist (ι (b x)) (ι (b y)) ≤ (C : ℝ≥0∞) * edist (a t x) (a t y)) :
    ∃ π : ∀ t, Z t → Y, (∀ t, t ≤ 0 → π t = π₀ t) ∧
      (∀ᶠ t in 𝓝[≠] (0 : ℝ), Function.Surjective (π t)) ∧ markedAt π (𝓝[<] 0) ∧
      (∀ᶠ t in 𝓝[>] (0 : ℝ), Continuous (π t) ∧ ∀ x, π t (a t x) = b x) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x y,
        dist (ι (b x)) (ι (b y)) ≤ (C : ℝ) * dist (a t x) (a t y) := by
  let good (t : ℝ) := 0 < t ∧ DenseRange (a t) ∧ ∀ x y,
    edist (ι (b x)) (ι (b y)) ≤ (C : ℝ≥0∞) * edist (a t x) (a t y)
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have neg : ∀ᶠ t : ℝ in 𝓝[<] 0, t < 0 := self_mem_nhdsWithin
  have hg : ∀ᶠ t in 𝓝[>] 0, good t := pos.and (ha.and horiz)
  have pick (t : ℝ) : ∃ P : Z t → Y, (t ≤ 0 → P = π₀ t) ∧
      (good t → Continuous P ∧ (∀ x, P (a t x) = b x) ∧ Function.Surjective P ∧
        LipschitzWith C (ι ∘ P)) := by
    by_cases h : good t
    · obtain ⟨P, hc, he, hs, hL, _⟩ :=
        outgoing_marking (a t) b ι h.2.1 hb hi hj C h.2.2
      exact ⟨P, fun ht => (ht.not_gt h.1).elim, fun _ => ⟨hc, he, hs, hL⟩⟩
    exact ⟨π₀ t, fun _ => rfl, fun ht => (h ht).elim⟩
  choose π hfix hπ using pick
  refine ⟨π, hfix, ?_, ?_, ?_, ?_⟩
  · rw [← nhdsLT_sup_nhdsGT, eventually_sup]
    refine ⟨?_, hg.mono fun t ht => (hπ t ht).2.2.1⟩
    filter_upwards [neg, onto] with t ht hs
    rwa [hfix t ht.le]
  · intro ε hε
    filter_upwards [neg, incoming ε hε] with t ht he
    rwa [hfix t ht.le]
  · exact hg.mono fun t ht => ⟨(hπ t ht).1, (hπ t ht).2.1⟩
  filter_upwards [hg] with t ht
  intro x y
  obtain ⟨_, he, _, hL⟩ := hπ t ht
  simpa only [Function.comp_apply, he] using
    (lipschitzWith_iff_dist_le_mul.mp hL (a t x) (a t y))

end MMPCheck.Projective
