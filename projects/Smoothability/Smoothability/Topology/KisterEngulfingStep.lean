/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.KisterEngulfing
public import Smoothability.Topology.HomeomorphismFamilyPostcomposition

/-! # One original Kister embedding step

Postcompose the original embedding with the actual supported ambient family.
The resulting family retains every larger-disk containment whose radius is at
least the original support radius. This simultaneous preservation follows from
ambient bijectivity and complementary fixity, without an additional invariant
or a reverse global image-containment hypothesis.

Reference: J. M. Kister, *Microbundles are Fibre Bundles*, Annals of
Mathematics (2) 80 (1964), pp.191--193, useful lemma; pp.194--195, recursive
construction. Primary scan: work/ks-references/Kister1964Microbundles.pdf.
This is one supported step, not the infinite deformation or bundle reduction.
-/

public section
noncomputable section

open Set Topology Metric
open scoped unitInterval

namespace Smoothability.KisterEngulfing

section EmbeddingStep

variable {P E : Type*} [TopologicalSpace P] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- One original parametrized Kister embedding step. The single constructed
family simultaneously preserves every larger disk comparison above the support
radius, including all such comparisons needed by later recursive steps. The
statement covers every finite dimension, including the zero-dimensional model. -/
theorem exists_embeddingStep (g h : C(P, C(E, E)))
    (hg : ∀ p, IsOpenEmbedding (g p)) (hh : ∀ p, IsOpenEmbedding (h p))
    (hgzero : ∀ p, g p 0 = 0) (hhzero : ∀ p, h p 0 = 0)
    (hrange : ∀ p, range (h p) ⊆ range (g p))
    (a b c d : C(P, ℝ)) (ha : ∀ p, 0 ≤ a p) (hab : ∀ p, a p < b p)
    (hcd : ∀ p, c p < d p)
    (hsub : ∀ p, h p '' closedBall (0 : E) (b p) ⊆
      g p '' closedBall (0 : E) (c p)) :
    ∃ A : C(P × I, C(E, E)),
      (∀ p t, IsOpenEmbedding (A (p, t)) ∧ A (p, t) 0 = 0) ∧
      (∀ p, A (p, 0) = h p) ∧
      (∀ p t, Set.EqOn (A (p, t)) (h p) (closedBall (0 : E) (a p))) ∧
      (∀ p t, range (A (p, t)) ⊆ range (g p)) ∧
      (∀ p, g p '' closedBall (0 : E) (c p) ⊆
        A (p, 1) '' closedBall (0 : E) (b p)) ∧
      (∀ p t R, d p ≤ R →
        h p '' closedBall (0 : E) R ⊆ g p '' closedBall (0 : E) R →
        A (p, t) '' closedBall (0 : E) R ⊆ g p '' closedBall (0 : E) R) := by
  obtain ⟨Φ, hstart, hinner, houter, hengulf⟩ :=
    exists_usefulFamily g h hg hh hgzero hhzero hrange a b c d ha hab hcd hsub
  let H : C(P × I, C(E, E)) := h.comp (ContinuousMap.fst : C(P × I, P))
  let A : C(P × I, C(E, E)) := TopologicalHomeomorphismFamily.postcompose Φ H
  have hA (p : P) (t : I) (x : E) :
      A (p, t) x = Φ.fiberHomeomorph (p, t) (h p x) := rfl
  have hAimage (p : P) (t : I) (S : Set E) :
      A (p, t) '' S = Φ.fiberHomeomorph (p, t) '' (h p '' S) :=
    TopologicalHomeomorphismFamily.postcompose_image Φ H (p, t) S
  have hΦrange (p : P) (t : I) :
      Φ.fiberHomeomorph (p, t) '' range (g p) = range (g p) := by
    apply image_eq_of_bijective_of_fixed_complement (Φ.fiberHomeomorph (p, t))
      (Φ.fiberHomeomorph (p, t)).bijective
      (g p '' closedBall (0 : E) (d p)) (range (g p)) (houter p t)
    rintro y ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩
  refine ⟨A, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p t
    exact ⟨TopologicalHomeomorphismFamily.postcompose_isOpenEmbedding Φ H (fun q => hh q.1) (p, t),
      TopologicalHomeomorphismFamily.postcompose_zero Φ H (fun q => hhzero q.1) (p, t)⟩
  · intro p
    apply ContinuousMap.ext
    intro x
    exact (hA p 0 x).trans (hstart p (h p x))
  · intro p t x hx
    exact (hA p t x).trans (hinner p t ⟨x, hx, rfl⟩)
  · intro p t
    rintro y ⟨x, rfl⟩
    rw [hA, ← hΦrange p t]
    exact ⟨h p x, hrange p ⟨x, rfl⟩, rfl⟩
  · intro p
    rw [hAimage]
    exact hengulf p
  · intro p t R hdR hR
    have hK : g p '' closedBall (0 : E) (d p) ⊆ g p '' closedBall (0 : E) R :=
      Set.image_mono (closedBall_subset_closedBall hdR)
    have hpres := image_eq_of_bijective_of_fixed_complement
      (Φ.fiberHomeomorph (p, t)) (Φ.fiberHomeomorph (p, t)).bijective
      (g p '' closedBall (0 : E) (d p))
      (g p '' closedBall (0 : E) R) (houter p t) hK
    calc
      A (p, t) '' closedBall (0 : E) R =
          Φ.fiberHomeomorph (p, t) '' (h p '' closedBall (0 : E) R) := hAimage p t _
      _ ⊆ Φ.fiberHomeomorph (p, t) '' (g p '' closedBall (0 : E) R) :=
        Set.image_mono hR
      _ = g p '' closedBall (0 : E) R := hpres

end EmbeddingStep

end Smoothability.KisterEngulfing
