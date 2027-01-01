/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.KisterEngulfingStep

/-! # Surjectivity preservation in the actual Kister embedding step

The same actual ambient postcomposition used by the accepted finite step
preserves surjectivity of the original input at every time. The stronger
endpoint retains the original six clauses and exposes that additional law.
No surjectivity hypothesis is required, and both directions refer to the
original model and maps.

Reference: J. M. Kister, *Microbundles are Fibre Bundles*, Annals of
Mathematics (2) 80 (1964), useful lemma pp.191--193 and original surjective
locus preservation in the deformation, p.195. This is one finite step.
-/

public section
noncomputable section

open Set Topology Metric
open scoped unitInterval

namespace Smoothability.TopologicalHomeomorphismFamily

variable {Q E : Type*} [TopologicalSpace Q] [TopologicalSpace E]
  [Zero E] [LocallyCompactSpace E]

/-- An actual ambient fibre homeomorphism preserves exactly the original
surjective locus of the maps it postcomposes. -/
theorem postcompose_surjective_iff (Φ : TopologicalHomeomorphismFamily Q E)
    (h : C(Q, C(E, E))) (q : Q) :
    Function.Surjective (postcompose Φ h q) ↔ Function.Surjective (h q) := by
  change Function.Surjective (fun x => Φ.fiberHomeomorph q (h q x)) ↔
    Function.Surjective (h q)
  constructor
  · intro hsurj y
    obtain ⟨x, hx⟩ := hsurj (Φ.fiberHomeomorph q y)
    exact ⟨x, (Φ.fiberHomeomorph q).injective hx⟩
  · intro hsurj y
    obtain ⟨z, hz⟩ := (Φ.fiberHomeomorph q).surjective y
    obtain ⟨x, hx⟩ := hsurj z
    exact ⟨x, (congrArg (Φ.fiberHomeomorph q) hx).trans hz⟩

end Smoothability.TopologicalHomeomorphismFamily

namespace Smoothability.KisterEngulfing

section EmbeddingStep

variable {P E : Type*} [TopologicalSpace P] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- One original parametrized Kister embedding step. The single constructed
family simultaneously preserves every larger disk comparison above the support
radius, including all such comparisons needed by later recursive steps. The
statement covers every finite dimension, including the zero-dimensional model.
The actual postcomposition preserves the original surjective locus at every time. -/
theorem exists_embeddingStep_surjective (g h : C(P, C(E, E)))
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
        A (p, t) '' closedBall (0 : E) R ⊆ g p '' closedBall (0 : E) R) ∧
      (∀ p t, Function.Surjective (A (p, t)) ↔ Function.Surjective (h p)) := by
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
  refine ⟨A, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · intro p t
    exact TopologicalHomeomorphismFamily.postcompose_surjective_iff Φ H (p, t)

end EmbeddingStep

end Smoothability.KisterEngulfing
