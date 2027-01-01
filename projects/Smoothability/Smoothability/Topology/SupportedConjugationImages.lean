/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.SupportedEmbeddingConjugation
public import Mathlib.Data.Set.Function

/-! # Images and support preservation for the original extended conjugation

These are algebraic properties of the actual piecewise conjugation already
constructed in `SupportedEmbeddingConjugation`. They use no topology on the
parameter space, no compact support, and no continuity of the parameter
families. The support and fixed set are chosen at a single parameter, so
they may vary arbitrarily with that parameter.

In particular, preservation of a set containing the supported image is
derived from the actual inverse formula and pointwise fixity on the
complement; invariance is not supplied as an extra hypothesis.

Reference: J. M. Kister, *Microbundles are Fibre Bundles*, Annals of
Mathematics (2) 80 (1964), p.191, the supported conjugations in the useful
lemma. These are only the image and preservation identities used there.
-/

public section
noncomputable section

open Set Topology

namespace Smoothability.SupportedEmbeddingConjugation

open OpenEmbeddingFamily

variable {P E : Type*} [TopologicalSpace E]

/-- On any original image set, extended conjugation has exactly the image
prescribed by the original homeomorphism. No support hypothesis is needed. -/
theorem map_image_embedding (f : P → C(E, E))
    (hf : ∀ p, IsOpenEmbedding (f p)) (θ : P → E ≃ₜ E) (p : P) (S : Set E) :
    (fun y => map f hf θ (p, y)) '' (f p '' S) = f p '' (θ p '' S) := by
  calc
    (fun y => map f hf θ (p, y)) '' (f p '' S) =
        (fun x => map f hf θ (p, f p x)) '' S := Set.image_image _ _ _
    _ = (fun x => f p (θ p x)) '' S :=
      Set.image_congr fun x _ => map_apply f hf θ p x
    _ = f p '' (θ p '' S) := (Set.image_image _ _ _).symm

/-- The actual inverse conjugation gives bijectivity on the entire original
ambient space, including points outside the possibly proper embedding image. -/
theorem map_bijective (f : P → C(E, E))
    (hf : ∀ p, IsOpenEmbedding (f p)) (θ : P → E ≃ₜ E) (p : P) :
    Function.Bijective (fun y => map f hf θ (p, y)) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun y => map f hf (fun q => (θ q).symm) (p, y), ?_, ?_⟩
  · intro y
    exact map_symm_map f hf θ (p, y)
  · intro y
    simpa only [Homeomorph.symm_symm] using
      map_symm_map f hf (fun q => (θ q).symm) (p, y)

/-- Pointwise fixity passes to the original embedding image. Its image is
therefore itself by `Set.EqOn.image_eq_self`. -/
theorem map_eqOn_image (f : P → C(E, E))
    (hf : ∀ p, IsOpenEmbedding (f p)) (θ : P → E ≃ₜ E)
    (p : P) (S : Set E) (hfix : Set.EqOn (θ p) id S) :
    Set.EqOn (fun y => map f hf θ (p, y)) id (f p '' S) := by
  rintro y ⟨x, hx, rfl⟩
  change map f hf θ (p, f p x) = f p x
  rw [map_apply, hfix hx]
  rfl

/-- Fixity outside a support at the chosen parameter passes to the complement
of its actual image. This also covers points outside the whole embedding image. -/
theorem map_eqOn_compl_image (f : P → C(E, E))
    (hf : ∀ p, IsOpenEmbedding (f p)) (θ : P → E ≃ₜ E)
    (p : P) (K : Set E) (hfix : Set.EqOn (θ p) id Kᶜ) :
    Set.EqOn (fun y => map f hf θ (p, y)) id (f p '' K)ᶜ := by
  intro y hy
  change map f hf θ (p, y) = y
  by_cases hi : (p, y) ∈ incidence f
  · change y ∈ range (f p) at hi
    obtain ⟨x, rfl⟩ := hi
    have hx : x ∈ Kᶜ := fun hxK => hy ⟨x, hxK, rfl⟩
    rw [map_apply, hfix hx]
    rfl
  · exact map_of_not_mem f hf θ (p, y) hi

/-- Every ambient set containing the actual supported image is preserved.
This is a consequence of bijectivity and fixity on the complementary set,
with no invariance premise on either the support or the ambient set. -/
theorem map_image_eq_of_support_subset (f : P → C(E, E))
    (hf : ∀ p, IsOpenEmbedding (f p)) (θ : P → E ≃ₜ E)
    (p : P) (K S : Set E) (hfix : Set.EqOn (θ p) id Kᶜ)
    (hKS : f p '' K ⊆ S) :
    (fun y => map f hf θ (p, y)) '' S = S := by
  have heq : Set.EqOn (fun y => map f hf θ (p, y)) id Sᶜ := by
    intro y hy
    exact map_eqOn_compl_image f hf θ p K hfix
      (fun hyK => hy (hKS hyK))
  have hcompl := heq.image_eq_self
  rw [Set.image_compl_eq (map_bijective f hf θ p)] at hcompl
  exact compl_injective hcompl

end Smoothability.SupportedEmbeddingConjugation
