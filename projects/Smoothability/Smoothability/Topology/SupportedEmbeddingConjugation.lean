/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.OpenEmbeddingFamilyIncidence
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.ContinuousOn

/-! # Supported conjugation by original, possibly nononto, open embeddings

On the actual image of `f p`, the map is the conjugate of `θ p` by `f p`;
outside that image it is the identity. The inverse is the same construction
using `(θ p).symm`. A common compact support for `θ` gives joint continuity:
the actual incidence is open, and the complement of the closed family image
of that compact support is a second open set where the map is the identity.

No common image, surjectivity of `f p`, inverse-support assumption, or
continuity of the extended conjugation is supplied as a hypothesis.
The parameter space is arbitrary; its Hausdorffness or compactness is unused.

Reference: J. M. Kister, *Microbundles are Fibre Bundles*, Annals of
Mathematics (2) 80 (1964), p.191, the two supported conjugations in the proof
of the useful lemma. Consulted primary scan:
`work/ks-references/Kister1964Microbundles.pdf`, from
https://www.maths.gla.ac.uk/~mpowell/Kister%201964.pdf.
This constructs that supported-conjugation ingredient; it is not a claim
of the entire useful lemma or of the global microbundle theorem.
-/

public section
noncomputable section

open Set Topology Metric

namespace Smoothability.SupportedEmbeddingConjugation

open OpenEmbeddingFamily

section OriginalMaps

variable {P E : Type*} [TopologicalSpace E]

/-- The family image of the original support set, as a literal subset of
the original parameter-by-target product. -/
@[expose] def supportImage (f : P → C(E, E)) (K : Set E) : Set (P × E) :=
  {z | z.2 ∈ f z.1 '' K}

theorem supportImage_subset_incidence (f : P → C(E, E)) (K : Set E) :
    supportImage f K ⊆ incidence f := by
  rintro z ⟨x, _, hx⟩
  exact ⟨x, hx⟩

/-- Literal conjugation on the actual image, extended by identity elsewhere.
Only the original embedding-range inverse is used. -/
@[expose] def map (f : P → C(E, E)) (hf : ∀ p, IsOpenEmbedding (f p))
    (θ : P → E ≃ₜ E) (z : P × E) : E := by
  classical
  exact if hz : z ∈ incidence f then
    f z.1 (θ z.1 (inverseCoordinate f hf ⟨z, hz⟩))
  else z.2

theorem map_of_mem (f : P → C(E, E)) (hf : ∀ p, IsOpenEmbedding (f p))
    (θ : P → E ≃ₜ E) (z : P × E) (hz : z ∈ incidence f) :
    map f hf θ z = f z.1 (θ z.1 (inverseCoordinate f hf ⟨z, hz⟩)) := by
  classical
  exact dite_eq_left hz

theorem map_of_not_mem (f : P → C(E, E)) (hf : ∀ p, IsOpenEmbedding (f p))
    (θ : P → E ≃ₜ E) (z : P × E) (hz : z ∉ incidence f) :
    map f hf θ z = z.2 := by
  classical
  exact dite_eq_right hz

/-- Conjugation acts by the prescribed original homeomorphism on every
original point of the embedding image. -/
theorem map_apply (f : P → C(E, E)) (hf : ∀ p, IsOpenEmbedding (f p))
    (θ : P → E ≃ₜ E) (p : P) (x : E) :
    map f hf θ (p, f p x) = f p (θ p x) := by
  rw [map_of_mem f hf θ (p, f p x) (show (p, f p x) ∈ incidence f from ⟨x, rfl⟩),
    inverseCoordinate_apply]

/-- The inverse formula follows on the actual range and on its complement
separately, without any continuity or support assumption. -/
theorem map_symm_map (f : P → C(E, E)) (hf : ∀ p, IsOpenEmbedding (f p))
    (θ : P → E ≃ₜ E) (z : P × E) :
    map f hf (fun p => (θ p).symm) (z.1, map f hf θ z) = z.2 := by
  classical
  rcases z with ⟨p, y⟩
  by_cases hy : (p, y) ∈ incidence f
  · change y ∈ range (f p) at hy
    obtain ⟨x, rfl⟩ := hy
    rw [map_apply, map_apply, (θ p).symm_apply_apply]
  · rw [map_of_not_mem f hf θ (p, y) hy,
      map_of_not_mem f hf (fun p => (θ p).symm) (p, y) hy]

/-- An actual homeomorphism fixing the complement of K has an inverse
fixing that same complement; no invariance premise on K is required. -/
theorem symm_fixed (θ : P → E ≃ₜ E) (K : Set E)
    (hfix : ∀ p x, x ∉ K → θ p x = x) :
    ∀ p x, x ∉ K → (θ p).symm x = x := by
  intro p x hx
  apply (θ p).injective
  rw [(θ p).apply_symm_apply, hfix p x hx]

/-- Outside the actual image of the original support, the extension is
the identity, including points in the embedding image whose preimage
lies outside K. -/
theorem map_of_not_mem_supportImage (f : P → C(E, E))
    (hf : ∀ p, IsOpenEmbedding (f p)) (θ : P → E ≃ₜ E) (K : Set E)
    (hfix : ∀ p x, x ∉ K → θ p x = x)
    (z : P × E) (hz : z ∉ supportImage f K) : map f hf θ z = z.2 := by
  classical
  by_cases hi : z ∈ incidence f
  · have hx : inverseCoordinate f hf ⟨z, hi⟩ ∉ K := by
      intro hxK
      exact hz ⟨inverseCoordinate f hf ⟨z, hi⟩, hxK,
        apply_inverseCoordinate f hf ⟨z, hi⟩⟩
    rw [map_of_mem f hf θ z hi, hfix z.1 _ hx]
    exact apply_inverseCoordinate f hf ⟨z, hi⟩
  · exact map_of_not_mem f hf θ z hi

/-- If both original maps fix the origin, so does the extended conjugate. -/
theorem map_zero [Zero E] (f : P → C(E, E))
    (hf : ∀ p, IsOpenEmbedding (f p)) (θ : P → E ≃ₜ E)
    (hfzero : ∀ p, f p 0 = 0) (hθzero : ∀ p, θ p 0 = 0) (p : P) :
    map f hf θ (p, 0) = 0 := by
  calc
    map f hf θ (p, 0) = map f hf θ (p, f p 0) := by rw [hfzero p]
    _ = f p (θ p 0) := map_apply f hf θ p 0
    _ = 0 := by rw [hθzero p, hfzero p]

end OriginalMaps

section CompactSupport

variable {P E : Type*} [TopologicalSpace P] [TopologicalSpace E] [T2Space E]

/-- The family image of a fixed compact set is closed. This follows from
the actual closed equality graph and compact-factor projection, even when
the parameter space itself is not Hausdorff. -/
theorem isClosed_supportImage (f : P → C(E, E))
    (hjoint : Continuous fun z : P × E => f z.1 z.2)
    (K : Set E) (hK : IsCompact K) : IsClosed (supportImage f K) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let S : Set ((P × E) × K) := {z | f z.1.1 z.2.val = z.1.2}
  have hS : IsClosed S := isClosed_eq
    (hjoint.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)))
    (continuous_snd.comp continuous_fst)
  have hproj : Prod.fst '' S = supportImage f K := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.2.val, w.2.property, hw⟩
    · rintro ⟨x, hx, hfx⟩
      exact ⟨(z, ⟨x, hx⟩), hfx, rfl⟩
  rw [← hproj]
  exact isClosedMap_fst_of_compactSpace S hS

end CompactSupport

section FiniteDimensional

variable {P E : Type*} [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Joint continuity on the literal incidence uses the already proved
joint inverse-coordinate theorem, not an additional inverse-continuity grant. -/
theorem continuousOn_map_incidence (f : P → C(E, E))
    (hf : ∀ p, IsOpenEmbedding (f p)) (hcont : Continuous f)
    (hzero : ∀ p, f p 0 = 0) (θ : P → E ≃ₜ E)
    (hθ : Continuous fun z : P × E => θ z.1 z.2) :
    ContinuousOn (map f hf θ) (incidence f) := by
  have heval : Continuous fun z : P × E => f z.1 z.2 :=
    ContinuousMap.continuous_uncurry_of_continuous (⟨f, hcont⟩ : C(P, C(E, E)))
  have hinv : Continuous (inverseCoordinate f hf) :=
    continuous_inverseCoordinate f hf hcont hzero
  have hc : Continuous fun z : incidence f =>
      f z.val.1 (θ z.val.1 (inverseCoordinate f hf z)) :=
    heval.comp ((continuous_fst.comp continuous_subtype_val).prodMk
      (hθ.comp ((continuous_fst.comp continuous_subtype_val).prodMk hinv)))
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact hc.congr fun z => (map_of_mem f hf θ z.val z.property).symm

/-- Joint continuity of the actual identity extension. The open cover is
the original incidence together with the complement of the closed family
image of K; these two sets cover because that image lies in the incidence. -/
theorem continuous_map (f : P → C(E, E))
    (hf : ∀ p, IsOpenEmbedding (f p)) (hcont : Continuous f)
    (hzero : ∀ p, f p 0 = 0) (θ : P → E ≃ₜ E)
    (hθ : Continuous fun z : P × E => θ z.1 z.2)
    (K : Set E) (hK : IsCompact K) (hfix : ∀ p x, x ∉ K → θ p x = x) :
    Continuous (map f hf θ) := by
  classical
  have heval : Continuous fun z : P × E => f z.1 z.2 :=
    ContinuousMap.continuous_uncurry_of_continuous (⟨f, hcont⟩ : C(P, C(E, E)))
  have hU := continuousOn_map_incidence f hf hcont hzero θ hθ
  have hV : ContinuousOn (map f hf θ) (supportImage f K)ᶜ :=
    continuous_snd.continuousOn.congr fun z hz =>
      map_of_not_mem_supportImage f hf θ K hfix z hz
  have hcover : incidence f ∪ (supportImage f K)ᶜ = univ := by
    apply eq_univ_of_forall
    intro z
    by_cases hz : z ∈ supportImage f K
    · exact Or.inl (supportImage_subset_incidence f K hz)
    · exact Or.inr hz
  have hc := hU.union_of_isOpen hV (isOpen_incidence f hf hcont hzero)
    (isClosed_supportImage f heval K hK).isOpen_compl
  rw [hcover] at hc
  exact continuousOn_univ.mp hc

/-- The identity extension is an actual homeomorphism of each original
target model. Its inverse and inverse support are derived, not supplied. -/
@[expose] def homeomorph (f : P → C(E, E))
    (hf : ∀ p, IsOpenEmbedding (f p)) (hcont : Continuous f)
    (hzero : ∀ p, f p 0 = 0) (θ : P → E ≃ₜ E)
    (hθ : Continuous fun z : P × E => θ z.1 z.2)
    (hθinv : Continuous fun z : P × E => (θ z.1).symm z.2)
    (K : Set E) (hK : IsCompact K) (hfix : ∀ p x, x ∉ K → θ p x = x)
    (p : P) : E ≃ₜ E where
  toFun y := map f hf θ (p, y)
  invFun y := map f hf (fun p => (θ p).symm) (p, y)
  left_inv y := map_symm_map f hf θ (p, y)
  right_inv y := by
    simpa only [Homeomorph.symm_symm] using
      map_symm_map f hf (fun p => (θ p).symm) (p, y)
  continuous_toFun := (continuous_map f hf hcont hzero θ hθ K hK hfix).comp
    (continuous_const.prodMk continuous_id)
  continuous_invFun :=
    (continuous_map f hf hcont hzero (fun p => (θ p).symm) hθinv K hK
      (symm_fixed θ K hfix)).comp (continuous_const.prodMk continuous_id)

/-- The parameter-preserving total conjugation is also an actual
homeomorphism, including its jointly continuous derived inverse. -/
@[expose] def totalHomeomorph (f : P → C(E, E))
    (hf : ∀ p, IsOpenEmbedding (f p)) (hcont : Continuous f)
    (hzero : ∀ p, f p 0 = 0) (θ : P → E ≃ₜ E)
    (hθ : Continuous fun z : P × E => θ z.1 z.2)
    (hθinv : Continuous fun z : P × E => (θ z.1).symm z.2)
    (K : Set E) (hK : IsCompact K) (hfix : ∀ p x, x ∉ K → θ p x = x) :
    (P × E) ≃ₜ (P × E) where
  toFun z := (z.1, map f hf θ z)
  invFun z := (z.1, map f hf (fun p => (θ p).symm) z)
  left_inv z := Prod.ext rfl (map_symm_map f hf θ z)
  right_inv z := by
    refine Prod.ext (by rfl) ?_
    simpa only [Homeomorph.symm_symm] using
      map_symm_map f hf (fun p => (θ p).symm) z
  continuous_toFun := continuous_fst.prodMk (continuous_map f hf hcont hzero θ hθ K hK hfix)
  continuous_invFun := continuous_fst.prodMk
    (continuous_map f hf hcont hzero (fun p => (θ p).symm) hθinv K hK
      (symm_fixed θ K hfix))

/-- Thin norm-support specialization. The support is the actual closed ball
in the original finite-dimensional model. No positive-radius assumption is
needed: radius zero and an empty negative-radius ball are included. -/
@[expose] def homeomorphOfNormSupport (f : P → C(E, E))
    (hf : ∀ p, IsOpenEmbedding (f p)) (hcont : Continuous f)
    (hzero : ∀ p, f p 0 = 0) (θ : P → E ≃ₜ E)
    (hθ : Continuous fun z : P × E => θ z.1 z.2)
    (hθinv : Continuous fun z : P × E => (θ z.1).symm z.2)
    (d : ℝ) (hfix : ∀ p x, d < ‖x‖ → θ p x = x) (p : P) : E ≃ₜ E :=
  homeomorph f hf hcont hzero θ hθ hθinv (closedBall (0 : E) d)
    (isCompact_closedBall (0 : E) d)
    (fun p x hx => hfix p x (lt_of_not_ge
      (fun hn => hx (mem_closedBall_zero_iff.mpr hn)))) p

end FiniteDimensional

end Smoothability.SupportedEmbeddingConjugation
