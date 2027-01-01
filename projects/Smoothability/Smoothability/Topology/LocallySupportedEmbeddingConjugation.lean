/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.SupportedEmbeddingConjugation

/-! # Conjugation with locally uniform compact supports

The conjugation is exactly the previously constructed original piecewise
map. On a parameter neighbourhood with common compact support, its
restriction is the same construction for the restricted original family.
The fixed-support theorem gives continuity there, and continuity is local.

A continuous, possibly unbounded, support radius supplies these local
supports by taking `d q < d p + 1` and the actual closed ball of radius
`d p + 1`. No global radius bound or inverse-support premise is required.

The model is the original finite-dimensional real normed space, including
dimension zero; the parameter space is arbitrary. No positivity condition
on the radius and no compactness or separation condition on the parameter
space is needed. Joint inverse evaluation of the given original θ family
is retained as input; continuity of the conjugate is proved.

Reference: Kister, *Microbundles are Fibre Bundles*, Annals of Mathematics
(2) 80 (1964), p.191, the parameter-dependent supported conjugations in the
useful lemma; `work/ks-references/Kister1964Microbundles.pdf`,
https://www.maths.gla.ac.uk/~mpowell/Kister%201964.pdf.
This is the locally supported conjugation ingredient only.
-/

public section
noncomputable section

open Set Topology Metric

namespace Smoothability.SupportedEmbeddingConjugation

section ParameterRestriction

variable {P Q E : Type*} [TopologicalSpace E]

/-- Parameter restriction retains the exact original piecewise map, including
its actual embedding-range inverse. No continuity of the parameter map is
needed for this identity. -/
theorem map_parameter_pullback (φ : Q → P) (f : P → C(E, E))
    (hf : ∀ p, IsOpenEmbedding (f p)) (θ : P → E ≃ₜ E) (q : Q) (y : E) :
    map (fun q => f (φ q)) (fun q => hf (φ q)) (fun q => θ (φ q)) (q, y) =
      map f hf θ (φ q, y) := rfl

end ParameterRestriction

section SupportCondition

variable {P E : Type*} [TopologicalSpace P] [TopologicalSpace E]

/-- The actual homeomorphisms have a common compact support locally in the
original parameter topology. This is a support condition, not a continuity
or conjugation compatibility assumption. -/
@[expose] def LocallyUniformCompactSupport (θ : P → E ≃ₜ E) : Prop :=
  ∀ p, ∃ U : Set P, IsOpen U ∧ p ∈ U ∧
    ∃ K : Set E, IsCompact K ∧ ∀ q ∈ U, ∀ x, x ∉ K → θ q x = x

/-- The same neighbourhood and compact set support the original inverse
family, by injectivity; no invariance or inverse-support input is added. -/
theorem LocallyUniformCompactSupport.symm {θ : P → E ≃ₜ E}
    (hlocal : LocallyUniformCompactSupport θ) :
    LocallyUniformCompactSupport (fun p => (θ p).symm) := by
  intro p
  obtain ⟨U, hU, hp, K, hK, hfix⟩ := hlocal p
  refine ⟨U, hU, hp, K, hK, ?_⟩
  intro q hq x hx
  apply (θ q).injective
  rw [(θ q).apply_symm_apply, hfix q hq x hx]

end SupportCondition

section FiniteDimensional

variable {P E : Type*} [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A common support on any parameter subset gives continuity on its
actual inverse image in the original product. The subtype-to-product map
is explicit, so no alternative topology or restriction identity is granted. -/
theorem continuousOn_map_of_supportOn (f : P → C(E, E))
    (hf : ∀ p, IsOpenEmbedding (f p)) (hcont : Continuous f)
    (hzero : ∀ p, f p 0 = 0) (θ : P → E ≃ₜ E)
    (hθ : Continuous fun z : P × E => θ z.1 z.2)
    (U : Set P) (K : Set E) (hK : IsCompact K)
    (hfix : ∀ q ∈ U, ∀ x, x ∉ K → θ q x = x) :
    ContinuousOn (map f hf θ) (Prod.fst ⁻¹' U) := by
  have hθU : Continuous fun z : U × E => θ z.1.val z.2 :=
    hθ.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hrestricted : Continuous
      (map (fun q : U => f q.val) (fun q => hf q.val) (fun q => θ q.val)) :=
    continuous_map (fun q : U => f q.val) (fun q => hf q.val)
      (hcont.comp continuous_subtype_val) (fun q => hzero q.val)
      (fun q => θ q.val) hθU K hK (fun q x hx => hfix q.val q.property x hx)
  let V : Set (P × E) := Prod.fst ⁻¹' U
  let j : V → U × E := fun z => (⟨z.val.1, z.property⟩, z.val.2)
  have hj : Continuous j :=
    ((continuous_fst.comp continuous_subtype_val).subtype_mk
      (fun z => z.property)).prodMk (continuous_snd.comp continuous_subtype_val)
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact (hrestricted.comp hj).congr fun z =>
    map_parameter_pullback (fun q : U => q.val) f hf θ (j z).1 (j z).2

/-- Locally uniform compact supports suffice for actual joint continuity
of the previously constructed conjugation, without a global support bound. -/
theorem continuous_map_of_localSupport (f : P → C(E, E))
    (hf : ∀ p, IsOpenEmbedding (f p)) (hcont : Continuous f)
    (hzero : ∀ p, f p 0 = 0) (θ : P → E ≃ₜ E)
    (hθ : Continuous fun z : P × E => θ z.1 z.2)
    (hlocal : LocallyUniformCompactSupport θ) : Continuous (map f hf θ) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨U, hU, hp, K, hK, hfix⟩ := hlocal z.1
  exact (continuousOn_map_of_supportOn f hf hcont hzero θ hθ U K hK hfix).continuousAt
    ((hU.preimage continuous_fst).mem_nhds hp)

/-- A continuous variable support radius gives locally uniform compact
supports. The chosen local bound is d(p)+1, with no bound uniform in p. -/
theorem locallyUniformCompactSupport_of_variableRadius (θ : P → E ≃ₜ E)
    (d : P → ℝ) (hd : Continuous d)
    (hfix : ∀ p x, d p < ‖x‖ → θ p x = x) :
    LocallyUniformCompactSupport θ := by
  intro p
  refine ⟨{q | d q < d p + 1}, isOpen_Iio.preimage hd, lt_add_one (d p),
    closedBall (0 : E) (d p + 1), isCompact_closedBall (0 : E) (d p + 1), ?_⟩
  intro q hq x hx
  have hlarge : d p + 1 < ‖x‖ := lt_of_not_ge
    (fun hn => hx (mem_closedBall_zero_iff.mpr hn))
  exact hfix q x (hq.trans hlarge)

/-- The original conjugate is jointly continuous for a continuous radius,
including unbounded radii and radii passing through zero. -/
theorem continuous_map_of_variableRadius (f : P → C(E, E))
    (hf : ∀ p, IsOpenEmbedding (f p)) (hcont : Continuous f)
    (hzero : ∀ p, f p 0 = 0) (θ : P → E ≃ₜ E)
    (hθ : Continuous fun z : P × E => θ z.1 z.2)
    (d : P → ℝ) (hd : Continuous d)
    (hfix : ∀ p x, d p < ‖x‖ → θ p x = x) : Continuous (map f hf θ) :=
  continuous_map_of_localSupport f hf hcont hzero θ hθ
    (locallyUniformCompactSupport_of_variableRadius θ d hd hfix)

/-- The actual parameter-preserving total homeomorphism with only local
uniform support. Its inverse uses the same original piecewise conjugation
with θ.symm. Inverse support is derived from forward support; conjugate inverse
continuity uses the given original θ inverse evaluation and the local theorem. -/
@[expose] def totalHomeomorphOfLocalSupport (f : P → C(E, E))
    (hf : ∀ p, IsOpenEmbedding (f p)) (hcont : Continuous f)
    (hzero : ∀ p, f p 0 = 0) (θ : P → E ≃ₜ E)
    (hθ : Continuous fun z : P × E => θ z.1 z.2)
    (hθinv : Continuous fun z : P × E => (θ z.1).symm z.2)
    (hlocal : LocallyUniformCompactSupport θ) : (P × E) ≃ₜ (P × E) where
  toFun z := (z.1, map f hf θ z)
  invFun z := (z.1, map f hf (fun p => (θ p).symm) z)
  left_inv z := Prod.ext rfl (map_symm_map f hf θ z)
  right_inv z := by
    refine Prod.ext (by rfl) ?_
    simpa only [Homeomorph.symm_symm] using
      map_symm_map f hf (fun p => (θ p).symm) z
  continuous_toFun := continuous_fst.prodMk
    (continuous_map_of_localSupport f hf hcont hzero θ hθ hlocal)
  continuous_invFun := continuous_fst.prodMk
    (continuous_map_of_localSupport f hf hcont hzero (fun p => (θ p).symm)
      hθinv hlocal.symm)

/-- On the actual embedding image, the total homeomorphism applies the
original θ at the unchanged parameter and then the same original embedding. -/
theorem totalHomeomorphOfLocalSupport_apply_image (f : P → C(E, E))
    (hf : ∀ p, IsOpenEmbedding (f p)) (hcont : Continuous f)
    (hzero : ∀ p, f p 0 = 0) (θ : P → E ≃ₜ E)
    (hθ : Continuous fun z : P × E => θ z.1 z.2)
    (hθinv : Continuous fun z : P × E => (θ z.1).symm z.2)
    (hlocal : LocallyUniformCompactSupport θ) (p : P) (x : E) :
    totalHomeomorphOfLocalSupport f hf hcont hzero θ hθ hθinv hlocal (p, f p x) =
      (p, f p (θ p x)) :=
  Prod.ext rfl (map_apply f hf θ p x)

/-- The inverse retains the actual original inverse fibre coordinate. -/
theorem totalHomeomorphOfLocalSupport_symm_apply_image (f : P → C(E, E))
    (hf : ∀ p, IsOpenEmbedding (f p)) (hcont : Continuous f)
    (hzero : ∀ p, f p 0 = 0) (θ : P → E ≃ₜ E)
    (hθ : Continuous fun z : P × E => θ z.1 z.2)
    (hθinv : Continuous fun z : P × E => (θ z.1).symm z.2)
    (hlocal : LocallyUniformCompactSupport θ) (p : P) (x : E) :
    (totalHomeomorphOfLocalSupport f hf hcont hzero θ hθ hθinv hlocal).symm
        (p, f p x) = (p, f p ((θ p).symm x)) :=
  Prod.ext rfl (map_apply f hf (fun p => (θ p).symm) p x)

/-- The total homeomorphism for an arbitrary continuous support radius.
There is no global bound on d and no extra support condition on θ.symm. -/
@[expose] def totalHomeomorphOfVariableRadius (f : P → C(E, E))
    (hf : ∀ p, IsOpenEmbedding (f p)) (hcont : Continuous f)
    (hzero : ∀ p, f p 0 = 0) (θ : P → E ≃ₜ E)
    (hθ : Continuous fun z : P × E => θ z.1 z.2)
    (hθinv : Continuous fun z : P × E => (θ z.1).symm z.2)
    (d : P → ℝ) (hd : Continuous d) (hfix : ∀ p x, d p < ‖x‖ → θ p x = x) :
    (P × E) ≃ₜ (P × E) :=
  totalHomeomorphOfLocalSupport f hf hcont hzero θ hθ hθinv
    (locallyUniformCompactSupport_of_variableRadius θ d hd hfix)

end FiniteDimensional

end Smoothability.SupportedEmbeddingConjugation
