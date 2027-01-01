/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.KisterEngulfingRadii
public import Smoothability.Topology.LocallySupportedEmbeddingConjugation
public import Smoothability.Topology.SupportedConjugationImages
public import Smoothability.Topology.VariableSupportedRadialIsotopy
public import Smoothability.Topology.HomeomorphismFamilyCompactOpen

/-! # The original parametrized supported engulfing construction

The three radii are derived from the original forward comparison and the
original disk-local reverse comparison. The auxiliary shrink is extended
through h, and the radial expansion is extended through g. Their actual
composition is sigma inverse after psi after sigma. Both directions are
jointly continuous on the original product, with variable compact supports.

Only the original forward range nesting is assumed. In particular, the
construction does not require reverse global range nesting, positive inner
radius, strict beta<c or gamma<a, globally bounded support, or a supplied
compatibility or engulfing equation.

Reference: J. M. Kister, *Microbundles are Fibre Bundles*, Annals of
Mathematics (2) 80 (1964), pp.191--193, the useful lemma and its parameter
continuity argument. Primary scan: work/ks-references/Kister1964Microbundles.pdf,
https://www.maths.gla.ac.uk/~mpowell/Kister%201964.pdf.
This is the finite supported construction, not the infinite Kister
deformation or the global microbundle reduction theorem.
-/

public section
noncomputable section

open Set Topology Metric
open scoped unitInterval

namespace Smoothability.KisterEngulfing

open KisterEngulfingRadii

section NontrivialModel

variable {P E : Type*} [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]

/-- The actual useful-lemma family on the original model. The forward range
nesting and original disk inclusion produce all three auxiliary radii.
The condition c>0 follows from the other assumptions and is not an extra input.
The returned family also supplies original compact-open group continuity via
`TopologicalHomeomorphismFamily.asContinuousMap`. -/
private theorem exists_usefulFamily_of_nontrivial (g h : C(P, C(E, E)))
    (hg : ∀ p, IsOpenEmbedding (g p)) (hh : ∀ p, IsOpenEmbedding (h p))
    (hgzero : ∀ p, g p 0 = 0) (hhzero : ∀ p, h p 0 = 0)
    (hrange : ∀ p, range (h p) ⊆ range (g p))
    (a b c d : C(P, ℝ)) (ha : ∀ p, 0 ≤ a p) (hab : ∀ p, a p < b p)
    (hcd : ∀ p, c p < d p)
    (hsub : ∀ p, h p '' closedBall (0 : E) (b p) ⊆
      g p '' closedBall (0 : E) (c p)) :
    ∃ Φ : TopologicalHomeomorphismFamily (P × I) E,
      (∀ p x, Φ.fiberHomeomorph (p, 0) x = x) ∧
      (∀ p t, Set.EqOn (Φ.fiberHomeomorph (p, t)) id
        (h p '' closedBall (0 : E) (a p))) ∧
      (∀ p t, Set.EqOn (Φ.fiberHomeomorph (p, t)) id
        (g p '' closedBall (0 : E) (d p))ᶜ) ∧
      (∀ p, g p '' closedBall (0 : E) (c p) ⊆
        Φ.fiberHomeomorph (p, 1) '' (h p '' closedBall (0 : E) (b p))) := by
  let α := forwardRadius g h hg hrange hgzero a
  let β := forwardRadius g h hg hrange hgzero b
  let γ := reverseRadius g h hg hrange hgzero hh hhzero a ha
  let r := shrinkParameters g h hg hrange hgzero hh hhzero a b ha hab
  have hα : ∀ p, 0 ≤ α p := forwardRadius_nonneg g h hg hrange hgzero a
  have hαβ : ∀ p, α p < β p :=
    forwardRadius_lt g h hg hrange hgzero hh hhzero a b ha hab
  have hβc : ∀ p, β p ≤ c p := fun p =>
    forwardRadius_le_of_disk_image_subset g h hg hrange hgzero b
      (fun q => (ha q).trans (hab q).le) p (c p) (hsub p)
  have hβd : ∀ p, β p < d p := fun p => (hβc p).trans_lt (hcd p)
  have hαc : ∀ p, α p < c p := fun p => (hαβ p).trans_le (hβc p)
  -- Extend the actual common-zero shrink through h.
  let τ : P → E ≃ₜ E := fun p => DegenerateRadialShrink.homeomorph (r p)
  have hτ : Continuous fun z : P × E => τ z.1 z.2 :=
    DegenerateRadialShrink.continuous_homeomorph.comp
      ((r.continuous.comp continuous_fst).prodMk continuous_snd)
  have hτinv : Continuous fun z : P × E => (τ z.1).symm z.2 :=
    DegenerateRadialShrink.continuous_homeomorph_symm.comp
      ((r.continuous.comp continuous_fst).prodMk continuous_snd)
  have hτfix : ∀ p x, b p < ‖x‖ → τ p x = x := fun p x hx =>
    DegenerateRadialShrink.homeomorph_of_le_norm (r p) x hx.le
  have hτzero : ∀ p, τ p 0 = 0 := fun p =>
    DegenerateRadialShrink.homeomorph_zero (r p)
  let σTotal := SupportedEmbeddingConjugation.totalHomeomorphOfVariableRadius
    h hh h.continuous hhzero τ hτ hτinv b b.continuous hτfix
  let shrinkFamily : TopologicalHomeomorphismFamily P E :=
    ⟨σTotal, ⟨fun _ => rfl, fun p => Prod.ext rfl
      (SupportedEmbeddingConjugation.map_zero h hh τ hhzero hτzero p)⟩⟩
  let s : P → E ≃ₜ E := shrinkFamily.fiberHomeomorph
  -- Extend the varying radial isotopy through g.
  let θ : P × I → E ≃ₜ E := fun q =>
    SupportedRadial.isotopy (α q.1) (β q.1) (c q.1) (d q.1)
      (hα q.1) (hαβ q.1) (hβd q.1) (hαc q.1) (hcd q.1) q.2
  have hθ : Continuous fun z : (P × I) × E => θ z.1 z.2 :=
    SupportedRadial.continuous_isotopy_of_parameters α.continuous β.continuous
      c.continuous d.continuous hα hαβ hβd hαc hcd
  have hθinv : Continuous fun z : (P × I) × E => (θ z.1).symm z.2 :=
    SupportedRadial.continuous_isotopy_symm_of_parameters α.continuous β.continuous
      c.continuous d.continuous hα hαβ hβd hαc hcd
  have hθfix : ∀ q x, d q.1 < ‖x‖ → θ q x = x := fun q x hx =>
    SupportedRadial.isotopy_of_le_norm (α q.1) (β q.1) (c q.1) (d q.1)
      (hα q.1) (hαβ q.1) (hβd q.1) (hαc q.1) (hcd q.1) q.2 x hx.le
  have hθzero : ∀ q, θ q 0 = 0 := by
    intro q
    change SupportedRadial.map (α q.1) (β q.1)
      ((1 - (q.2 : ℝ)) * β q.1 + (q.2 : ℝ) * c q.1) (d q.1) (0 : E) = 0
    exact SupportedRadial.map_zero _ _ _ _
  let gI : P × I → C(E, E) := fun q => g q.1
  let hgI : ∀ q, IsOpenEmbedding (gI q) := fun q => hg q.1
  let ψTotal := SupportedEmbeddingConjugation.totalHomeomorphOfVariableRadius
    gI hgI (g.continuous.comp continuous_fst) (fun q => hgzero q.1)
    θ hθ hθinv (fun q => d q.1) (d.continuous.comp continuous_fst) hθfix
  let ψ : TopologicalHomeomorphismFamily (P × I) E :=
    ⟨ψTotal, ⟨fun _ => rfl, fun q => Prod.ext rfl
      (SupportedEmbeddingConjugation.map_zero gI hgI θ
        (fun q => hgzero q.1) hθzero q)⟩⟩
  let v : P × I → E ≃ₜ E := ψ.fiberHomeomorph
  have hv_apply (q : P × I) (x : E) :
      v q x = SupportedEmbeddingConjugation.map gI hgI θ (q, x) := rfl
  let S : TopologicalHomeomorphismFamily (P × I) E :=
    TopologicalHomeomorphismFamily.pullback (ContinuousMap.fst : C(P × I, P)) shrinkFamily
  let Φ : TopologicalHomeomorphismFamily (P × I) E := S⁻¹ * ψ * S
  have hΦ (p : P) (t : I) (x : E) :
      Φ.fiberHomeomorph (p, t) x = (s p).symm (v (p, t) (s p x)) := rfl
  -- Derive support and exact image laws from the original maps.
  have hτoutside (p : P) : Set.EqOn (τ p) id (closedBall (0 : E) (b p))ᶜ := by
    intro x hx
    exact hτfix p x (lt_of_not_ge (fun hn => hx (mem_closedBall_zero_iff.mpr hn)))
  have hsoutside (p : P) :
      Set.EqOn (s p) id (h p '' closedBall (0 : E) (b p))ᶜ :=
    SupportedEmbeddingConjugation.map_eqOn_compl_image h hh τ p
      (closedBall (0 : E) (b p)) (hτoutside p)
  have hsHb (p : P) : s p '' (h p '' closedBall (0 : E) (b p)) =
      h p '' closedBall (0 : E) (b p) :=
    SupportedEmbeddingConjugation.map_image_eq_of_support_subset h hh τ p
      (closedBall (0 : E) (b p)) (h p '' closedBall (0 : E) (b p))
      (hτoutside p) Subset.rfl
  have hsGc (p : P) : s p '' (g p '' closedBall (0 : E) (c p)) =
      g p '' closedBall (0 : E) (c p) :=
    SupportedEmbeddingConjugation.map_image_eq_of_support_subset h hh τ p
      (closedBall (0 : E) (b p)) (g p '' closedBall (0 : E) (c p))
      (hτoutside p) (hsub p)
  have hsHa (p : P) : s p '' (h p '' closedBall (0 : E) (a p)) ⊆
      g p '' closedBall (0 : E) (α p) := by
    have heq : s p '' (h p '' closedBall (0 : E) (a p)) =
        h p '' closedBall (0 : E) (γ p) := by
      change (fun y => SupportedEmbeddingConjugation.map h hh τ (p, y)) ''
        (h p '' closedBall (0 : E) (a p)) = h p '' closedBall (0 : E) (γ p)
      rw [SupportedEmbeddingConjugation.map_image_embedding]
      exact congrArg (fun A : Set E => h p '' A)
        (DegenerateRadialShrink.homeomorph_image_closedBall (r p))
    rw [heq]
    exact image_reverseRadius_subset_image_forwardRadius g h hg hrange hgzero
      hh hhzero a ha p
  have hvinner (p : P) (t : I) :
      Set.EqOn (v (p, t)) id (g p '' closedBall (0 : E) (α p)) := by
    apply SupportedEmbeddingConjugation.map_eqOn_image gI hgI θ (p, t)
      (closedBall (0 : E) (α p))
    intro x hx
    exact SupportedRadial.isotopy_of_norm_le (α p) (β p) (c p) (d p)
      (hα p) (hαβ p) (hβd p) (hαc p) (hcd p) t x (mem_closedBall_zero_iff.mp hx)
  have hvoutside (p : P) (t : I) :
      Set.EqOn (v (p, t)) id (g p '' closedBall (0 : E) (d p))ᶜ := by
    apply SupportedEmbeddingConjugation.map_eqOn_compl_image gI hgI θ (p, t)
      (closedBall (0 : E) (d p))
    intro x hx
    exact hθfix (p, t) x
      (lt_of_not_ge (fun hn => hx (mem_closedBall_zero_iff.mpr hn)))
  have hvzero (p : P) (x : E) : v (p, 0) x = x := by
    by_cases hx : x ∈ range (g p)
    · obtain ⟨y, rfl⟩ := hx
      rw [hv_apply, SupportedEmbeddingConjugation.map_apply]
      change g p (SupportedRadial.isotopy (α p) (β p) (c p) (d p)
        (hα p) (hαβ p) (hβd p) (hαc p) (hcd p) 0 y) = g p y
      rw [SupportedRadial.isotopy_zero]
    · exact SupportedEmbeddingConjugation.map_of_not_mem gI hgI θ ((p, 0), x) hx
  have hvone (p : P) : v (p, 1) '' (g p '' closedBall (0 : E) (β p)) =
      g p '' closedBall (0 : E) (c p) := by
    have hθone : θ (p, 1) = SupportedRadial.homeomorph (α p) (β p) (c p) (d p)
        (hα p) (hαβ p) (hβd p) (hαc p) (hcd p) :=
      Homeomorph.ext fun x => SupportedRadial.isotopy_one (α p) (β p) (c p) (d p)
        (hα p) (hαβ p) (hβd p) (hαc p) (hcd p) x
    change (fun y => SupportedEmbeddingConjugation.map gI hgI θ ((p, 1), y)) ''
      (g p '' closedBall (0 : E) (β p)) = g p '' closedBall (0 : E) (c p)
    rw [SupportedEmbeddingConjugation.map_image_embedding, hθone,
      SupportedRadial.homeomorph_image_closedBall]
  -- Conjugate in the original order and prove the four geometric clauses.
  refine ⟨Φ, ?_, ?_, ?_, ?_⟩
  · intro p x
    rw [hΦ, hvzero, (s p).symm_apply_apply]
  · intro p t x hx
    have hsx : s p x ∈ g p '' closedBall (0 : E) (α p) := hsHa p ⟨x, hx, rfl⟩
    have hvx : v (p, t) (s p x) = s p x := hvinner p t hsx
    change Φ.fiberHomeomorph (p, t) x = x
    rw [hΦ, hvx, (s p).symm_apply_apply]
  · intro p t x hx
    have hxHb : x ∉ h p '' closedBall (0 : E) (b p) := by
      intro hxin
      exact hx ((Set.image_mono (closedBall_subset_closedBall (hcd p).le)) (hsub p hxin))
    have hsx : s p x = x := hsoutside p hxHb
    have hsinvx : (s p).symm x = x := by
      apply (s p).injective
      rw [(s p).apply_symm_apply, hsx]
    have hvx : v (p, t) x = x := hvoutside p t hx
    change Φ.fiberHomeomorph (p, t) x = x
    rw [hΦ, hsx, hvx, hsinvx]
  · intro p y hy
    have hsy : s p y ∈ g p '' closedBall (0 : E) (c p) := by
      rw [← hsGc p]
      exact ⟨y, hy, rfl⟩
    rw [← hvone p] at hsy
    obtain ⟨z, hz, hvz⟩ := hsy
    have hzHb : z ∈ h p '' closedBall (0 : E) (b p) :=
      image_forwardRadius_subset_image g h hg hrange hgzero hh hhzero b
        (fun q => (ha q).trans (hab q).le) p hz
    rw [← hsHb p] at hzHb
    obtain ⟨x, hx, hsx⟩ := hzHb
    refine ⟨x, hx, ?_⟩
    rw [hΦ, hsx, hvz, (s p).symm_apply_apply]

end NontrivialModel

variable {P E : Type*} [TopologicalSpace P] [NormedAddCommGroup E]

/-- In the actual zero model, the identity family has all the geometric
conclusions. Neither original map needs an additional surjectivity, embedding,
or disk-image hypothesis: every point is the original image h(0), with 0 in D_b. -/
theorem exists_usefulFamily_of_subsingleton [Subsingleton E]
    (g h : C(P, C(E, E))) (a b c d : C(P, ℝ))
    (ha : ∀ p, 0 ≤ a p) (hab : ∀ p, a p < b p) :
    ∃ Φ : TopologicalHomeomorphismFamily (P × I) E,
      (∀ p x, Φ.fiberHomeomorph (p, 0) x = x) ∧
      (∀ p t, Set.EqOn (Φ.fiberHomeomorph (p, t)) id
        (h p '' closedBall (0 : E) (a p))) ∧
      (∀ p t, Set.EqOn (Φ.fiberHomeomorph (p, t)) id
        (g p '' closedBall (0 : E) (d p))ᶜ) ∧
      (∀ p, g p '' closedBall (0 : E) (c p) ⊆
        Φ.fiberHomeomorph (p, 1) '' (h p '' closedBall (0 : E) (b p))) := by
  refine ⟨1, ?_, ?_, ?_, ?_⟩
  · intro p x
    rfl
  · intro p t x _
    rfl
  · intro p t x _
    rfl
  · intro p y _
    have hb : 0 ≤ b p := (ha p).trans (hab p).le
    refine ⟨y, ⟨0, ?_, Subsingleton.elim _ _⟩, rfl⟩
    exact mem_closedBall_zero_iff.mpr (by simpa only [norm_zero] using hb)

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The original parametrized useful lemma in every finite dimension,
including zero. The nontrivial branch uses the actual three-radius construction;
the zero branch uses the actual identity on the same original product. -/
theorem exists_usefulFamily (g h : C(P, C(E, E)))
    (hg : ∀ p, IsOpenEmbedding (g p)) (hh : ∀ p, IsOpenEmbedding (h p))
    (hgzero : ∀ p, g p 0 = 0) (hhzero : ∀ p, h p 0 = 0)
    (hrange : ∀ p, range (h p) ⊆ range (g p))
    (a b c d : C(P, ℝ)) (ha : ∀ p, 0 ≤ a p) (hab : ∀ p, a p < b p)
    (hcd : ∀ p, c p < d p)
    (hsub : ∀ p, h p '' closedBall (0 : E) (b p) ⊆
      g p '' closedBall (0 : E) (c p)) :
    ∃ Φ : TopologicalHomeomorphismFamily (P × I) E,
      (∀ p x, Φ.fiberHomeomorph (p, 0) x = x) ∧
      (∀ p t, Set.EqOn (Φ.fiberHomeomorph (p, t)) id
        (h p '' closedBall (0 : E) (a p))) ∧
      (∀ p t, Set.EqOn (Φ.fiberHomeomorph (p, t)) id
        (g p '' closedBall (0 : E) (d p))ᶜ) ∧
      (∀ p, g p '' closedBall (0 : E) (c p) ⊆
        Φ.fiberHomeomorph (p, 1) '' (h p '' closedBall (0 : E) (b p))) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · let : Subsingleton E := hE
    exact exists_usefulFamily_of_subsingleton g h a b c d ha hab
  · let : Nontrivial E := hE
    exact exists_usefulFamily_of_nontrivial g h hg hh hgzero hhzero hrange a b c d ha hab hcd hsub

end Smoothability.KisterEngulfing
