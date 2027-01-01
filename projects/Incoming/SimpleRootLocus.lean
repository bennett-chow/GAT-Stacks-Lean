/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted isolated check for the Chow–Lu exceptional-fiber proof.
-/
import NormalizationOpen
import RootApproximation
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! # The good set in the normalization, assuming its simple root locus is connected -/

noncomputable section

open Set

namespace MMPCheck

/-- A closed map need only have singleton fibers over the chosen subset.
Outside it, branches can collide or fail to be distinguished. -/
theorem preconnected_preimage_unique {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : X → Y) (hf : IsClosedMap f)
    (K : Set Y) (hk : IsPreconnected K) (lift : ∀ y ∈ K, ∃! x, f x = y) :
    IsPreconnected (f ⁻¹' K) := by
  apply isPreconnected_closed_iff.mpr
  intro u v hu hv hcov h₁ h₂
  have cov : K ⊆ (f '' u) ∪ (f '' v) := by
    intro y hy
    obtain ⟨x, rfl, _⟩ := lift y hy
    rcases hcov (show x ∈ f ⁻¹' K from hy) with h | h
    · exact Or.inl ⟨x, h, rfl⟩
    · exact Or.inr ⟨x, h, rfl⟩
  have hit (s : Set X) (h : (f ⁻¹' K ∩ s).Nonempty) : (K ∩ f '' s).Nonempty := by
    obtain ⟨x, hx, hs⟩ := h
    exact ⟨f x, hx, x, hs, rfl⟩
  obtain ⟨y, hy, ⟨a, ha, ea⟩, b, hb, eb⟩ :=
    isPreconnected_closed_iff.mp hk _ _ (hf u hu) (hf v hv) cov (hit u h₁) (hit v h₂)
  have e : a = b := (lift y hy).unique ea eb
  exact ⟨a, show f a ∈ K by rwa [ea], ha, e.symm ▸ hb⟩

variable {d : ℕ}

/-- Specialize the parameter coefficients of a polynomial in the primitive coordinate. -/
def atBase (q : Polynomial (MvPolynomial (Fin d) ℂ)) (y : Fin d → ℂ) : Polynomial ℂ :=
  q.map (MvPolynomial.eval y)

theorem continuous_atBase_eval (q : Polynomial (MvPolynomial (Fin d) ℂ)) (z : ℂ) :
    Continuous (fun y => (atBase q y).eval z) := by
  unfold atBase
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.map_add, Polynomial.eval_add]
    exact hp.add hq
  | monomial n a =>
    simp only [Polynomial.map_monomial, Polynomial.eval_monomial]
    exact (MvPolynomial.continuous_eval a).mul continuous_const

/-- Graph of all specialized roots over the indicated principal open. -/
def rootLocus (q : Polynomial (MvPolynomial (Fin d) ℂ)) (D : MvPolynomial (Fin d) ℂ) :
    Set ((Fin d → ℂ) × ℂ) :=
  {v | v.1 ∈ normalizationOpen D ∧ (atBase q v.1).IsRoot v.2}

/-- The analytic assertion still to prove by univariate extension,
coefficient growth and interpolation of the two selected factors. -/
def SimpleRootPreconnected : Prop :=
  ∀ {d : ℕ} (q : Polynomial (MvPolynomial (Fin d) ℂ)), q.Monic →
    0 < q.natDegree → Irreducible q → ∀ D : MvPolynomial (Fin d) ℂ, D ≠ 0 →
    (∀ y ∈ normalizationOpen D, (atBase q y).Separable) → IsPreconnected (rootLocus q D)

variable {X : Type*} [TopologicalSpace X]
    (t : X → Fin d → ℂ) (b : X → ℂ) (ht : Continuous t) (hb : Continuous b)
    (proper : ∀ K, IsCompact K → IsCompact (t ⁻¹' K))
    (q : Polynomial (MvPolynomial (Fin d) ℂ)) (D : MvPolynomial (Fin d) ℂ)
    (root : ∀ a, (atBase q (t a)).IsRoot (b a))
    (lift : ∀ y ∈ normalizationOpen D, ∀ z, (atBase q y).IsRoot z →
      ∃! a, t a = y ∧ b a = z)

include ht hb proper root lift in
/-- The map (t,b) is closed by compactness over compact subsets of the t-space.
Its restriction over the principal open needs only pointwise bijectivity. -/
theorem good_preimage_preconnected (hc : IsPreconnected (rootLocus q D)) :
    IsPreconnected (t ⁻¹' normalizationOpen D) := by
  let f : X → (Fin d → ℂ) × ℂ := fun a => (t a, b a)
  have hf : Continuous f := ht.prodMk hb
  have hp : IsProperMap f := by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨hf, ?_⟩
    intro K hk
    apply (proper _ (hk.image continuous_fst)).of_isClosed_subset (hk.isClosed.preimage hf)
    intro a ha
    exact ⟨f a, ha, rfl⟩
  have e : t ⁻¹' normalizationOpen D = f ⁻¹' rootLocus q D := by
    ext a
    exact ⟨fun ha => ⟨ha, root a⟩, fun ha => ha.1⟩
  rw [e]
  apply preconnected_preimage_unique f hp.isClosedMap _ hc
  rintro ⟨y, z⟩ ⟨hy, hz⟩
  obtain ⟨a, ⟨ha, hba⟩, huniq⟩ := lift y hy z hz
  refine ⟨a, Prod.ext ha hba, ?_⟩
  intro a' he
  exact huniq a' ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩

include ht hb proper root lift in
/-- Only the chosen special fiber needs to be separated by b in this lemma. -/
theorem good_preimage_closure (hm : q.Monic) (hr : 0 < q.natDegree) (hD : D ≠ 0)
    (x : X) (sep : ∀ a, t a = t x → b a = b x → a = x) :
    x ∈ closure (t ⁻¹' normalizationOpen D) := by
  refine closure_good_locus t b ht hb proper x sep _ (normalizationOpen_dense D hD _)
    (atBase q) hr (fun y _ => hm.map (MvPolynomial.eval y))
    (fun y _ => hm.natDegree_map (MvPolynomial.eval y))
    (continuous_atBase_eval q (b x)).continuousAt (root x) ?_
  intro y hy z hz
  exact (lift y hy z hz).exists

end MMPCheck
end
