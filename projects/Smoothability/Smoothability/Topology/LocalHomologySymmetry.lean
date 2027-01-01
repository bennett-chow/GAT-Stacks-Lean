/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.LocalDegree
public import Mathlib.Topology.IsLocalHomeomorph

/-! # Actual local-homology actions of fixed-point homeomorphisms -/

public section
noncomputable section

open Set Topology DifferentialGeometry.Topology

namespace Smoothability

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A fixed-point homeomorphism acts on the original local relative homology group. -/
@[expose] def localHomologyHomeomorphMap (n : ℕ) (e : X ≃ₜ X) (x : X) (hx : e x = x) :
    integralRelativeHomology n ({x}ᶜ : Set X) →ₗ[ℤ]
      integralRelativeHomology n ({x}ᶜ : Set X) :=
  integralRelativeHomologyMap n (ContinuousMap.ofClass e)
    (fun _ hz h => hz (e.injective (h.trans hx.symm)))

/-- Conjugate point maps induce the original conjugacy relation on local homology. -/
theorem localHomologyHomeomorphMap_conjugacy (n : ℕ) (f : C(X, Y))
    (hf : Function.Injective f) (r : X ≃ₜ X) (s : Y ≃ₜ Y) (x : X)
    (hr : r x = x) (hs : s (f x) = f x)
    (hc : f.comp (ContinuousMap.ofClass r) = (ContinuousMap.ofClass s).comp f)
    (a : integralRelativeHomology n ({x}ᶜ : Set X)) :
    integralRelativeHomologyMap n f (show MapsTo f ({x}ᶜ : Set X) ({f x}ᶜ : Set Y) from
      fun _ hz h => hz (hf h))
      (localHomologyHomeomorphMap n r x hr a) =
      localHomologyHomeomorphMap n s (f x) hs
        (integralRelativeHomologyMap n f (show MapsTo f ({x}ᶜ : Set X) ({f x}ᶜ : Set Y) from
      fun _ hz h => hz (hf h)) a) := by
  dsimp only [localHomologyHomeomorphMap]
  erw [← LinearMap.comp_apply, ← integralRelativeHomologyMap_comp,
    ← LinearMap.comp_apply, ← integralRelativeHomologyMap_comp]
  have hm {g g' : C(X, Y)} (he : g = g')
      (hg : MapsTo g ({x}ᶜ : Set X) ({f x}ᶜ : Set Y))
      (hg' : MapsTo g' ({x}ᶜ : Set X) ({f x}ᶜ : Set Y)) :
      integralRelativeHomologyMap n g hg = integralRelativeHomologyMap n g' hg' := by
    subst g'
    rfl
  exact LinearMap.congr_fun (hm hc _ _) a

/-- Excision transfers a sign computation through an actual equivariant open embedding. -/
theorem localHomologyHomeomorphMap_neg_iff_of_openEmbedding [T1Space Y]
    (n : ℕ) (f : C(X, Y)) (hf : IsOpenEmbedding f)
    (r : X ≃ₜ X) (s : Y ≃ₜ Y) (x : X) (hr : r x = x) (hs : s (f x) = f x)
    (hc : f.comp (ContinuousMap.ofClass r) = (ContinuousMap.ofClass s).comp f) :
    (∀ a, localHomologyHomeomorphMap n r x hr a = -a) ↔
      ∀ b, localHomologyHomeomorphMap n s (f x) hs b = -b := by
  let F := integralRelativeHomologyMap n f (show MapsTo f ({x}ᶜ : Set X) ({f x}ᶜ : Set Y) from
    fun _ hz h => hz (hf.injective h))
  have hF : Function.Bijective F := integralLocalHomologyMap_bijective_of_openEmbedding n f hf x
  constructor
  · intro h b
    obtain ⟨a, rfl⟩ := hF.surjective b
    rw [← localHomologyHomeomorphMap_conjugacy n f hf.injective r s x hr hs hc, h, map_neg]
  · intro h a
    apply hF.injective
    change integralRelativeHomologyMap n f _ (localHomologyHomeomorphMap n r x hr a) = F (-a)
    rw [localHomologyHomeomorphMap_conjugacy n f hf.injective r s x hr hs hc, h]
    exact (map_neg F a).symm

/-- Local homology detects the same sign after an equivariant local homeomorphism.
An invariant open neighbourhood is constructed internally, so no global injectivity is assumed. -/
theorem localHomologyHomeomorphMap_neg_iff_of_localHomeomorph [T1Space X] [T1Space Y]
    (n : ℕ) (f : C(X, Y)) (hf : IsLocalHomeomorph f)
    (r : X ≃ₜ X) (s : Y ≃ₜ Y) (hr2 : Function.Involutive r)
    (x : X) (hr : r x = x) (hs : s (f x) = f x)
    (hc : f.comp (ContinuousMap.ofClass r) = (ContinuousMap.ofClass s).comp f) :
    (∀ a, localHomologyHomeomorphMap n r x hr a = -a) ↔
      ∀ b, localHomologyHomeomorphMap n s (f x) hs b = -b := by
  obtain ⟨e, hxe, he⟩ := hf x
  let U : TopologicalSpace.Opens X :=
    ⟨e.source ∩ r ⁻¹' e.source, e.open_source.inter (e.open_source.preimage r.continuous)⟩
  let rU : U ≃ₜ U := r.subtype fun z => by
    change (z ∈ e.source ∧ r z ∈ e.source) ↔ (r z ∈ e.source ∧ r (r z) ∈ e.source)
    rw [hr2 z]
    exact and_comm
  let a : U := ⟨x, hxe, by change r x ∈ e.source; rw [hr]; exact hxe⟩
  have hra : rU a = a := Subtype.ext hr
  let i : C(U, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let g : C(U, Y) := f.comp i
  have hi : IsOpenEmbedding i := U.isOpen.isOpenEmbedding_subtypeVal
  have hg : IsOpenEmbedding g := by
    apply IsOpenEmbedding.of_continuous_injective_isOpenMap g.continuous
    · intro a b hab
      apply Subtype.ext
      apply e.injOn a.property.1 b.property.1
      change f a.1 = f b.1 at hab
      simpa only [he] using hab
    · exact hf.isOpenMap.comp U.isOpen.isOpenMap_subtype_val
  have hri : i.comp (ContinuousMap.ofClass rU) = (ContinuousMap.ofClass r).comp i := rfl
  have hgs : g.comp (ContinuousMap.ofClass rU) = (ContinuousMap.ofClass s).comp g := by
    ext z
    exact congrArg (fun h : C(X, Y) => h z.1) hc
  exact (localHomologyHomeomorphMap_neg_iff_of_openEmbedding n i hi rU r a hra hr hri).symm.trans
    (localHomologyHomeomorphMap_neg_iff_of_openEmbedding n g hg rU s a hra hs hgs)

/-- Replacing a fixed point by an equal point retains the actual local sign statement. -/
theorem localHomologyHomeomorphMap_neg_of_eq (n : ℕ) (e : X ≃ₜ X) {x y : X}
    (h : x = y) (hx : e x = x) (hy : e y = y)
    (hn : ∀ a, localHomologyHomeomorphMap n e x hx a = -a) :
    ∀ b, localHomologyHomeomorphMap n e y hy b = -b := by
  subst y
  exact hn

end Smoothability
