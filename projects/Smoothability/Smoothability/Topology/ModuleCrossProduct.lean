/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModuleCupLaws

/-! # Actual ring-valued external products and the original diagonal map

The external product is the cup product of pullbacks along the original two projections.
Its naturality and diagonal formula concern those actual continuous maps on the product topology.
-/

public section
noncomputable section

namespace Smoothability
variable (k : Type) [CommRing k] {X Y X' Y' : Type}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']

/-- External product on the original product space, using the actual projections and cup product. -/
@[expose] def singularModuleCross (p q n : ℕ) (h : p + q = n) :
    singularModuleCohomology k p X →ₗ[k] singularModuleCohomology k q Y →ₗ[k]
      singularModuleCohomology k n (X × Y) :=
  (singularModuleCup k p q n h).compl₁₂
    (singularModuleCohomologyMap k p (ContinuousMap.fst : C(X × Y, X)))
    (singularModuleCohomologyMap k q (ContinuousMap.snd : C(X × Y, Y)))

/-- The external product retains the original projection pullbacks on both factors. -/
theorem singularModuleCross_apply (p q n : ℕ) (h : p + q = n)
    (a : singularModuleCohomology k p X) (b : singularModuleCohomology k q Y) :
    singularModuleCross k p q n h a b = singularModuleCup k p q n h
      (singularModuleCohomologyMap k p (ContinuousMap.fst : C(X × Y, X)) a)
      (singularModuleCohomologyMap k q (ContinuousMap.snd : C(X × Y, Y)) b) := rfl

/-- External products commute with pullback by the actual product of continuous maps. -/
theorem singularModuleCross_naturality (f : C(X, X')) (g : C(Y, Y'))
    (p q n : ℕ) (h : p + q = n)
    (a : singularModuleCohomology k p X') (b : singularModuleCohomology k q Y') :
    singularModuleCohomologyMap k n (f.prodMap g) (singularModuleCross k p q n h a b) =
      singularModuleCross k p q n h
        (singularModuleCohomologyMap k p f a) (singularModuleCohomologyMap k q g b) := by
  rw [singularModuleCross_apply, singularModuleCohomologyMap_cup, singularModuleCross_apply]
  have hf := LinearMap.congr_fun (singularModuleCohomologyMap_comp k p
    (f.prodMap g) (ContinuousMap.fst : C(X' × Y', X'))) a
  have hg := LinearMap.congr_fun (singularModuleCohomologyMap_comp k q
    (f.prodMap g) (ContinuousMap.snd : C(X' × Y', Y'))) b
  have hfst : (ContinuousMap.fst : C(X' × Y', X')).comp (f.prodMap g) =
      f.comp ContinuousMap.fst := rfl
  have hsnd : (ContinuousMap.snd : C(X' × Y', Y')).comp (f.prodMap g) =
      g.comp ContinuousMap.snd := rfl
  rw [hfst, singularModuleCohomologyMap_comp, LinearMap.comp_apply,
    LinearMap.comp_apply] at hf
  rw [hsnd, singularModuleCohomologyMap_comp, LinearMap.comp_apply,
    LinearMap.comp_apply] at hg
  rw [← hf, ← hg]

/-- Pullback along the original diagonal x ↦ (x,x) is the actual cup product. -/
theorem singularModuleCross_diagonal (p q n : ℕ) (h : p + q = n)
    (a : singularModuleCohomology k p X) (b : singularModuleCohomology k q X) :
    singularModuleCohomologyMap k n ((ContinuousMap.id X).prodMk (.id X))
      (singularModuleCross k p q n h a b) = singularModuleCup k p q n h a b := by
  rw [singularModuleCross_apply, singularModuleCohomologyMap_cup]
  have he : ∀ j (c : singularModuleCohomology k j X) (f : C(X × X, X)),
      f.comp ((ContinuousMap.id X).prodMk (.id X)) = .id X →
        singularModuleCohomologyMap k j ((ContinuousMap.id X).prodMk (.id X))
          (singularModuleCohomologyMap k j f c) = c := by
    intro j c f hf
    rw [← LinearMap.comp_apply, ← singularModuleCohomologyMap_comp, hf,
      singularModuleCohomologyMap_id, LinearMap.id_apply]
  rw [he p a (ContinuousMap.fst : C(X × X, X)) rfl, he q b (ContinuousMap.snd : C(X × X, X)) rfl]

/-- Swapping the actual product factors introduces precisely the usual graded sign. -/
theorem singularModuleCross_swap {p q n : ℕ} (h : p + q = n)
    (a : singularModuleCohomology k p X) (b : singularModuleCohomology k q Y) :
    singularModuleCohomologyMap k n ⟨Prod.swap, continuous_swap⟩
      (singularModuleCross k q p n (by omega) b a) =
        ((-1 : ℤ) ^ (p * q)) • singularModuleCross k p q n h a b := by
  rw [singularModuleCross_apply, singularModuleCohomologyMap_cup, singularModuleCross_apply]
  have hf := LinearMap.congr_fun (singularModuleCohomologyMap_comp k q
    (⟨Prod.swap, continuous_swap⟩ : C(X × Y, Y × X)) ContinuousMap.fst) b
  have hg := LinearMap.congr_fun (singularModuleCohomologyMap_comp k p
    (⟨Prod.swap, continuous_swap⟩ : C(X × Y, Y × X)) ContinuousMap.snd) a
  have hfst : (ContinuousMap.fst : C(Y × X, Y)).comp
      (⟨Prod.swap, continuous_swap⟩ : C(X × Y, Y × X)) = ContinuousMap.snd := rfl
  have hsnd : (ContinuousMap.snd : C(Y × X, X)).comp
      (⟨Prod.swap, continuous_swap⟩ : C(X × Y, Y × X)) = ContinuousMap.fst := rfl
  rw [hfst, LinearMap.comp_apply] at hf
  rw [hsnd, LinearMap.comp_apply] at hg
  rw [← hf, ← hg]
  exact singularModuleCup_gradedComm k h _ _

end Smoothability
