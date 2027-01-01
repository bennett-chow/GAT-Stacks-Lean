/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.OpenGluing
public import Mathlib.Geometry.Euclidean.Inversion.Basic

/-! # Punctured coordinate embeddings and radial inversion -/

public section

noncomputable section

open Set Topology TopologicalSpace EuclideanGeometry

namespace Smoothability

universe u
variable {E M : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace M]

/-- Unit-radius inversion as a homeomorphism of punctured Euclidean space. -/
@[expose] def puncturedInversionHomeomorph : ↥({0}ᶜ : Set E) ≃ₜ ↥({0}ᶜ : Set E) := by
  let F : ↥({0}ᶜ : Set E) → ↥({0}ᶜ : Set E) := fun x =>
    ⟨inversion (0 : E) 1 (x : E), fun h => x.property
      ((inversion_eq_center (c := (0 : E)) one_ne_zero).mp h)⟩
  have hF : Function.Involutive F := fun x =>
    Subtype.ext (inversion_inversion (0 : E) one_ne_zero (x : E))
  have hc : Continuous F :=
    (continuous_const.inversion continuous_const continuous_subtype_val
      (fun x : ↥({0}ᶜ : Set E) => x.property)).subtype_mk _
  exact {
    toFun := F
    invFun := F
    left_inv := hF
    right_inv := hF
    continuous_toFun := hc
    continuous_invFun := hc }

@[simp]
theorem coe_puncturedInversionHomeomorph (x : ↥({0}ᶜ : Set E)) :
    (puncturedInversionHomeomorph x : E) = inversion (0 : E) 1 (x : E) := rfl

/-- Inversion on the punctured model space is an involution. -/
@[simp]
theorem puncturedInversionHomeomorph_apply_apply (x : ↥({0}ᶜ : Set E)) :
    puncturedInversionHomeomorph (puncturedInversionHomeomorph x) = x := by
  apply Subtype.ext
  exact inversion_inversion (0 : E) one_ne_zero (x : E)

/-- The radius is inverted by the transition map. -/
theorem norm_puncturedInversionHomeomorph (x : ↥({0}ᶜ : Set E)) :
    ‖(puncturedInversionHomeomorph x : E)‖ = 1 / ‖(x : E)‖ := by
  simpa only [coe_puncturedInversionHomeomorph, dist_zero_right, one_pow] using
    dist_inversion_center (0 : E) (x : E) 1

section Chart
omit [InnerProductSpace ℝ E]

/-- An injective coordinate map restricts to the complements of the two centers. -/
@[expose] def puncturedChartMap (f : C(E, M)) (hf : Function.Injective f) :
    C(↥({0}ᶜ : Set E), ↥({f 0}ᶜ : Set M)) where
  toFun x := ⟨f x, fun h => x.property (hf h)⟩
  continuous_toFun := (f.continuous.comp continuous_subtype_val).subtype_mk _

@[simp]
theorem coe_puncturedChartMap (f : C(E, M)) (hf : Function.Injective f)
    (x : ↥({0}ᶜ : Set E)) : (puncturedChartMap f hf x : M) = f x := rfl

/-- A punctured open coordinate embedding remains an open embedding. -/
theorem isOpenEmbedding_puncturedChartMap (f : C(E, M)) (hf : IsOpenEmbedding f) :
    IsOpenEmbedding (puncturedChartMap f hf.injective) :=
  hf.restrict (s := ({0}ᶜ : Set E)) (t := ({f 0}ᶜ : Set M))
    (fun _ hx h => hx (hf.injective h)) isClosed_singleton.isOpen_compl

/-- The punctured coordinate neighborhood inside the punctured manifold. -/
@[expose] def puncturedChartRange (f : C(E, M)) (hf : IsOpenEmbedding f) :
    Opens ↥({f 0}ᶜ : Set M) :=
  ⟨range (puncturedChartMap f hf.injective),
    (isOpenEmbedding_puncturedChartMap f hf).isOpen_range⟩

/-- The punctured coordinate space is homeomorphic to its actual open image. -/
@[expose] def puncturedChartHomeomorph (f : C(E, M)) (hf : IsOpenEmbedding f) :
    ↥({0}ᶜ : Set E) ≃ₜ puncturedChartRange f hf :=
  (isOpenEmbedding_puncturedChartMap f hf).isEmbedding.toHomeomorph

@[simp]
theorem coe_puncturedChartHomeomorph (f : C(E, M)) (hf : IsOpenEmbedding f)
    (x : ↥({0}ᶜ : Set E)) :
    (puncturedChartHomeomorph f hf x : ↥({f 0}ᶜ : Set M)) =
      puncturedChartMap f hf.injective x := rfl

end Chart

variable {N : Type u} [TopologicalSpace N]

/-- The coordinate transition used to join two punctures, by unit-radius inversion. -/
@[expose] def inversionGluingHomeomorph (f : C(E, M)) (hf : IsOpenEmbedding f)
    (g : C(E, N)) (hg : IsOpenEmbedding g) :
    puncturedChartRange f hf ≃ₜ puncturedChartRange g hg :=
  (puncturedChartHomeomorph f hf).symm.trans
    (puncturedInversionHomeomorph.trans (puncturedChartHomeomorph g hg))

@[simp]
theorem inversionGluingHomeomorph_apply_chart (f : C(E, M)) (hf : IsOpenEmbedding f)
    (g : C(E, N)) (hg : IsOpenEmbedding g) (x : ↥({0}ᶜ : Set E)) :
    inversionGluingHomeomorph f hf g hg (puncturedChartHomeomorph f hf x) =
      puncturedChartHomeomorph g hg (puncturedInversionHomeomorph x) := by
  simp only [inversionGluingHomeomorph, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]

end Smoothability
