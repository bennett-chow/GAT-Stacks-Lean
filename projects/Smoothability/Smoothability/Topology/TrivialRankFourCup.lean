/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.RankFourLocalCup
public import Smoothability.Topology.RelativeCupIsomorphism
public import Smoothability.Topology.TrivialThomUniqueness

/-! # Original trivial-bundle Thom cup in rank four

Every original mod-two Thom class of a trivial rank-four bundle acts bijectively by cup
with pullback along the original bundle projection. The proof identifies that class with
an actual fiber-generator pullback using mod-two Thom uniqueness, then transports the
original product calculation through the original product-to-bundle pair isomorphism.
No connectedness or nonemptiness assumption is placed on the base.
-/

public section
noncomputable section

open Bundle CategoryTheory TauCeti

namespace Smoothability

variable (B : Type) [TopologicalSpace B]

section Projection

variable (F : Type) [TopologicalSpace F] [Zero F]
local notation "P" => TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))
local notation "T" => thomPair F (Bundle.Trivial B F)

/-- The actual projection from the total space of the original trivial bundle to its base. -/
@[expose] def trivialBundleProjection : (T).fst ⟶ TopCat.of B :=
  TopCat.ofHom ⟨π F (Bundle.Trivial B F),
    FiberBundle.continuous_proj F (Bundle.Trivial B F)⟩

/-- The original product-to-bundle map commutes with projection to the fiber pair. -/
theorem trivialThomPairProductMap_comp_fiberProjection :
    trivialThomPairProductMap B F ≫ trivialThomPairMap B F =
      topPairProdLeftSnd (TopCat.of B) P := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.ext
  rintro ⟨b, v⟩
  change TopPair.Hom.fst (trivialThomPairMap B F)
      ((Bundle.Trivial.homeomorphProd B F).symm (b, v)) = v
  rw [trivialThomPairMap_fst_apply]
  rfl

/-- The same actual pair map commutes with the original projection to the base. -/
theorem trivialThomPairProductMap_comp_baseProjection :
    TopPair.Hom.fst (trivialThomPairProductMap B F) ≫ trivialBundleProjection B F =
      TopCat.ofHom (ContinuousMap.fst : C(B × F, B)) := by
  apply TopCat.ext
  rintro ⟨b, v⟩
  rfl

end Projection

variable (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]

local notation "R" => ModuleCat.of (ZMod 2) (ZMod 2)
local notation "P" => TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))
local notation "T" => thomPair F (Bundle.Trivial B F)

/-- Any original mod-two Thom class is the pullback of an actual generating fiber class,
after transporting its rank degree to four. This also applies to an empty base. -/
theorem exists_fiberGenerator_pullback_eq_of_isThomClass (hF : Module.finrank ℝ F = 4)
    (u : (T).singularCohomology R (ZMod 2) R (Module.finrank ℝ F))
    (hu : IsThomClass F (Bundle.Trivial B F) u) :
    ∃ a : (P).singularCohomology R (ZMod 2) R 4,
      Submodule.span (ZMod 2) {a} = ⊤ ∧
        (hF ▸ u) = TopPair.singularCohomologyMap (trivialThomPairMap B F) 4 a := by
  let := (isThomClass_iff.mp hu).1
  obtain ⟨a, ha⟩ := exists_span_singularCohomology_complSingleton_eq_top (k := ZMod 2)
    (OpenPartialHomeomorph.refl F) (Set.mem_univ 0)
  have ht : IsThomClass F (Bundle.Trivial B F)
      (TopPair.singularCohomologyMap (trivialThomPairMap B F) (Module.finrank ℝ F) a) := by
    refine isThomClass_iff.mpr ⟨inferInstance, fun b => ?_⟩
    rw [singularCohomologyMap_fiberThomPairMap_trivialThomPairMap]
    exact ha
  have he := (existsUnique_isThomClass_trivial_modTwo B F).unique hu ht
  have hspan (n m : ℕ) (h : n = m) (v : (P).singularCohomology R (ZMod 2) R n)
      (hv : Submodule.span (ZMod 2) {v} = ⊤) :
      Submodule.span (ZMod 2)
        ({h ▸ v} : Set ((P).singularCohomology R (ZMod 2) R m)) = ⊤ := by
    subst m
    exact hv
  have hmap (n m : ℕ) (h : n = m) (v : (P).singularCohomology R (ZMod 2) R n) :
      (h ▸ TopPair.singularCohomologyMap (trivialThomPairMap B F) n v) =
        TopPair.singularCohomologyMap (trivialThomPairMap B F) m (h ▸ v) := by
    subst m
    rfl
  refine ⟨hF ▸ a, hspan _ _ hF a ha, ?_⟩
  rw [he, hmap]

/-- Cup with any original mod-two Thom class of a trivial rank-four bundle is bijective
in the displayed degree, using the actual bundle projection and relative cup product. -/
theorem relativeSingularCup_isThomClass_trivial_rankFour_bijective
    (hF : Module.finrank ℝ F = 4) (q : ℕ)
    (u : (T).singularCohomology R (ZMod 2) R (Module.finrank ℝ F))
    (hu : IsThomClass F (Bundle.Trivial B F) u) :
    Function.Bijective (fun a : (TopCat.of B).singularCohomology R (ZMod 2) R q =>
      relativeSingularCup (ZMod 2) T 4 q (4 + q) rfl (hF ▸ u)
        (TopCat.singularCohomologyMap (trivialBundleProjection B F) q a)) := by
  obtain ⟨a, ha, hua⟩ := exists_fiberGenerator_pullback_eq_of_isThomClass B F hF u hu
  have := isIso_trivialThomPairProductMap B F
  have hpull : TopPair.singularCohomologyMap (trivialThomPairProductMap B F) 4 (hF ▸ u) =
      TopPair.singularCohomologyMap (topPairProdLeftSnd (TopCat.of B) P) 4 a := by
    rw [hua, ← ConcreteCategory.comp_apply, ← TopPair.singularCohomologyMap_comp,
      trivialThomPairProductMap_comp_fiberProjection]
  apply (relativeSingularCup_projection_bijective_iff_of_iso (ZMod 2)
    (asIso (trivialThomPairProductMap B F))
    (TopCat.ofHom (ContinuousMap.fst : C(B × F, B))) (trivialBundleProjection B F)
    (trivialThomPairProductMap_comp_baseProjection B F) 4 q (4 + q) rfl (hF ▸ u)).mp
  erw [hpull]
  exact relativeSingularCup_rankFour_product_bijective (ZMod 2) (TopCat.of B) F hF q a ha

end Smoothability
