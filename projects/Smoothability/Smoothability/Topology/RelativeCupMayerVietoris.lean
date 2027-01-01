/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.SimplicialRelativeCup
public import Smoothability.Topology.RelativeCohomologyMayerVietoris
public import Mathlib.Algebra.Homology.HomologicalComplexBiprod

/-! # Relative Mayer--Vietoris connecting maps and degree-four cup

The target is the connecting map of the original relative simplicial Mayer--Vietoris
sequence. Cupping by a global degree-four cocycle commutes with this map in every
intersection degree. The proof uses actual lifting cochains and the pinned elementwise connecting
map computation. It introduces no shifted complex or compatibility hypothesis in the target.
-/

public section
noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex
open TauCeti.ChainComplex

namespace Smoothability.RelativeCupMayerVietoris

variable (k : Type) [CommRing k]

local notation "Rₖ" => ModuleCat.of k k

/-- The absolute cochain complex of the ambient simplicial set. -/
abbrev absoluteCochains (P : SSetPair.{0}) := (P.right.chainComplex Rₖ).linearYonedaObj k Rₖ

/-- The original relative simplicial cochain complex. -/
abbrev relativeCochains (P : SSetPair.{0}) := (P.chainComplex Rₖ).linearYonedaObj k Rₖ

/-- Pullback of an actual degree-four relative cocycle. -/
abbrev pullFour {P Q : SSetPair.{0}} (f : P ⟶ Q)
    (u : (relativeCochains k Q).cycles 4) :=
  cyclesMap (simplicialPairCochainMap Rₖ Rₖ f) 4 u

/-- Successive restrictions of a cocycle are restriction along the composite pair map. -/
theorem pullFour_comp {P Q T : SSetPair.{0}} (f : P ⟶ Q) (g : Q ⟶ T)
    (u : (relativeCochains k T).cycles 4) :
    pullFour k f (pullFour k g u) = pullFour k (f ≫ g) u := by
  unfold pullFour
  rw [simplicialPairCochainMap_comp, cyclesMap_comp]
  rfl

/-- Cup by a fixed degree-four cocycle on arbitrary cochains. -/
@[expose] def cupFour (P : SSetPair.{0}) (u : (relativeCochains k P).cycles 4) (q : ℕ) :
    (absoluteCochains k P).X q ⟶ (relativeCochains k P).X (4 + q) :=
  ModuleCat.ofHom (cupCochain k (SimplicialRelativeCup.relativeAlexanderWhitney k P)
    (λ_ Rₖ).hom 4 q (4 + q) rfl ((relativeCochains k P).iCycles 4 u))

/-- Cup by a closed even-degree cocycle commutes with the cochain differential. -/
theorem cupFour_d (P : SSetPair.{0}) (u : (relativeCochains k P).cycles 4) (q : ℕ) :
    cupFour k P u q ≫ (relativeCochains k P).d (4 + q) (4 + (q + 1)) =
      (absoluteCochains k P).d q (q + 1) ≫ cupFour k P u (q + 1) := by
  ext a
  have he := d_comp_cupCochain (k := k)
    (SimplicialRelativeCup.relativeAlexanderWhitney k P)
    (λ_ Rₖ).hom 4 q (4 + q) rfl ((relativeCochains k P).iCycles 4 u) a
  have hu : (P.chainComplex Rₖ).d (4 + 1) 4 ≫
      (relativeCochains k P).iCycles 4 u = 0 := by
    change (relativeCochains k P).d 4 (4 + 1) ((relativeCochains k P).iCycles 4 u) = 0
    exact ConcreteCategory.congr_hom ((relativeCochains k P).iCycles_d 4 (4 + 1)) u
  erw [hu, LinearMap.map_zero₂, zero_add] at he
  change (P.chainComplex Rₖ).d (4 + q + 1) (4 + q) ≫
      cupCochain k (SimplicialRelativeCup.relativeAlexanderWhitney k P)
        (λ_ Rₖ).hom 4 q (4 + q) rfl ((relativeCochains k P).iCycles 4 u) a =
    cupCochain k (SimplicialRelativeCup.relativeAlexanderWhitney k P)
      (λ_ Rₖ).hom 4 (q + 1) (4 + q + 1) (by omega)
      ((relativeCochains k P).iCycles 4 u)
      ((P.right.chainComplex Rₖ).d (q + 1) q ≫ a)
  simpa only [show (-1 : ℤ) ^ 4 = 1 by norm_num, one_smul] using he

/-- Cup on cochains commutes with the actual pair restriction. -/
theorem cupFour_naturality {P Q : SSetPair.{0}} (f : P ⟶ Q)
    (u : (relativeCochains k Q).cycles 4) (q : ℕ) :
    (SSet.cochainComplexMap (R := Rₖ) (k := k) (M := Rₖ) f.right).f q ≫
        cupFour k P (pullFour k f u) q =
      cupFour k Q u q ≫ (simplicialPairCochainMap Rₖ Rₖ f).f (4 + q) := by
  ext a
  have he := SimplicialRelativeCup.relativeCupCochain_naturality k P f
    4 q (4 + q) rfl ((relativeCochains k Q).iCycles 4 u) a
  change cupCochain k (SimplicialRelativeCup.relativeAlexanderWhitney k P)
      (λ_ Rₖ).hom 4 q (4 + q) rfl
      ((relativeCochains k P).iCycles 4 (pullFour k f u))
      ((SSet.chainComplexMap f.right Rₖ).f q ≫ a) = _
  rw [pullFour, iCycles_cyclesMap_linearYonedaFunctor_map_apply]
  exact he

/-- Cup of cocycles with the fixed global cocycle. -/
abbrev cupFourCycles (P : SSetPair.{0}) (u : (relativeCochains k P).cycles 4) (q : ℕ) :=
  cupCycles k (SimplicialRelativeCup.relativeAlexanderWhitney k P) (λ_ Rₖ).hom
    4 q (4 + q) rfl u

/-- The underlying cochain of this cup of cocycles is the original cup cochain. -/
theorem cupFourCycles_i (P : SSetPair.{0}) (u : (relativeCochains k P).cycles 4)
    (q : ℕ) (a : (absoluteCochains k P).cycles q) :
    (relativeCochains k P).iCycles (4 + q) (cupFourCycles k P u q a) =
      cupFour k P u q ((absoluteCochains k P).iCycles q a) :=
  iCycles_cupCycles (SimplicialRelativeCup.relativeAlexanderWhitney k P)
    (λ_ Rₖ).hom 4 q (4 + q) rfl u a

section Biproduct

variable {A B C D : CochainComplex (ModuleCat.{0} k) ℕ} {n m : ℕ}

/-- The degreewise diagonal map between actual complex biproduct terms. -/
@[expose] def biprodDegree (α : A.X n ⟶ C.X m) (β : B.X n ⟶ D.X m) :
    (A ⊞ B).X n ⟶ (C ⊞ D).X m :=
  (biprod.fst : A ⊞ B ⟶ A).f n ≫ α ≫ (biprod.inl : C ⟶ C ⊞ D).f m +
    (biprod.snd : A ⊞ B ⟶ B).f n ≫ β ≫ (biprod.inr : D ⟶ C ⊞ D).f m

@[reassoc (attr := simp)]
theorem biprodDegree_inl (α : A.X n ⟶ C.X m) (β : B.X n ⟶ D.X m) :
    (biprod.inl : A ⟶ A ⊞ B).f n ≫ biprodDegree k α β =
      α ≫ (biprod.inl : C ⟶ C ⊞ D).f m := by
  simp [biprodDegree, Preadditive.comp_add]

@[reassoc (attr := simp)]
theorem biprodDegree_inr (α : A.X n ⟶ C.X m) (β : B.X n ⟶ D.X m) :
    (biprod.inr : B ⟶ A ⊞ B).f n ≫ biprodDegree k α β =
      β ≫ (biprod.inr : D ⟶ C ⊞ D).f m := by
  simp [biprodDegree, Preadditive.comp_add]

@[reassoc (attr := simp)]
theorem biprodDegree_fst (α : A.X n ⟶ C.X m) (β : B.X n ⟶ D.X m) :
    biprodDegree k α β ≫ (biprod.fst : C ⊞ D ⟶ C).f m =
      (biprod.fst : A ⊞ B ⟶ A).f n ≫ α := by
  simp [biprodDegree, Preadditive.add_comp, Category.assoc]

@[reassoc (attr := simp)]
theorem biprodDegree_snd (α : A.X n ⟶ C.X m) (β : B.X n ⟶ D.X m) :
    biprodDegree k α β ≫ (biprod.snd : C ⊞ D ⟶ D).f m =
      (biprod.snd : A ⊞ B ⟶ B).f n ≫ β := by
  simp [biprodDegree, Preadditive.add_comp, Category.assoc]

/-- Differential compatibility is componentwise for this degreewise diagonal map. -/
theorem biprodDegree_d {n' m' : ℕ}
    (α : A.X n ⟶ C.X m) (β : B.X n ⟶ D.X m)
    (α' : A.X n' ⟶ C.X m') (β' : B.X n' ⟶ D.X m')
    (hα : α ≫ C.d m m' = A.d n n' ≫ α')
    (hβ : β ≫ D.d m m' = B.d n n' ≫ β') :
    biprodDegree k α β ≫ (C ⊞ D).d m m' =
      (A ⊞ B).d n n' ≫ biprodDegree k α' β' := by
  apply biprodX_ext_from
  · rw [biprodDegree_inl_assoc, (biprod.inl : C ⟶ C ⊞ D).comm,
      ← Category.assoc α (C.d m m'), hα, Category.assoc]
    rw [← Category.assoc ((biprod.inl : A ⟶ A ⊞ B).f n),
      (biprod.inl : A ⟶ A ⊞ B).comm, Category.assoc, biprodDegree_inl]
  · rw [biprodDegree_inr_assoc, (biprod.inr : D ⟶ C ⊞ D).comm,
      ← Category.assoc β (D.d m m'), hβ, Category.assoc]
    rw [← Category.assoc ((biprod.inr : B ⟶ A ⊞ B).f n),
      (biprod.inr : B ⟶ A ⊞ B).comm, Category.assoc, biprodDegree_inr]

end Biproduct

section Connecting

variable {S T : ShortComplex (CochainComplex (ModuleCat.{0} k) ℕ)}

/-- A degree-four cochain lifting square computes the two actual connecting maps.
Only the adjacent degrees at `q` and `4 + q` occur in the compatibility hypotheses. -/
theorem delta_four_of_cochain_square (hS : S.ShortExact) (hT : T.ShortExact) (q : ℕ)
    (φ₁ : S.X₁.X (q + 1) ⟶ T.X₁.X (4 + (q + 1)))
    (φ₂₀ : S.X₂.X q ⟶ T.X₂.X (4 + q))
    (φ₂₁ : S.X₂.X (q + 1) ⟶ T.X₂.X (4 + (q + 1)))
    (φ₃ : S.X₃.X q ⟶ T.X₃.X (4 + q))
    (z₁ : S.X₁.cycles (q + 1) →ₗ[k] T.X₁.cycles (4 + (q + 1)))
    (z₃ : S.X₃.cycles q →ₗ[k] T.X₃.cycles (4 + q))
    (F₁ : S.X₁.homology (q + 1) →ₗ[k] T.X₁.homology (4 + (q + 1)))
    (hz₁ : ∀ a, T.X₁.iCycles (4 + (q + 1)) (z₁ a) = φ₁ (S.X₁.iCycles (q + 1) a))
    (hz₃ : ∀ a, T.X₃.iCycles (4 + q) (z₃ a) = φ₃ (S.X₃.iCycles q a))
    (hF₁ : ∀ a, F₁ (S.X₁.homologyπ (q + 1) a) =
      T.X₁.homologyπ (4 + (q + 1)) (z₁ a))
    (hf : S.f.f (q + 1) ≫ φ₂₁ = φ₁ ≫ T.f.f (4 + (q + 1)))
    (hg : φ₂₀ ≫ T.g.f (4 + q) = S.g.f q ≫ φ₃)
    (hd : φ₂₀ ≫ T.X₂.d (4 + q) (4 + (q + 1)) = S.X₂.d q (q + 1) ≫ φ₂₁)
    (a : S.X₃.cycles q) :
    hT.δ (4 + q) (4 + (q + 1)) (by simp [Nat.add_assoc]) (T.X₃.homologyπ (4 + q) (z₃ a)) =
      F₁ (hS.δ q (q + 1) (by simp) (S.X₃.homologyπ q a)) := by
  have hS₀ := (shortExact_iff_degreewise_shortExact S).mp hS q
  have hS₁ := (shortExact_iff_degreewise_shortExact S).mp hS (q + 1)
  obtain ⟨x₂, hx₂⟩ := (ModuleCat.epi_iff_surjective (S.g.f q)).mp hS₀.epi_g
    (S.X₃.iCycles q a)
  have hx₂d : S.g.f (q + 1) (S.X₂.d q (q + 1) x₂) = 0 := by
    rw [← Hom.comm_apply, hx₂, ← ModuleCat.comp_apply, S.X₃.iCycles_d]
    rfl
  obtain ⟨x₁, hx₁⟩ := (ShortComplex.moduleCat_exact_iff _).mp hS₁.exact
    (S.X₂.d q (q + 1) x₂) hx₂d
  have hx₁d : S.X₁.d (q + 1) (q + 2) x₁ = 0 :=
    hS.d_eq_zero_of_f_eq_d_apply q (q + 1) x₂ x₁ hx₁ (q + 2)
  let a₁ := S.X₁.moduleCatCyclesMk x₁ (q + 2) (by simp) hx₁d
  have ha₁ : S.f.f (q + 1) (S.X₁.iCycles (q + 1) a₁) = S.X₂.d q (q + 1) x₂ := by
    rw [iCycles_moduleCatCyclesMk]
    exact hx₁
  have hδS := hS.moduleCat_δ_homologyπ q (q + 1) (by simp) a x₂ hx₂ a₁ ha₁
  have hy₂ : T.g.f (4 + q) (φ₂₀ x₂) = T.X₃.iCycles (4 + q) (z₃ a) := by
    have he := ConcreteCategory.congr_hom hg x₂
    simpa only [ModuleCat.comp_apply, hx₂, hz₃] using he
  have hy₁ : T.f.f (4 + (q + 1)) (T.X₁.iCycles (4 + (q + 1)) (z₁ a₁)) =
      T.X₂.d (4 + q) (4 + (q + 1)) (φ₂₀ x₂) := by
    rw [hz₁]
    calc
      _ = φ₂₁ (S.f.f (q + 1) (S.X₁.iCycles (q + 1) a₁)) :=
        (ConcreteCategory.congr_hom hf (S.X₁.iCycles (q + 1) a₁)).symm
      _ = φ₂₁ (S.X₂.d q (q + 1) x₂) := by rw [ha₁]
      _ = _ := (ConcreteCategory.congr_hom hd x₂).symm
  rw [hδS, hF₁]
  exact hT.moduleCat_δ_homologyπ (4 + q) (4 + (q + 1)) (by simp [Nat.add_assoc])
    (z₃ a) (φ₂₀ x₂) hy₂ (z₁ a₁) hy₁

end Connecting

section MayerVietoris

variable {P₁ P₂ P₃ P₄ : SSetPair.{0}}
  {t : P₁ ⟶ P₂} {l : P₁ ⟶ P₃} {r : P₂ ⟶ P₄} {b : P₃ ⟶ P₄}

/-- Cup with a global degree-four cocycle commutes with the actual relative MV
connecting map from overlap degree `4 + q` to union degree `4 + (q + 1)`.
Both rows are the original simplicial cochain sequences, and the absolute input has degree `q`.
In particular, `q = 0` and `q = 1` give the two overlap degrees needed for the focused Thom step. -/
theorem relativeMayerVietoris_delta_cup_four
    (sqL : IsPushout t.left l.left r.left b.left) [Mono t.left]
    (sqR : IsPushout t.right l.right r.right b.right) [Mono t.right]
    (q : ℕ) (u : (relativeCochains k P₄).cycles 4)
    (a : (absoluteCochains k P₁).homology q) :
    (shortExact_relativeMayerVietorisCochainSequence Rₖ Rₖ sqL sqR).δ
        (4 + q) (4 + (q + 1)) (by simp [Nat.add_assoc])
        (SimplicialRelativeCup.relativeCup k P₁ 4 q (4 + q) rfl
          ((relativeCochains k P₁).homologyπ 4 (pullFour k (t ≫ r) u)) a) =
      SimplicialRelativeCup.relativeCup k P₄ 4 (q + 1) (4 + (q + 1)) rfl
        ((relativeCochains k P₄).homologyπ 4 u)
        ((SSet.shortExact_mayerVietorisCochainShortComplex Rₖ k Rₖ sqR).δ
          q (q + 1) (by simp) a) := by
  let S := SSet.mayerVietorisCochainShortComplex Rₖ k Rₖ sqR.toCommSq
  let T := relativeMayerVietorisCochainSequence Rₖ Rₖ
    (⟨MorphismProperty.Arrow.Hom.ext sqL.w sqR.w⟩ : CommSq t l r b)
  have hS : S.ShortExact := SSet.shortExact_mayerVietorisCochainShortComplex Rₖ k Rₖ sqR
  have hT : T.ShortExact := shortExact_relativeMayerVietorisCochainSequence Rₖ Rₖ sqL sqR
  let u₂ := pullFour k r u
  let u₃ := pullFour k b u
  let u₁ := pullFour k (t ≫ r) u
  have hut : pullFour k t u₂ = u₁ := pullFour_comp k t r u
  have hul : pullFour k l u₃ = u₁ := by
    rw [pullFour_comp]
    have hs : t ≫ r = l ≫ b := MorphismProperty.Arrow.Hom.ext sqL.w sqR.w
    rw [← hs]
  let m (n : ℕ) := biprodDegree k (cupFour k P₂ u₂ n) (cupFour k P₃ u₃ n)
  have hf : S.f.f (q + 1) ≫ m (q + 1) =
      cupFour k P₄ u (q + 1) ≫ T.f.f (4 + (q + 1)) := by
    apply biprodX_ext_to
    · simpa only [S, T, m, Category.assoc, biprodDegree_fst,
        biprod_lift_fst_f, biprod_lift_fst_f_assoc] using cupFour_naturality k r u (q + 1)
    · simpa only [S, T, m, Category.assoc, biprodDegree_snd,
        biprod_lift_snd_f, biprod_lift_snd_f_assoc] using cupFour_naturality k b u (q + 1)
  have hg : m q ≫ T.g.f (4 + q) = S.g.f q ≫ cupFour k P₁ u₁ q := by
    apply biprodX_ext_from
    · have he := cupFour_naturality k t u₂ q
      rw [hut] at he
      simpa only [S, T, m, Category.assoc, biprodDegree_inl_assoc,
        biprod_inl_desc_f, biprod_inl_desc_f_assoc] using he.symm
    · have he := cupFour_naturality k l u₃ q
      rw [hul] at he
      simpa only [S, T, m, Category.assoc, biprodDegree_inr_assoc,
        biprod_inr_desc_f, biprod_inr_desc_f_assoc, neg_f_apply,
        Preadditive.comp_neg, Preadditive.neg_comp] using congrArg Neg.neg he.symm
  have hd : m q ≫ T.X₂.d (4 + q) (4 + (q + 1)) =
      S.X₂.d q (q + 1) ≫ m (q + 1) :=
    biprodDegree_d k _ _ _ _ (cupFour_d k P₂ u₂ q) (cupFour_d k P₃ u₃ q)
  obtain ⟨z, rfl⟩ := (absoluteCochains k P₁).moduleCat_homologyπ_surjective q a
  have he := delta_four_of_cochain_square k hS hT q
    (cupFour k P₄ u (q + 1)) (m q) (m (q + 1)) (cupFour k P₁ u₁ q)
    (cupFourCycles k P₄ u (q + 1)) (cupFourCycles k P₁ u₁ q)
    (SimplicialRelativeCup.relativeCup k P₄ 4 (q + 1) (4 + (q + 1)) rfl
      ((relativeCochains k P₄).homologyπ 4 u))
    (cupFourCycles_i k P₄ u (q + 1)) (cupFourCycles_i k P₁ u₁ q)
    (fun z₁ => cup_homologyπ (SimplicialRelativeCup.relativeAlexanderWhitney k P₄)
      (λ_ Rₖ).hom 4 (q + 1) (4 + (q + 1)) rfl u z₁) hf hg hd z
  have hc : SimplicialRelativeCup.relativeCup k P₁ 4 q (4 + q) rfl
      ((relativeCochains k P₁).homologyπ 4 u₁)
      ((absoluteCochains k P₁).homologyπ q z) =
      (relativeCochains k P₁).homologyπ (4 + q) (cupFourCycles k P₁ u₁ q z) := by
    unfold SimplicialRelativeCup.relativeCup cupFourCycles
    convert cup_homologyπ (k := k)
      (SimplicialRelativeCup.relativeAlexanderWhitney k P₁) (λ_ Rₖ).hom
      4 q (4 + q) rfl u₁ z using 1
  rw [hc]
  convert he using 1

end MayerVietoris

end Smoothability.RelativeCupMayerVietoris
