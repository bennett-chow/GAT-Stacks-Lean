/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.FiniteThomCup
public import Smoothability.Topology.ThomSquareParity
public import Smoothability.Topology.TopFundamentalClass

/-! # The coefficient of the original tangent Thom square is the original Wu class

Finite-cover projection cup in base degree two represents every original relative
degree-six class. Original diagonal excision and the already normalized diagonal
slant recover its coefficient. In particular, forgetting diagonal support is
injective in this degree; no arbitrary relative forgetful map is cancelled.
-/

public section
noncomputable section
open Bundle CategoryTheory TauCeti DifferentialGeometry.Topology IndexTheory.Donaldson
open scoped Manifold ContDiff

namespace Smoothability

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  (X : Type) [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [T2Space X] [CompactSpace X]

local notation "R" => ModuleCat.of (ZMod 2) (ZMod 2)
local notation "D" => TopPair.ofSubset (X := TopCat.of (X × X)) (Set.diagonal X)ᶜ
local notation "T" => thomPair E (TangentSpace I : X → Type)

/-- The first projection of the original tangent-to-diagonal map is the original
tangent-bundle projection. -/
theorem diagonalThomPairMap_comp_fst :
    TopPair.Hom.fst (diagonalThomPairMap I X) ≫
        TopCat.ofHom (ContinuousMap.fst : C(X × X, X)) =
      TopCat.ofHom ⟨π E (TangentSpace I : X → Type),
        FiberBundle.continuous_proj E (TangentSpace I : X → Type)⟩ := by
  apply TopCat.ext
  intro p
  change (TopPair.Hom.fst (diagonalThomPairMap I X) p).1 = p.proj
  exact (congrArg Prod.fst (diagonalThomPairMap_fst_apply I X p)).trans
    (diagonalNeighborhoodHomeomorph_fst I X p)

/-- Actual diagonal excision intertwines projection cup with the original
degree-four Thom classes, using the actual first projection and bundle projection. -/
theorem diagonalThomCohomologyEquiv_cup_fst_four (hE : Module.finrank ℝ E = 4)
    (q : ℕ) (a : singularModuleCohomology (ZMod 2) q X) :
    diagonalThomCohomologyEquiv I X R R (4 + q)
      (relativeSingularCup (ZMod 2) D 4 q (4 + q) rfl
        (hE ▸ modTwoDiagonalThomClass I X)
        (TopCat.singularCohomologyMap
          (TopCat.ofHom (ContinuousMap.fst : C(X × X, X))) q a)) =
      relativeSingularCup (ZMod 2) T 4 q (4 + q) rfl
        (hE ▸ modTwoThomClass E (TangentSpace I : X → Type))
        (TopCat.singularCohomologyMap
          (TopCat.ofHom ⟨π E (TangentSpace I : X → Type),
            FiberBundle.continuous_proj E (TangentSpace I : X → Type)⟩) q a) := by
  have hclass : TopPair.singularCohomologyMap (diagonalThomPairMap I X) 4
      (hE ▸ modTwoDiagonalThomClass I X) =
        hE ▸ modTwoThomClass E (TangentSpace I : X → Type) :=
    (diagonalThomCohomologyEquiv_apply I X R R 4 _).symm.trans
      (diagonalThomCohomologyEquiv_four_modTwoDiagonalThomClass I X hE)
  have hbase : TopCat.singularCohomologyMap
      (TopPair.Hom.fst (diagonalThomPairMap I X)) q
        (TopCat.singularCohomologyMap
          (TopCat.ofHom (ContinuousMap.fst : C(X × X, X))) q a) =
      TopCat.singularCohomologyMap
        (TopCat.ofHom ⟨π E (TangentSpace I : X → Type),
          FiberBundle.continuous_proj E (TangentSpace I : X → Type)⟩) q a := by
    have hc := ConcreteCategory.congr_hom
      (TopCat.singularCohomologyMap_comp (k := ZMod 2) (M := ModuleCat.of (ZMod 2) (ZMod 2))
        (TopPair.Hom.fst (diagonalThomPairMap I X))
        (TopCat.ofHom (ContinuousMap.fst : C(X × X, X))) q) a
    exact hc.symm.trans (congrArg
      (fun f : (T).fst ⟶ TopCat.of X =>
        TopCat.singularCohomologyMap (k := ZMod 2) (M := ModuleCat.of (ZMod 2) (ZMod 2)) f q a)
      (diagonalThomPairMap_comp_fst I X))
  have hc := relativeSingularCup_naturality (ZMod 2) T (diagonalThomPairMap I X)
    4 q (4 + q) rfl (hE ▸ modTwoDiagonalThomClass I X)
      (TopCat.singularCohomologyMap
        (TopCat.ofHom (ContinuousMap.fst : C(X × X, X))) q a)
  exact (diagonalThomCohomologyEquiv_apply I X R R (4 + q) _).trans
    (hc.symm.trans ((congrArg
      (fun c : (T).singularCohomology R (ZMod 2) R 4 =>
        relativeSingularCup (ZMod 2) T 4 q (4 + q) rfl c
          (TopCat.singularCohomologyMap
            (TopPair.Hom.fst (diagonalThomPairMap I X)) q
              (TopCat.singularCohomologyMap
                (TopCat.ofHom (ContinuousMap.fst : C(X × X, X))) q a))) hclass).trans
      (congrArg
        (relativeSingularCup (ZMod 2) T 4 q (4 + q) rfl
          (hE ▸ modTwoThomClass E (TangentSpace I : X → Type))) hbase)))

variable [ChartedSpace Model4 X] [SimplyConnectedSpace X]

/-- The actual normalized diagonal slant is a left inverse to its first
projection cup action on degree-two classes. -/
theorem modTwoDiagonalClass_cup_fst_slant (hE : Module.finrank ℝ E = 4)
    (u : integralSingularHomology 4 X) (hu : IsFundamentalClass4 u)
    (a : singularModuleCohomology (ZMod 2) 2 X) :
    singularModuleSlant (ZMod 2) 2 4 6 rfl
      (singularModuleCup (ZMod 2) 4 2 6 rfl (hE ▸ modTwoDiagonalClass I X)
        (singularModuleCohomologyMap (ZMod 2) 2 (ContinuousMap.fst : C(X × X, X)) a))
      (integralHomologyModTwoMap X 4 u) = a := by
  classical
  let := modTwoCohomology_finite u hu
  let b := Module.finBasis (ZMod 2) (singularModuleCohomology (ZMod 2) 2 X)
  let c := (modTwoIntersection u).dualBasis
    (modTwoIntersection_isPerfPair u hu).nondegenerate b
  have hT : singularModuleEvaluation (ZMod 2) 4 (modTwoTopClass X u hu)
      (integralHomologyModTwoMap X 4 u) = 1 := by
    rw [← modTwoTopEvaluationEquiv_singularEvaluation X u hu]
    exact (modTwoTopEvaluationEquiv X u hu).apply_symm_apply 1
  rw [← singularModuleCup_comm_modTwo (rfl : 4 + 2 = 6)
    (hE ▸ modTwoDiagonalClass I X)
      (singularModuleCohomologyMap (ZMod 2) 2 (ContinuousMap.fst : C(X × X, X)) a)]
  exact singularModuleSlant_fst_cup_expansion_four
    (modTwoTopClass X u hu) (integralHomologyModTwoMap X 4 u) hT b c
    (singularModuleOne (ZMod 2) X) (hE ▸ modTwoDiagonalClass I X)
    (modTwoDiagonalClass_dualBasis_formula I X hE u hu b) a

private theorem relativeDiagonalCup_fst_slant (hE : Module.finrank ℝ E = 4)
    (u : integralSingularHomology 4 X) (hu : IsFundamentalClass4 u)
    (a : singularModuleCohomology (ZMod 2) 2 X) :
    singularModuleSlant (ZMod 2) 2 4 6 rfl
      ((D).singularCohomologyπ R (ZMod 2) R 6
        (relativeSingularCup (ZMod 2) D 4 2 6 rfl
          (hE ▸ modTwoDiagonalThomClass I X)
          (TopCat.singularCohomologyMap
            (TopCat.ofHom (ContinuousMap.fst : C(X × X, X))) 2 a)))
      (integralHomologyModTwoMap X 4 u) = a := by
  have hcast (n m : ℕ) (h : n = m)
      (c : (D).singularCohomology R (ZMod 2) R n) :
      (D).singularCohomologyπ R (ZMod 2) R m (h ▸ c) =
        h ▸ (D).singularCohomologyπ R (ZMod 2) R n c := by
    subst m
    rfl
  have hc := relativeSingularCup_absolute (ZMod 2) D 4 2 6 rfl
    (hE ▸ modTwoDiagonalThomClass I X)
    (TopCat.singularCohomologyMap
      (TopCat.ofHom (ContinuousMap.fst : C(X × X, X))) 2 a)
  have hclass : (D).singularCohomologyπ R (ZMod 2) R 4
      (hE ▸ modTwoDiagonalThomClass I X) = hE ▸ modTwoDiagonalClass I X :=
    hcast _ _ hE (modTwoDiagonalThomClass I X)
  have hcup := congrArg
    (fun c : singularModuleCohomology (ZMod 2) 4 (X × X) =>
      singularModuleCup (ZMod 2) 4 2 6 rfl c
        (singularModuleCohomologyMap (ZMod 2) 2 (ContinuousMap.fst : C(X × X, X)) a))
    hclass
  exact (congrArg
    (fun c : singularModuleCohomology (ZMod 2) 6 (X × X) =>
      singularModuleSlant (ZMod 2) 2 4 6 rfl c (integralHomologyModTwoMap X 4 u))
    (hc.trans hcup)).trans (modTwoDiagonalClass_cup_fst_slant I X hE u hu a)

/-- Every original diagonal-supported degree-six class is recovered from the
slant of its absolute image. Finite-cover Thom cup supplies the representation. -/
theorem diagonalCohomology_six_eq_cup_slant (hE : Module.finrank ℝ E = 4)
    (u : integralSingularHomology 4 X) (hu : IsFundamentalClass4 u)
    (r : (D).singularCohomology R (ZMod 2) R 6) :
    r = relativeSingularCup (ZMod 2) D 4 2 6 rfl
      (hE ▸ modTwoDiagonalThomClass I X)
      (TopCat.singularCohomologyMap
        (TopCat.ofHom (ContinuousMap.fst : C(X × X, X))) 2
        (singularModuleSlant (ZMod 2) 2 4 6 rfl
          ((D).singularCohomologyπ R (ZMod 2) R 6 r)
          (integralHomologyModTwoMap X 4 u))) := by
  have hbij := relativeSingularCup_isThomClass_rankFour_bijective_of_compactSpace
    E (TangentSpace I : X → Type) hE
    (modTwoThomClass E (TangentSpace I : X → Type))
    (isThomClass_modTwoThomClass E (TangentSpace I : X → Type)) 2 (by decide)
  obtain ⟨a, ha⟩ := hbij.surjective (diagonalThomCohomologyEquiv I X R R 6 r)
  have hr : r = relativeSingularCup (ZMod 2) D 4 2 6 rfl
      (hE ▸ modTwoDiagonalThomClass I X)
      (TopCat.singularCohomologyMap
        (TopCat.ofHom (ContinuousMap.fst : C(X × X, X))) 2 a) := by
    apply (diagonalThomCohomologyEquiv I X R R 6).injective
    exact ha.symm.trans (diagonalThomCohomologyEquiv_cup_fst_four I X hE 2 a).symm
  have hcoefficient : singularModuleSlant (ZMod 2) 2 4 6 rfl
      ((D).singularCohomologyπ R (ZMod 2) R 6 r)
      (integralHomologyModTwoMap X 4 u) = a := by
    rw [hr]
    exact relativeDiagonalCup_fst_slant I X hE u hu a
  rw [hcoefficient]
  exact hr

include I in
/-- In degree six the original diagonal relative-to-absolute map is injective,
proved by its actual Thom coefficient reconstruction. -/
theorem diagonalCohomology_forget_six_injective (hE : Module.finrank ℝ E = 4) :
    Function.Injective ((D).singularCohomologyπ R (ZMod 2) R 6) := by
  obtain ⟨u, hu⟩ := exists_fundamentalClass4 X
  intro r s hrs
  calc
    r = relativeSingularCup (ZMod 2) D 4 2 6 rfl
        (hE ▸ modTwoDiagonalThomClass I X)
        (TopCat.singularCohomologyMap
          (TopCat.ofHom (ContinuousMap.fst : C(X × X, X))) 2
          (singularModuleSlant (ZMod 2) 2 4 6 rfl
            ((D).singularCohomologyπ R (ZMod 2) R 6 r)
            (integralHomologyModTwoMap X 4 u))) :=
      diagonalCohomology_six_eq_cup_slant I X hE u hu r
    _ = relativeSingularCup (ZMod 2) D 4 2 6 rfl
        (hE ▸ modTwoDiagonalThomClass I X)
        (TopCat.singularCohomologyMap
          (TopCat.ofHom (ContinuousMap.fst : C(X × X, X))) 2
          (singularModuleSlant (ZMod 2) 2 4 6 rfl
            ((D).singularCohomologyπ R (ZMod 2) R 6 s)
            (integralHomologyModTwoMap X 4 u))) :=
      congrArg
        (fun c : singularModuleCohomology (ZMod 2) 6 (X × X) =>
          relativeSingularCup (ZMod 2) D 4 2 6 rfl
            (hE ▸ modTwoDiagonalThomClass I X)
            (TopCat.singularCohomologyMap
              (TopCat.ofHom (ContinuousMap.fst : C(X × X, X))) 2
              (singularModuleSlant (ZMod 2) 2 4 6 rfl c
                (integralHomologyModTwoMap X 4 u)))) hrs
    _ = s := (diagonalCohomology_six_eq_cup_slant I X hE u hu s).symm

/-- The original tangent Thom square is projection cup with the independently
defined original cohomological Wu class. -/
theorem relativeSqTwoFour_modTwoTangentThomClass_eq_cup_wu
    (hE : Module.finrank ℝ E = 4)
    (u : integralSingularHomology 4 X) (hu : IsFundamentalClass4 u) :
    relativeSqTwoFour T (hE ▸ modTwoThomClass E (TangentSpace I : X → Type)) =
      relativeSingularCup (ZMod 2) T 4 2 6 rfl
        (hE ▸ modTwoThomClass E (TangentSpace I : X → Type))
        (TopCat.singularCohomologyMap
          (TopCat.ofHom ⟨π E (TangentSpace I : X → Type),
            FiberBundle.continuous_proj E (TangentSpace I : X → Type)⟩) 2
          (cohomologicalWuTwo u hu)) := by
  have hr := congrArg (diagonalThomCohomologyEquiv I X R R 6)
    (diagonalCohomology_six_eq_cup_slant I X hE u hu
      (relativeSqTwoFour D (hE ▸ modTwoDiagonalThomClass I X)))
  have hs : singularModuleSlant (ZMod 2) 2 4 6 rfl
      ((D).singularCohomologyπ R (ZMod 2) R 6
        (relativeSqTwoFour D (hE ▸ modTwoDiagonalThomClass I X)))
      (integralHomologyModTwoMap X 4 u) = cohomologicalWuTwo u hu := by
    exact (congrArg
      (fun c : singularModuleCohomology (ZMod 2) 6 (X × X) =>
        singularModuleSlant (ZMod 2) 2 4 6 rfl c (integralHomologyModTwoMap X 4 u))
      (singularSqTwoFour_modTwoDiagonalClass I X hE).symm).trans
      (singularSqTwoFour_diagonal_slant I X hE u hu)
  exact (relativeSqTwoFour_modTwoDiagonalThomClass I X hE).symm.trans
    (hr.trans ((diagonalThomCohomologyEquiv_cup_fst_four I X hE 2 _).trans
      (congrArg
        (fun a : singularModuleCohomology (ZMod 2) 2 X =>
          relativeSingularCup (ZMod 2) T 4 2 6 rfl
            (hE ▸ modTwoThomClass E (TangentSpace I : X → Type))
            (TopCat.singularCohomologyMap
              (TopCat.ofHom ⟨π E (TangentSpace I : X → Type),
                FiberBundle.continuous_proj E (TangentSpace I : X → Type)⟩) 2 a)) hs)))

/-- Vanishing of the actual tangent Thom square is equivalent to vanishing of
the original Wu class; the converse uses the proved coefficient formula. -/
theorem relativeSqTwoFour_modTwoTangentThomClass_eq_zero_iff_wu
    (hE : Module.finrank ℝ E = 4)
    (u : integralSingularHomology 4 X) (hu : IsFundamentalClass4 u) :
    relativeSqTwoFour T (hE ▸ modTwoThomClass E (TangentSpace I : X → Type)) = 0 ↔
      cohomologicalWuTwo u hu = 0 := by
  constructor
  · exact cohomologicalWuTwo_eq_zero_of_thom_square_zero I X hE u hu
  · intro hw
    rw [relativeSqTwoFour_modTwoTangentThomClass_eq_cup_wu I X hE u hu,
      hw, map_zero]
    exact (relativeSingularCup (ZMod 2) T 4 2 6 rfl
      (hE ▸ modTwoThomClass E (TangentSpace I : X → Type))).map_zero

/-- Whole integral evenness is equivalent to the vanishing of the original
tangent Thom square, without assuming a tangent Spin comparison. -/
theorem integralIntersection_even_iff_tangent_thom_square_zero
    (hE : Module.finrank ℝ E = 4)
    (u : integralSingularHomology 4 X) (hu : IsFundamentalClass4 u) :
    (∀ a : IntegralH2 X, Even (intersectionForm u a a)) ↔
      relativeSqTwoFour T (hE ▸ modTwoThomClass E (TangentSpace I : X → Type)) = 0 := by
  rw [integralIntersection_even_iff_cohomologicalWuTwo_zero,
    relativeSqTwoFour_modTwoTangentThomClass_eq_zero_iff_wu I X hE u hu]

end Smoothability
