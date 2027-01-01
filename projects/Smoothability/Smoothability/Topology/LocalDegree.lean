/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.OrientationIndependence
public import DifferentialGeometry.Topology.Homology.RelativeOpenEmbedding

/-! # Detecting fundamental classes through one local degree -/

public section
noncomputable section

open Set Topology DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability

universe u
variable {X Y U : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace U]

private theorem relativeHomologyMap_bijective_of_image_eq
    (n : ℕ) (f : C(X, Y)) (hf : IsOpenEmbedding f) (K : Set X) (B : Set Y)
    (hB : f '' K = B) (hclosed : IsClosed B) (hm : MapsTo f Kᶜ Bᶜ) :
    Function.Bijective (integralRelativeHomologyMap n f hm) := by
  subst B
  exact integralRelativeHomologyMap_bijective_of_isOpenEmbedding_of_isClosed_image n f hf K hclosed

/-- An open embedding induces an isomorphism of actual local singular homology. -/
theorem integralLocalHomologyMap_bijective_of_openEmbedding [T1Space Y]
    (n : ℕ) (f : C(X, Y)) (hf : IsOpenEmbedding f) (x : X) :
    Function.Bijective (integralRelativeHomologyMap n f
      (show MapsTo f ({x}ᶜ : Set X) ({f x}ᶜ : Set Y) from fun _ hy => hf.injective.ne hy)) :=
  relativeHomologyMap_bijective_of_image_eq n f hf {x} {f x} image_singleton
    isClosed_singleton _

/-- The local excision isomorphism with an explicitly specified image point. -/
theorem integralLocalHomologyMap_bijective_of_openEmbedding_at [T1Space Y]
    (n : ℕ) (f : C(X, Y)) (hf : IsOpenEmbedding f) (x : X) (y : Y) (hy : f x = y) :
    Function.Bijective (integralRelativeHomologyMap n f
      (show MapsTo f ({x}ᶜ : Set X) ({y}ᶜ : Set Y) from
        fun _ hx h => hx (hf.injective (h.trans hy.symm)))) := by
  subst y
  exact integralLocalHomologyMap_bijective_of_openEmbedding n f hf x

/-- A map with a unique preimage at a point, and an open section near that point,
induces a local homology isomorphism. The proof uses actual pair maps and excision. -/
theorem integralLocalHomologyMap_bijective_of_open_section [T1Space X] [T1Space Y]
    (n : ℕ) (f : C(X, Y)) (i : C(U, X)) (hi : IsOpenEmbedding i)
    (j : C(U, Y)) (hj : IsOpenEmbedding j) (hij : f.comp i = j) (x : U)
    (hfiber : ∀ z, f z = j x → z = i x) :
    Function.Bijective (integralRelativeHomologyMap n f
      (show MapsTo f ({i x}ᶜ : Set X) ({j x}ᶜ : Set Y) from fun z hz h => hz (hfiber z h))) := by
  let hF : MapsTo f ({i x}ᶜ : Set X) ({j x}ᶜ : Set Y) := fun z hz h => hz (hfiber z h)
  let hI : MapsTo i ({x}ᶜ : Set U) ({i x}ᶜ : Set X) := fun _ hz => hi.injective.ne hz
  let hJ : MapsTo j ({x}ᶜ : Set U) ({j x}ᶜ : Set Y) := fun _ hz => hj.injective.ne hz
  let F := integralRelativeHomologyMap n f hF
  let I := integralRelativeHomologyMap n i hI
  let J := integralRelativeHomologyMap n j hJ
  have hIbij : Function.Bijective I := integralLocalHomologyMap_bijective_of_openEmbedding n i hi x
  have hJbij : Function.Bijective J := integralLocalHomologyMap_bijective_of_openEmbedding n j hj x
  have hcomp : F.comp I = J := by
    dsimp only [F, I, J]
    rw [← integralRelativeHomologyMap_comp]
    subst j
    rfl
  change Function.Bijective F
  constructor
  · intro a b hab
    obtain ⟨a', rfl⟩ := hIbij.surjective a
    obtain ⟨b', rfl⟩ := hIbij.surjective b
    have hEq : J a' = J b' := by
      rw [← hcomp]
      exact hab
    exact congrArg I (hJbij.injective hEq)
  · intro b
    obtain ⟨a, ha⟩ := hJbij.surjective b
    exact ⟨I a, (LinearMap.congr_fun hcomp a).trans ha⟩

/-- A local generator is preserved at a unique fiber with an open section. -/
theorem local_generator_map_of_open_section [T1Space X] [T1Space Y]
    (n : ℕ) (f : C(X, Y)) (i : C(U, X)) (hi : IsOpenEmbedding i)
    (j : C(U, Y)) (hj : IsOpenEmbedding j) (hij : f.comp i = j) (x : U)
    (hfiber : ∀ z, f z = j x → z = i x) (a : integralSingularHomology n X)
    (ha : Function.Bijective (fun k : ℤ => k • integralAbsoluteToRelative n ({i x}ᶜ : Set X) a)) :
    Function.Bijective (fun k : ℤ => k • integralAbsoluteToRelative n ({j x}ᶜ : Set Y)
      (integralSingularHomologyMap n f a)) := by
  let hF : MapsTo f ({i x}ᶜ : Set X) ({j x}ᶜ : Set Y) := fun z hz h => hz (hfiber z h)
  let F := integralRelativeHomologyMap n f hF
  have hnat := LinearMap.congr_fun (integralAbsoluteToRelative_natural n f hF) a
  have heq : (fun k : ℤ => k • integralAbsoluteToRelative n ({j x}ᶜ : Set Y)
      (integralSingularHomologyMap n f a)) =
      F ∘ (fun k : ℤ => k • integralAbsoluteToRelative n ({i x}ᶜ : Set X) a) := by
    funext k
    simp only [Function.comp_apply, map_zsmul]
    exact congrArg (fun b => k • b) hnat
  rw [heq]
  exact (integralLocalHomologyMap_bijective_of_open_section n f i hi j hj hij x hfiber).comp ha

/-- On a closed simply connected TOP four-manifold, being a local generator at
one point already characterizes an actual global fundamental class. -/
theorem isFundamentalClass4_of_local_generator_at
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace Model4 M] [SimplyConnectedSpace M]
    (a : integralSingularHomology 4 M) (x : M)
    (ha : Function.Bijective (fun k : ℤ => k • integralAbsoluteToRelative 4 ({x}ᶜ : Set M) a)) :
    IsFundamentalClass4 a := by
  obtain ⟨μ, hμ⟩ := exists_fundamentalClass4 M
  have hd : Module.finrank ℝ Model4 ≤ 4 := by simp [Model4]
  have hlocal := integralAbsoluteToRelative_bijective_of_local_generators
    (E := Model4) 4 hd μ hμ x
  have hμgen := absolute_generator_of_local_generators (E := Model4) 4 hd μ hμ x
  have hagen : Function.Bijective (fun k : ℤ => k • a) := by
    constructor
    · intro k l h
      apply ha.injective
      simpa only [map_zsmul] using congrArg (integralAbsoluteToRelative 4 ({x}ᶜ : Set M)) h
    · intro b
      obtain ⟨k, hk⟩ := ha.surjective (integralAbsoluteToRelative 4 ({x}ᶜ : Set M) b)
      exact ⟨k, hlocal.injective (by simpa only [map_zsmul] using hk)⟩
  rcases AddCommGroup.eq_or_eq_neg_of_bijective_zsmul μ a hμgen hagen with rfl | rfl
  · exact hμ
  · exact isFundamentalClass4_neg μ hμ

end Smoothability
