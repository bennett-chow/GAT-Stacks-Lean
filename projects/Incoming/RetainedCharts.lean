/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted use of Peng Lu's projective inverse and regular-section argument.
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcompatible

/-! # Holomorphicity of the retained target identification

Unlike two presentations of the source, these are open sets of different
varieties. The forward direction uses pullback of regular functions. In the
reverse direction use the isomorphism of stalks over the specified open.
-/

noncomputable section

open Set Filter Manifold CategoryTheory AlgebraicGeometry
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology
open private original_iso from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscSourceInverse
open private back_section back_patch
  from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointback
open private compatible_sections
  from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcompatible

namespace MMPCheck

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "gradeℂ" => (fun n : ℕ => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {V U : Type*} [TopologicalSpace V] [TopologicalSpace U]
    [ChartedSpace F V] [ChartedSpace F U]
    [IsManifold 𝓘(ℂ, F) ∞ V] [IsManifold 𝓘(ℂ, F) ∞ U]

local notation "IC" => 𝓘(ℂ, F)

/-- The maps on ordinary complex points are the specified homeomorphism and
its inverse. No differentiability of either point map is assumed. -/
theorem retained_charts {X Y : Scheme.{0}} (π : X ⟶ Y) (G : Y.Opens)
    [IsIso (π ∣_ G)] (a : V → (Sℂ ⟶ X)) (r : U → (Sℂ ⟶ Y))
    (e : V ≃ₜ U) (he : ∀ x, r (e x) = a x ≫ π)
    (hG : ∀ y, r y (IsLocalRing.closedPoint ℂ) ∈ G)
    (n d : ℕ) (i : X ⟶ Proj (gradeℂ n)) [IsClosedImmersion i]
    (j : Y ⟶ Proj (gradeℂ d)) [IsClosedImmersion j]
    (hi : nativeDiscPointImmersion (gradeℂ n) i MvPolynomial.X
      (MvPolynomial.isHomogeneous_X ℂ) F (fun x => a x (IsLocalRing.closedPoint ℂ))
      (fun x => nativeDiscPointEvaluation (a x)))
    (hj : nativeDiscPointImmersion (gradeℂ d) j MvPolynomial.X
      (MvPolynomial.isHomogeneous_X ℂ) F (fun y => r y (IsLocalRing.closedPoint ℂ))
      (fun y => nativeDiscPointEvaluation (r y))) :
    ∃ f : V ≃ₘ⟮IC, IC⟯ U, (∀ x, f x = e x) ∧ (∀ y, f.symm y = e.symm y) ∧
      (∀ x, r (f x) = a x ≫ π) ∧ ∀ y, a (f.symm y) ≫ π = r y := by
  have ha := compatible_sections n i a hi
  have hr := compatible_sections d j r hj
  have inv (y : U) : r y = a (e.symm y) ≫ π := by rw [← he, e.apply_symm_apply]
  have hf : ContMDiff IC IC ∞ e := by
    intro x
    obtain ⟨b, hb, hZ⟩ := hj (e x)
    refine back_patch (gradeℂ d) j MvPolynomial.X (MvPolynomial.isHomogeneous_X ℂ)
      (fun y => r y (IsLocalRing.closedPoint ℂ)) (fun y => nativeDiscPointEvaluation (r y))
      e x (chartAt F (e x)) b (IsManifold.chart_mem_maximalAtlas (e x))
      (mem_chart_source F (e x)) hb hr.1.1 e.continuous.continuousAt ?_ hZ
    intro W hx u
    have hx' : a x (IsLocalRing.closedPoint ℂ) ∈ π ⁻¹ᵁ W := by
      rw [he x] at hx
      exact hx
    obtain ⟨E, _, hE⟩ := ha.1.2 _ x hx'
    let w := π.app W u
    have hval := Eventually.of_forall (f := 𝓝 x) fun y hy => hE y hy w
    refine ⟨fun y => E y w, ha.2 _ x hx' w _ hval, Eventually.of_forall ?_⟩
    intro y
    rw [he y]
    intro hy
    have hs := ConcreteCategory.congr_hom (Scheme.stalkClosedPointTo_comp (a y) π)
      (Y.presheaf.germ W _ hy u)
    exact (hE y hy w).trans (hs.trans (congrArg (nativeDiscPointEvaluation (a y))
      (π.germ_stalkMap_apply W _ hy u))).symm
  have hk : ContMDiff IC IC ∞ e.symm := by
    intro y
    obtain ⟨b, hb, hZ⟩ := hi (e.symm y)
    have hy := hG y
    rw [inv y] at hy
    have hs := original_iso π G ⟨a (e.symm y) (IsLocalRing.closedPoint ℂ), hy⟩
    exact back_patch (gradeℂ n) i MvPolynomial.X (MvPolynomial.isHomogeneous_X ℂ)
      (fun x => a x (IsLocalRing.closedPoint ℂ)) (fun x => nativeDiscPointEvaluation (a x))
      e.symm y (chartAt F (e.symm y)) b (IsManifold.chart_mem_maximalAtlas (e.symm y))
      (mem_chart_source F (e.symm y)) hb ha.1.1 e.symm.continuous.continuousAt
      (back_section π a r e.symm y ha.1.1 e.symm.continuous.continuousAt
        (Eventually.of_forall inv) hr hs) hZ
  exact ⟨⟨e.toEquiv, hf, hk⟩, fun _ => rfl, fun _ => rfl, he, fun y => (inv y).symm⟩

end MMPCheck

end
