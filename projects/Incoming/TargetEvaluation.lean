/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted identification of projective ratios for the given morphism.
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointchartsplit
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointatlas

/-! # Projective coordinates after evaluating a composite morphism

Evaluate each degree-zero fraction at the very same complex point.
This gives equality of the coordinate functions on the entire chart
domain and hence equality of their derivatives at the center.
-/

noncomputable section
open Manifold CategoryTheory AlgebraicGeometry HomogeneousLocalization Filter
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

namespace MMPCheck

open private atlas_patch from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointatlas
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

/-- A projective chart test for the composite gives the chart test
on the target for the marked points. -/
theorem target_evaluation {σ : Type*} {A : Type} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] {X Y : Scheme.{0}}
    (π : X ⟶ Y) (j : Y ⟶ Proj 𝒜) {β : Type*} (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1)
    {F S : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace S] [ChartedSpace F S] (r : S → (Sℂ ⟶ X)) (u : S → (Sℂ ⟶ Y))
    (he : ∀ y, r y ≫ π = u y)
    (hi : nativeDiscPointImmersion 𝒜 (π ≫ j) v hv F
      (fun y => r y (IsLocalRing.closedPoint ℂ)) (fun y => nativeDiscPointEvaluation (r y))) :
    nativeDiscPointImmersion 𝒜 j v hv F
      (fun y => u y (IsLocalRing.closedPoint ℂ)) (fun y => nativeDiscPointEvaluation (u y)) := by
  have hu : u = fun y => r y ≫ π := funext fun y => (he y).symm
  subst u
  intro y c
  obtain ⟨b, hp, hd⟩ := hi y
  let m := fun t => r (c.symm t) (IsLocalRing.closedPoint ℂ)
  let ε := fun t => nativeDiscPointEvaluation (r (c.symm t))
  let a := fun t => (r (c.symm t) ≫ π) (IsLocalRing.closedPoint ℂ)
  let δ := fun t => nativeDiscPointEvaluation (r (c.symm t) ≫ π)
  let P := nativeDiscPatchEval 𝒜 (π ≫ j) m ε (v b)
  let Q := nativeDiscPatchEval 𝒜 j a δ (v b)
  have eq : Q = P := by
    funext l t
    exact (atlas_patch 𝒜 π j (r (c.symm t)) (v b) l).symm
  refine ⟨b, ⟨hp.1, ?_, ?_⟩, ?_⟩
  · intro k
    let l := algebraMap (𝒜 0) (Away 𝒜 (v b)) k
    change ∀ᶠ t in 𝓝 (c y), Q l t = Q l (c y)
    rw [eq]
    exact hp.2.1 k
  · intro k
    change ContDiffAt ℂ ∞ (Q (Away.isLocalizationElem (hv b) (hv k))) (c y)
    rw [eq]
    exact hp.2.2 k
  · change Function.Injective (fderiv ℂ
      (fun t k => Q (Away.isLocalizationElem (hv b) (hv k)) t) (c y))
    rw [eq]
    exact hd

end MMPCheck

end
