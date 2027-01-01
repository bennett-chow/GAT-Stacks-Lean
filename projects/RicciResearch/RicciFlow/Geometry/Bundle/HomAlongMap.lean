/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Bundle.KernelCoordinates

/-! A smooth family of bundle homomorphisms along an arbitrary smooth
base map is detected by its action on smooth sections. Local frames are
extended only near the point under consideration; no global frame is assumed. -/

noncomputable section
open Bundle Manifold Set FiberBundle DifferentialGeometry
open scoped Manifold Topology ContDiff

namespace RicciFlow.Geometry.Bundle

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
variable {F G B : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace B] [ChartedSpace G B]

/-- Relative smoothness of a homomorphism field is detected by its action on
smooth domain sections, including parameter points on the domain boundary. -/
theorem contMDiffWithinAt_homAlongMap_of_apply
    {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    {V₁ : M → Type*} [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)]
    [TopologicalSpace (TotalSpace F₁ V₁)] [∀ x, TopologicalSpace (V₁ x)]
    [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁]
    [ContMDiffVectorBundle ∞ F₁ V₁ I]
    {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {V₂ : M → Type*} [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℝ (V₂ x)]
    [TopologicalSpace (TotalSpace F₂ V₂)] [∀ x, TopologicalSpace (V₂ x)]
    [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂]
    [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul ℝ (V₂ x)]
    (bmap : B → M) (S : Set B) (p₀ : B) (hp₀ : p₀ ∈ S) (hb : ContMDiffWithinAt J I ∞ bmap S p₀)
    (φ : ∀ p : B, V₁ (bmap p) →L[ℝ] V₂ (bmap p))
    (h : ∀ (Y : Cₛ^∞⟮I; F₁, V₁⟯),
      ContMDiffWithinAt J (I.prod 𝓘(ℝ, F₂)) ∞
        (fun p : B => TotalSpace.mk' F₂ (E := V₂) (bmap p) (φ p (Y (bmap p)))) S p₀) :
    ContMDiffWithinAt J (I.prod 𝓘(ℝ, F₁ →L[ℝ] F₂)) ∞
      (fun p : B => TotalSpace.mk' (F₁ →L[ℝ] F₂)
        (E := fun x : M => V₁ x →L[ℝ] V₂ x) (bmap p) (φ p)) S p₀ := by
  rw [contMDiffWithinAt_hom_bundle]
  exact ⟨hb, contMDiffWithinAt_kernelCoordinates_of_apply bmap bmap S p₀ hp₀ hb hb φ h⟩

/-- A homomorphism field is smooth at a parameter point if its base map
and its action on every smooth domain section are smooth there. -/
theorem contMDiffAt_homAlongMap_of_apply
    {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    {V₁ : M → Type*} [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)]
    [TopologicalSpace (TotalSpace F₁ V₁)] [∀ x, TopologicalSpace (V₁ x)]
    [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁]
    [ContMDiffVectorBundle ∞ F₁ V₁ I]
    {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {V₂ : M → Type*} [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℝ (V₂ x)]
    [TopologicalSpace (TotalSpace F₂ V₂)] [∀ x, TopologicalSpace (V₂ x)]
    [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂]
    [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul ℝ (V₂ x)]
    (bmap : B → M) (p₀ : B) (hb : ContMDiffAt J I ∞ bmap p₀)
    (φ : ∀ p : B, V₁ (bmap p) →L[ℝ] V₂ (bmap p))
    (h : ∀ (Y : Cₛ^∞⟮I; F₁, V₁⟯),
      ContMDiffAt J (I.prod 𝓘(ℝ, F₂)) ∞
        (fun p : B => TotalSpace.mk' F₂ (E := V₂) (bmap p) (φ p (Y (bmap p)))) p₀) :
    ContMDiffAt J (I.prod 𝓘(ℝ, F₁ →L[ℝ] F₂)) ∞
      (fun p : B => TotalSpace.mk' (F₁ →L[ℝ] F₂)
        (E := fun x : M => V₁ x →L[ℝ] V₂ x) (bmap p) (φ p)) p₀ := by
  exact contMDiffWithinAt_univ.mp
    (contMDiffWithinAt_homAlongMap_of_apply bmap univ p₀ (mem_univ _)
      hb.contMDiffWithinAt φ (fun Y => (h Y).contMDiffWithinAt))

/-- Smoothness of a homomorphism field along a smooth base map follows
from smoothness of its action on every smooth domain section. This includes
joint parameters and moving base points in the same theorem. -/
theorem contMDiff_homAlongMap_of_apply
    {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    {V₁ : M → Type*} [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)]
    [TopologicalSpace (TotalSpace F₁ V₁)] [∀ x, TopologicalSpace (V₁ x)]
    [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁]
    [ContMDiffVectorBundle ∞ F₁ V₁ I]
    {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {V₂ : M → Type*} [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℝ (V₂ x)]
    [TopologicalSpace (TotalSpace F₂ V₂)] [∀ x, TopologicalSpace (V₂ x)]
    [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂]
    [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul ℝ (V₂ x)]
    (bmap : B → M) (hb : ContMDiff J I ∞ bmap)
    (φ : ∀ p : B, V₁ (bmap p) →L[ℝ] V₂ (bmap p))
    (h : ∀ (Y : Cₛ^∞⟮I; F₁, V₁⟯),
      ContMDiff J (I.prod 𝓘(ℝ, F₂)) ∞
        (fun p : B => TotalSpace.mk' F₂ (E := V₂) (bmap p) (φ p (Y (bmap p))))) :
    ContMDiff J (I.prod 𝓘(ℝ, F₁ →L[ℝ] F₂)) ∞
      (fun p : B => TotalSpace.mk' (F₁ →L[ℝ] F₂)
        (E := fun x : M => V₁ x →L[ℝ] V₂ x) (bmap p) (φ p)) := by
  intro p
  exact contMDiffAt_homAlongMap_of_apply bmap p hb.contMDiffAt φ
    (fun Y => (h Y).contMDiffAt)

end RicciFlow.Geometry.Bundle
