/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Bundle.HomAlongMap
import RicciFlow.Geometry.Manifold.OneFormRepresentations

/-! Smoothness of covectors along arbitrary parameterized base points,
detected by their scalar evaluations on smooth tangent fields. -/

noncomputable section
open Bundle Manifold Set Filter FiberBundle DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff

namespace RicciFlow.Geometry.Bundle

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
variable {F G B : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace B] [ChartedSpace G B]

private local instance : FiberBundle E (TangentSpace I : M → Type _) :=
  TangentSpace.fiberBundle (I := I) (M := M)
private local instance : VectorBundle ℝ E (TangentSpace I : M → Type _) :=
  TangentSpace.vectorBundle (I := I) (M := M)

/-- Relative smoothness of actual covectors is detected by evaluations on
smooth tangent fields, including parameter points on the domain boundary. -/
theorem contMDiffWithinAt_covectorAlongMap_of_apply
    (bmap : B → M) (S : Set B) (p₀ : B) (hp₀ : p₀ ∈ S) (hb : ContMDiffWithinAt J I ∞ bmap S p₀)
    (A : ∀ p : B, Tensor0SSpace 1 I (bmap p))
    (hA : ∀ X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
      ContMDiffWithinAt J 𝓘(ℝ, ℝ) ∞ (fun p => A p (fun _ => X (bmap p))) S p₀) :
    ContMDiffWithinAt J (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E)) ∞
      (fun p : B => (⟨bmap p, A p⟩ :
        TotalSpace (Tensor0SModel 1 ℝ E) (fun x => Tensor0SSpace 1 I x))) S p₀ := by
  have hC : ContMDiffWithinAt J (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun p : B => (⟨bmap p, cotangentToCLM (A p)⟩ :
        TotalSpace (E →L[ℝ] ℝ) (fun x => TangentSpace I x →L[ℝ] ℝ))) S p₀ := by
    apply contMDiffWithinAt_homAlongMap_of_apply (F₁ := E) (V₁ := (TangentSpace I : M → Type _))
      (F₂ := ℝ) (V₂ := Bundle.Trivial M ℝ) bmap S p₀ hp₀ hb
    intro X
    rw [Bundle.contMDiffWithinAt_totalSpace]
    exact ⟨hb, hA X⟩
  rw [Bundle.contMDiffWithinAt_totalSpace]
  refine ⟨hb, ?_⟩
  let ec := trivializationAt (E →L[ℝ] ℝ)
    (fun x : M => TangentSpace I x →L[ℝ] ℝ) (bmap p₀)
  have hc : ContMDiffWithinAt J 𝓘(ℝ, E →L[ℝ] ℝ) ∞
      (fun p : B => (ec ⟨bmap p, cotangentToCLM (A p)⟩).2) S p₀ :=
    ((Bundle.contMDiffWithinAt_totalSpace (F := E →L[ℝ] ℝ)
      (E := fun x : M => TangentSpace I x →L[ℝ] ℝ)).mp hC).2
  let L := (continuousMultilinearCurryFin1 ℝ E ℝ).symm.toContinuousLinearMap
  have hL := L.contMDiff.contMDiffAt.comp_contMDiffWithinAt p₀ hc
  refine hL.congr_of_eventuallyEq_of_mem ?_ hp₀
  have he : ∀ᶠ p in 𝓝[S] p₀, bmap p ∈ ec.baseSet :=
    hb.continuousWithinAt
      (ec.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ _))
  filter_upwards [he] with p hp
  apply ContinuousMultilinearMap.ext
  intro v
  change A p (fun i : Fin 1 =>
    (trivializationAt E (TangentSpace I) (bmap p₀)).symmL ℝ (bmap p) (v i)) =
      (ec ⟨bmap p, cotangentToCLM (A p)⟩).2 (v 0)
  dsimp only [ec]
  rw [hom_trivializationAt_apply]
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
  rw [Trivialization.continuousLinearMapAt_apply,
    Trivialization.coe_linearMapAt_of_mem _ (by
      change bmap p ∈ (Set.univ : Set M)
      exact Set.mem_univ _)]
  change A p (fun i : Fin 1 =>
    (trivializationAt E (TangentSpace I) (bmap p₀)).symmL ℝ (bmap p) (v i)) =
      A p (fun _ : Fin 1 =>
        (trivializationAt E (TangentSpace I) (bmap p₀)).symmL ℝ (bmap p) (v 0))
  apply congrArg (A p)
  funext i
  fin_cases i
  rfl

/-- Actual covectors along a parameterized base point are smooth at that
point if the base map and all evaluations on smooth tangent fields are smooth there. -/
theorem contMDiffAt_covectorAlongMap_of_apply
    (bmap : B → M) (p₀ : B) (hb : ContMDiffAt J I ∞ bmap p₀)
    (A : ∀ p : B, Tensor0SSpace 1 I (bmap p))
    (hA : ∀ X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
      ContMDiffAt J 𝓘(ℝ, ℝ) ∞ (fun p => A p (fun _ => X (bmap p))) p₀) :
    ContMDiffAt J (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E)) ∞
      (fun p : B => (⟨bmap p, A p⟩ :
        TotalSpace (Tensor0SModel 1 ℝ E) (fun x => Tensor0SSpace 1 I x))) p₀ := by
  exact contMDiffWithinAt_univ.mp
    (contMDiffWithinAt_covectorAlongMap_of_apply bmap univ p₀ (mem_univ _)
      hb.contMDiffWithinAt A (fun X => (hA X).contMDiffWithinAt))

/-- Actual rank-one covariant tensors along a smooth base map are jointly
smooth if all their scalar evaluations on smooth tangent fields are smooth. -/
theorem contMDiff_covectorAlongMap_of_apply
    (bmap : B → M) (hb : ContMDiff J I ∞ bmap)
    (A : ∀ p : B, Tensor0SSpace 1 I (bmap p))
    (hA : ∀ X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
      ContMDiff J 𝓘(ℝ, ℝ) ∞ (fun p => A p (fun _ => X (bmap p)))) :
    ContMDiff J (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E)) ∞
      (fun p : B => (⟨bmap p, A p⟩ :
        TotalSpace (Tensor0SModel 1 ℝ E) (fun x => Tensor0SSpace 1 I x))) := by
  intro p₀
  exact contMDiffAt_covectorAlongMap_of_apply bmap p₀ hb.contMDiffAt A
    (fun X => (hA X).contMDiffAt)

end RicciFlow.Geometry.Bundle
