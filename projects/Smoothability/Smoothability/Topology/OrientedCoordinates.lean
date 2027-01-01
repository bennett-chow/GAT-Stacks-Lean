/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ReflectionHomology
public import Smoothability.Topology.LocalDegree
public import Smoothability.Topology.EuclideanNeighborhood

/-! # Correcting a coordinate parametrization to match actual local orientations -/

public section
noncomputable section

open Set Topology DifferentialGeometry.Topology

namespace Smoothability

variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] [T1Space M]

omit [T1Space M] in
/-- Orthogonal reparametrization preserves the original puncture center. -/
theorem mapsTo_reparametrizedChart (f : C(E, M)) (hf : IsOpenEmbedding f)
    (e : E ≃ₗᵢ[ℝ] E) :
    MapsTo (f.comp (ContinuousMap.ofClass e)) ({0}ᶜ : Set E) ({f 0}ᶜ : Set M) := by
  intro x hx h
  apply hx
  apply e.injective
  apply hf.injective
  simpa only [ContinuousMap.comp_apply, ContinuousMap.coe_ofClass, map_zero,
    Set.mem_singleton_iff] using h

/-- Any full open coordinate parametrization can be precomposed with an orthogonal
linear equivalence so that its original local homology map carries one specified
generator to the other. This changes neither its image nor its center. -/
theorem exists_linearIsometry_matching_local_generator
    (hE : Module.finrank ℝ E = 4) (f : C(E, M)) (hf : IsOpenEmbedding f)
    (c : integralRelativeHomology 4 ({0}ᶜ : Set E))
    (hc : Function.Bijective (fun k : ℤ => k • c))
    (a : integralRelativeHomology 4 ({f 0}ᶜ : Set M))
    (ha : Function.Bijective (fun k : ℤ => k • a)) :
    ∃ e : E ≃ₗᵢ[ℝ] E,
      integralRelativeHomologyMap 4 (f.comp (ContinuousMap.ofClass e))
        (mapsTo_reparametrizedChart f hf e) c = a := by
  let hm : MapsTo f ({0}ᶜ : Set E) ({f 0}ᶜ : Set M) := fun _ hx => hf.injective.ne hx
  let F := integralRelativeHomologyMap 4 f hm
  have hFc : Function.Bijective (fun k : ℤ => k • F c) := by
    have h := (integralLocalHomologyMap_bijective_of_openEmbedding 4 f hf 0).comp hc
    simpa only [Function.comp_def, map_zsmul] using h
  rcases AddCommGroup.eq_or_eq_neg_of_bijective_zsmul (F c) a hFc ha with h | h
  · refine ⟨LinearIsometryEquiv.refl ℝ E, ?_⟩
    simpa only [show f.comp (ContinuousMap.ofClass (LinearIsometryEquiv.refl ℝ E)) = f
      from rfl] using h.symm
  · let : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    refine ⟨(ℝ ∙ v)ᗮ.reflection, ?_⟩
    have hcomp := integralRelativeHomologyMap_comp 4 (hyperplaneReflectionMap v) f
      (mapsTo_hyperplaneReflection_compl_zero v) hm
    change integralRelativeHomologyMap 4 (f.comp (hyperplaneReflectionMap v)) _ c = a
    rw [hcomp, LinearMap.comp_apply, integralLocalHomologyMap_reflection hE hv, map_neg]
    exact h.symm

/-- At every point of a TOP four-manifold, full open coordinates can carry a
specified model local generator to any prescribed local generator at that point. -/
theorem exists_openEmbedding_matching_local_generator [ChartedSpace E M]
    (hE : Module.finrank ℝ E = 4) (p : M)
    (c : integralRelativeHomology 4 ({0}ᶜ : Set E))
    (hc : Function.Bijective (fun k : ℤ => k • c))
    (a : integralRelativeHomology 4 ({p}ᶜ : Set M))
    (ha : Function.Bijective (fun k : ℤ => k • a)) :
    ∃ (f : C(E, M)) (hf : IsOpenEmbedding f) (h0 : f 0 = p),
      integralRelativeHomologyMap 4 f
        (show MapsTo f ({0}ᶜ : Set E) ({p}ᶜ : Set M) from
          fun _ hx h => hx (hf.injective (h.trans h0.symm))) c = a := by
  obtain ⟨f, hf, hp⟩ := exists_openEmbedding_euclidean_at (E := E) p
  subst p
  obtain ⟨e, he⟩ := exists_linearIsometry_matching_local_generator hE f hf c hc a ha
  refine ⟨f.comp (ContinuousMap.ofClass e), hf.comp e.toHomeomorph.isOpenEmbedding, ?_, he⟩
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_ofClass, map_zero]

end Smoothability
