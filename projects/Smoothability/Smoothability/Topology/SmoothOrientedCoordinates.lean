/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.OrientedCoordinates
public import Smoothability.Topology.EuclideanSmoothNeighborhood
public import Smoothability.Topology.OpenEmbeddingOrientation

/-! # Smooth full coordinate parametrizations with prescribed local orientation -/

public section
noncomputable section

open Set Topology DifferentialGeometry.Topology
open scoped Manifold ContDiff

namespace Smoothability

variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] [T1Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Full smooth coordinates and a smooth local inverse can be chosen at any point
so that the original local homology map sends the specified model generator to
the specified manifold generator. -/
theorem exists_smooth_coordinates_matching_local_generator
    (hE : Module.finrank ℝ E = 4) (p : M)
    (c : integralRelativeHomology 4 ({0}ᶜ : Set E))
    (hc : Function.Bijective (fun k : ℤ => k • c))
    (a : integralRelativeHomology 4 ({p}ᶜ : Set M))
    (ha : Function.Bijective (fun k : ℤ => k • a)) :
    ∃ (f : C(E, M)) (hf : IsOpenEmbedding f) (h0 : f 0 = p),
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f ∧
      ∃ q : M → E, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ q (range f) ∧
        (∀ x, q (f x) = x) ∧
        integralRelativeHomologyMap 4 f
          (show MapsTo f ({0}ᶜ : Set E) ({p}ᶜ : Set M) from
            fun _ hx h => hx (hf.injective (h.trans h0.symm))) c = a := by
  obtain ⟨φ, hφ, hφ0, hφs, hφi⟩ := exists_smooth_euclidean_parametrization_at (E := E) p
  let f : C(E, M) := ⟨φ, (φ.isOpenEmbedding hφ).continuous⟩
  have hf : IsOpenEmbedding f := φ.isOpenEmbedding hφ
  change f 0 = p at hφ0
  subst p
  obtain ⟨e, he⟩ := exists_linearIsometry_matching_local_generator hE f hf c hc a ha
  let g := f.comp (ContinuousMap.ofClass e)
  have hg : IsOpenEmbedding g := hf.comp e.toHomeomorph.isOpenEmbedding
  have hg0 : g 0 = f 0 := by
    simp only [g, ContinuousMap.comp_apply, ContinuousMap.coe_ofClass, map_zero]
  refine ⟨g, hg, hg0, hφs.comp e.contDiff.contMDiff, e.symm ∘ φ.symm, ?_, ?_, he⟩
  · exact e.symm.contDiff.contMDiff.comp_contMDiffOn (hφi.mono fun _ hx => by
      obtain ⟨x, rfl⟩ := hx
      exact φ.map_source (by simp only [hφ, mem_univ]))
  · intro x
    change e.symm (φ.symm (φ (e x))) = x
    rw [φ.left_inv (by simp only [hφ, mem_univ]), e.symm_apply_apply]

/-- A prescribed model point, including a unit point on a gluing neck, can be used
in place of the origin while retaining a smooth inverse and the actual local
homology comparison. The puncture center is allowed to change. -/
theorem exists_smooth_coordinates_matching_local_generator_at
    (hE : Module.finrank ℝ E = 4) (v : E) (p : M)
    (c : integralRelativeHomology 4 ({v}ᶜ : Set E))
    (hc : Function.Bijective (fun k : ℤ => k • c))
    (a : integralRelativeHomology 4 ({p}ᶜ : Set M))
    (ha : Function.Bijective (fun k : ℤ => k • a)) :
    ∃ (f : C(E, M)) (hf : IsOpenEmbedding f) (hv : f v = p),
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f ∧
      ∃ q : M → E, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ q (range f) ∧
        (∀ x, q (f x) = x) ∧
        integralRelativeHomologyMap 4 f
          (show MapsTo f ({v}ᶜ : Set E) ({p}ᶜ : Set M) from
            fun _ hx h => hx (hf.injective (h.trans hv.symm))) c = a := by
  let t : C(E, E) := ContinuousMap.ofClass (Homeomorph.subRight v)
  have ht : IsOpenEmbedding t := (Homeomorph.subRight v).isOpenEmbedding
  have ht0 : t v = 0 := sub_self v
  have htm : MapsTo t ({v}ᶜ : Set E) ({0}ᶜ : Set E) := by
    intro x hx h
    exact hx (ht.injective (h.trans ht0.symm))
  let c0 := integralRelativeHomologyMap 4 t htm c
  have htb : Function.Bijective (integralRelativeHomologyMap 4 t htm) := by
    exact integralLocalHomologyMap_bijective_of_openEmbedding_at 4 t ht v 0 ht0
  have hc0 : Function.Bijective (fun k : ℤ => k • c0) := by
    simpa only [Function.comp_def, map_zsmul] using htb.comp hc
  obtain ⟨f, hf, h0, hs, q, hq, hqf, hmap⟩ :=
    exists_smooth_coordinates_matching_local_generator hE p c0 hc0 a ha
  have hfv : (f.comp t) v = p := by rw [ContinuousMap.comp_apply, ht0, h0]
  refine ⟨f.comp t, hf.comp ht, hfv, ?_, (fun y => q y + v), ?_, ?_, ?_⟩
  · exact hs.comp ((contDiff_id.sub contDiff_const).contMDiff)
  · exact (hq.mono fun _ hx => by
      obtain ⟨x, rfl⟩ := hx
      exact mem_range_self (t x)).add contMDiffOn_const
  · intro x
    change q (f (x - v)) + v = x
    rw [hqf, sub_add_cancel]
  · rw [integralRelativeHomologyMap_comp 4 t f htm, LinearMap.comp_apply]
    exact hmap

/-- Smooth coordinates with a prescribed pullback of an actual absolute class.
The inverse is smooth on the full coordinate image. -/
theorem exists_smooth_coordinates_with_localHomologyPullback
    (hE : Module.finrank ℝ E = 4) (v : E) (p : M)
    (c : integralRelativeHomology 4 ({v}ᶜ : Set E))
    (hc : Function.Bijective (fun k : ℤ => k • c))
    (u : integralSingularHomology 4 M)
    (hu : Function.Bijective (fun k : ℤ =>
      k • integralAbsoluteToRelative 4 ({p}ᶜ : Set M) u)) :
    ∃ (f : C(E, M)) (hf : IsOpenEmbedding f), f v = p ∧
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f ∧
      ∃ q : M → E, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ q (range f) ∧
        (∀ x, q (f x) = x) ∧ TopOrientation.localHomologyPullback 4 f hf u v = c := by
  obtain ⟨f, hf, hv, hs, q, hq, hqi, hmap⟩ :=
    exists_smooth_coordinates_matching_local_generator_at hE v p c hc
      (integralAbsoluteToRelative 4 ({p}ᶜ : Set M) u) hu
  exact ⟨f, hf, hv, hs, q, hq, hqi,
    (TopOrientation.localHomologyPullback_eq_iff_at 4 f hf u v p hv c).mpr hmap⟩

end Smoothability
