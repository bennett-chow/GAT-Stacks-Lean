/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.ConnectedSum.Construction
public import Smoothability.Topology.Smoothable
public import Smoothability.Topology.OpenGluingSmooth
public import Smoothability.Topology.PuncturedSmoothChart
public import Smoothability.Topology.EuclideanSmoothNeighborhood

/-! # Smoothness of the actual chosen connected sum -/

public section
noncomputable section

open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Smoothability.ChartConnectedSum

universe u
variable {E M N : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] [TopologicalSpace N] [T1Space M] [T1Space N]
  [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N]

/-- Smooth full coordinate parametrizations and their actual local inverses make
the chosen connected-sum atlas smooth. -/
theorem isManifold
    (f : C(E, M)) (hf : IsOpenEmbedding f) (g : C(E, N)) (hg : IsOpenEmbedding g)
    (hf' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f)
    (hg' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ g)
    (q : M → E) (hq : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ q (range f))
    (hqi : ∀ x, q (f x) = x)
    (r : N → E) (hr : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ r (range g))
    (hri : ∀ x, r (g x) = x) :
    IsManifold 𝓘(ℝ, E) ∞ (ChartConnectedSum f hf g hg) :=
  OpenGluing.isManifold _
    (contMDiff_inversionGluingHomeomorph f hf g hg hg' q hq hqi)
    (contMDiff_inversionGluingHomeomorph_symm f hf g hg hf' r hr hri)

/-- At any prescribed pair of points, smooth inputs supply coordinates for which
the actual chosen connected sum is a smooth manifold. -/
theorem exists_isManifold_at (p : M) (q : N) :
    ∃ (f : C(E, M)) (hf : IsOpenEmbedding f) (g : C(E, N)) (hg : IsOpenEmbedding g),
      f 0 = p ∧ g 0 = q ∧ IsManifold 𝓘(ℝ, E) ∞ (ChartConnectedSum f hf g hg) := by
  obtain ⟨φ, hφ, hφ0, hφs, hφi⟩ := exists_smooth_euclidean_parametrization_at (E := E) p
  obtain ⟨ψ, hψ, hψ0, hψs, hψi⟩ := exists_smooth_euclidean_parametrization_at (E := E) q
  let f : C(E, M) := ⟨φ, (φ.isOpenEmbedding hφ).continuous⟩
  let g : C(E, N) := ⟨ψ, (ψ.isOpenEmbedding hψ).continuous⟩
  refine ⟨f, φ.isOpenEmbedding hφ, g, ψ.isOpenEmbedding hψ, hφ0, hψ0, ?_⟩
  refine isManifold f (φ.isOpenEmbedding hφ) g (ψ.isOpenEmbedding hψ) hφs hψs
    φ.symm ?_ ?_ ψ.symm ?_ ?_
  · exact hφi.mono fun _ hx => by
      obtain ⟨x, rfl⟩ := hx
      exact φ.map_source (by simp only [hφ, mem_univ])
  · exact fun x => φ.left_inv (by simp only [hφ, mem_univ])
  · exact hψi.mono fun _ hx => by
      obtain ⟨x, rfl⟩ := hx
      exact ψ.map_source (by simp only [hψ, mem_univ])
  · exact fun x => ψ.left_inv (by simp only [hψ, mem_univ])

/-- A single smooth coordinate choice makes the double of a punctured manifold
smooth. The same coordinates are used on both pieces. -/
theorem exists_isManifold_double_at (p : M) :
    ∃ (f : C(E, M)) (hf : IsOpenEmbedding f),
      f 0 = p ∧ IsManifold 𝓘(ℝ, E) ∞ (ChartConnectedSum f hf f hf) := by
  obtain ⟨φ, hφ, hφ0, hφs, hφi⟩ := exists_smooth_euclidean_parametrization_at (E := E) p
  let f : C(E, M) := ⟨φ, (φ.isOpenEmbedding hφ).continuous⟩
  have hi : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ.symm (Set.range f) :=
    hφi.mono fun _ hx => by
      obtain ⟨x, rfl⟩ := hx
      exact φ.map_source (by simp only [hφ, mem_univ])
  have hl : ∀ x, φ.symm (f x) = x :=
    fun x => φ.left_inv (by simp only [hφ, mem_univ])
  exact ⟨f, φ.isOpenEmbedding hφ, hφ0,
    isManifold f (φ.isOpenEmbedding hφ) f (φ.isOpenEmbedding hφ) hφs hφs
      φ.symm hi hl φ.symm hi hl⟩

omit [ChartedSpace E M] [ChartedSpace E N]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] in
/-- Smoothability of the fixed input topologies supplies a smoothable actual
chosen sum at any prescribed pair of points. -/
theorem exists_smoothable_at (hM : Smoothable 𝓘(ℝ, E) M) (hN : Smoothable 𝓘(ℝ, E) N)
    (p : M) (q : N) :
    ∃ (f : C(E, M)) (hf : IsOpenEmbedding f) (g : C(E, N)) (hg : IsOpenEmbedding g),
      f 0 = p ∧ g 0 = q ∧ Smoothable 𝓘(ℝ, E) (ChartConnectedSum f hf g hg) := by
  obtain ⟨cM, sM⟩ := hM
  obtain ⟨cN, sN⟩ := hN
  let := cM
  let := cN
  let := sM
  let := sN
  obtain ⟨f, hf, g, hg, hp, hq, hs⟩ := exists_isManifold_at (E := E) p q
  let := hs
  exact ⟨f, hf, g, hg, hp, hq, smoothable_of_isManifold⟩

end Smoothability.ChartConnectedSum
