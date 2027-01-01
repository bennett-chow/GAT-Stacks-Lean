/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.Sigma
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-! # Smoothness for the original disjoint-union atlas -/

public section
noncomputable section

open Set Topology ChartedSpace
open scoped Manifold ContDiff

namespace Smoothability

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
  {ι : Type*} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)]

/-- Smooth compatibility of the existing componentwise sigma atlas. -/
instance sigma_isManifold [∀ i, IsManifold I n (M i)] : IsManifold I n (Σ i, M i) where
  compatible {e} e' he he' := by
    obtain (h | h) := isEmpty_or_nonempty H
    · exact ContDiffGroupoid.mem_of_source_eq_empty _ (eq_empty_of_isEmpty _)
    obtain ⟨i, f, hf, rfl⟩ := ChartedSpace.mem_atlas_sigma he
    obtain ⟨j, g, hg, rfl⟩ := ChartedSpace.mem_atlas_sigma he'
    by_cases hij : i = j
    · subst j
      rw [f.lift_openEmbedding_trans g IsOpenEmbedding.sigmaMk]
      exact (contDiffGroupoid n I).compatible hf hg
    · apply ContDiffGroupoid.mem_of_source_eq_empty
      ext x
      constructor
      · rintro ⟨_, y, _, hy⟩
        have hji : j = i := congrArg Sigma.fst hy
        exact (hij hji.symm).elim
      · exact fun hx => hx.elim

/-- Each original component inclusion is smooth. -/
theorem contMDiff_sigmaMk (i : ι) : ContMDiff I I n (Sigma.mk i : M i → Σ i, M i) := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨continuous_sigmaMk.continuousAt, ?_⟩
  apply contDiffWithinAt_id.congr_of_eventuallyEq
  · set C := chartAt H x with hC
    have hnhds : I.symm ⁻¹' C.target ∩ range I ∈ 𝓝[range I] (extChartAt I x) x := by
      rw [← I.image_eq (chartAt H x).target]
      exact (chartAt H x).extend_image_target_mem_nhds (mem_chart_source _ x)
    filter_upwards [hnhds] with y hy
    simp [extChartAt, ← hC, C.right_inv hy.1, I.right_inv hy.2]
  · simp [extChartAt]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

/-- A map out of a disjoint union is smooth precisely when each component is smooth. -/
theorem contMDiff_sigma_iff (f : (Σ i, M i) → N) :
    ContMDiff I J n f ↔ ∀ i, ContMDiff I J n (fun x : M i => f ⟨i, x⟩) := by
  constructor
  · intro hf i
    exact hf.comp (contMDiff_sigmaMk i)
  · intro hf p
    rcases p with ⟨i, x⟩
    rw [contMDiffAt_iff]
    refine ⟨(continuous_sigma fun i => (hf i).continuous).continuousAt, ?_⟩
    have h := (contMDiffAt_iff.mp (hf i x)).2
    simpa only [extChartAt, ChartedSpace.sigma_chartAt,
      OpenPartialHomeomorph.lift_openEmbedding_symm, Function.comp_def,
      OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
      OpenPartialHomeomorph.lift_openEmbedding_apply] using h

/-- For a constant family, continuity fixes the component locally; smoothness
of the second coordinate then gives smoothness into the disjoint union. -/
theorem contMDiffAt_sigma_of_snd {κ : Type*} {P : Type*}
    [TopologicalSpace P] [ChartedSpace H P] {f : N → Σ _ : κ, P} {x : N}
    (hf : ContinuousAt f x)
    (hs : ContMDiffAt J I n (fun y => (f y).2) x) : ContMDiffAt J I n f x := by
  have hc := (contMDiff_sigmaMk (I := I) (n := n) (M := fun _ : κ => P)
    (f x).1).contMDiffAt.comp x hs
  apply hc.congr_of_eventuallyEq
  have hne : ∀ᶠ y in 𝓝 x, f y ∈ range (Sigma.mk (β := fun _ : κ => P) (f x).1 : P → Σ _ : κ, P) :=
    hf (IsOpenEmbedding.sigmaMk.isOpen_range.mem_nhds ⟨(f x).2, rfl⟩)
  filter_upwards [hne] with y hy
  obtain ⟨z, hz⟩ := hy
  change f y = ⟨(f x).1, (f y).2⟩
  rw [← hz]

end Smoothability
