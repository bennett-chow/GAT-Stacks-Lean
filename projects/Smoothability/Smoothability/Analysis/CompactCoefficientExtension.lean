/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Compact coefficient extension with original local germs retained -/
public section
noncomputable section
namespace Smoothability.CoefficientExtension
open Filter Function Set
open scoped Topology ContDiff Manifold NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A genuine smooth compact cutoff, identically one on a neighborhood of a
specified compact set and with topological support inside the given open set. -/
theorem exists_smooth_compact_cutoff {K Ω : Set E} (hK : IsCompact K) (hΩ : IsOpen Ω)
    (hKΩ : K ⊆ Ω) :
    ∃ η : E → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ Ω ∧
      (∀ᶠ x in 𝓝ˢ K, η x = 1) ∧ ∀ x, η x ∈ Icc 0 1 := by
  obtain ⟨L, hL, hKL, hLΩ⟩ := exists_compact_between hK hΩ hKΩ
  obtain ⟨η, hη1, hη0, hηrange⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, E) hK.isClosed hKL (n := ⊤)
  have hs : tsupport (η : E → ℝ) ⊆ L := by
    apply closure_minimal _ hL.isClosed
    intro x hx
    by_contra hn
    exact hx (hη0 x hn)
  refine ⟨η, contMDiff_iff_contDiff.mp η.contMDiff,
    hL.of_isClosed_subset (isClosed_tsupport η) hs, hs.trans hLΩ, hη1, hηrange⟩

/-- A single chosen cutoff will be shared by every coefficient in the family. -/
@[expose] def compactCutoff {K Ω : Set E} (hK : IsCompact K) (hΩ : IsOpen Ω)
    (hKΩ : K ⊆ Ω) : E → ℝ :=
  Classical.choose (exists_smooth_compact_cutoff hK hΩ hKΩ)

theorem compactCutoff_spec {K Ω : Set E} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) :
    ContDiff ℝ ∞ (compactCutoff hK hΩ hKΩ) ∧
      HasCompactSupport (compactCutoff hK hΩ hKΩ) ∧
      tsupport (compactCutoff hK hΩ hKΩ) ⊆ Ω ∧
      (∀ᶠ x in 𝓝ˢ K, compactCutoff hK hΩ hKΩ x = 1) ∧
      ∀ x, compactCutoff hK hΩ hKΩ x ∈ Icc 0 1 :=
  Classical.choose_spec (exists_smooth_compact_cutoff hK hΩ hKΩ)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The extension is the actual product of the chosen cutoff with the supplied
coefficient field, including its original total values outside the chart. -/
@[expose] def compactExtension {K Ω : Set E} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (f : E → F) (x : E) : F := compactCutoff hK hΩ hKΩ x • f x

/-- Global smoothness follows from local coefficient smoothness wherever the
cutoff can be nonzero, and the genuinely zero germ elsewhere. -/
theorem contDiff_compactExtension {K Ω : Set E} (hK : IsCompact K) (hΩ : IsOpen Ω)
    (hKΩ : K ⊆ Ω) {f : E → F} (hf : ContDiffOn ℝ ∞ f Ω) :
    ContDiff ℝ ∞ (compactExtension hK hΩ hKΩ f) := by
  obtain ⟨hη, _, hs, _, _⟩ := compactCutoff_spec hK hΩ hKΩ
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ tsupport (compactCutoff hK hΩ hKΩ)
  · exact hη.contDiffAt.smul (hf.contDiffAt (hΩ.mem_nhds (hs hx)))
  · apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
    have he := notMem_tsupport_iff_eventuallyEq.mp hx
    filter_upwards [he] with y hy
    simp only [compactExtension, hy, Pi.zero_apply, zero_smul]

theorem hasCompactSupport_compactExtension {K Ω : Set E} (hK : IsCompact K) (hΩ : IsOpen Ω)
    (hKΩ : K ⊆ Ω) (f : E → F) :
    HasCompactSupport (compactExtension hK hΩ hKΩ f) :=
  (compactCutoff_spec hK hΩ hKΩ).2.1.smul_right

theorem tsupport_compactExtension_subset {K Ω : Set E} (hK : IsCompact K) (hΩ : IsOpen Ω)
    (hKΩ : K ⊆ Ω) (f : E → F) :
    tsupport (compactExtension hK hΩ hKΩ f) ⊆ Ω :=
  (tsupport_smul_subset_left _ _).trans (compactCutoff_spec hK hΩ hKΩ).2.2.1

/-- One neighborhood of K gives equality with the original field. -/
theorem compactExtension_eventuallyEq {K Ω : Set E} (hK : IsCompact K) (hΩ : IsOpen Ω)
    (hKΩ : K ⊆ Ω) (f : E → F) :
    compactExtension hK hΩ hKΩ f =ᶠ[𝓝ˢ K] f := by
  filter_upwards [(compactCutoff_spec hK hΩ hKΩ).2.2.2.1] with x hx
  simp only [compactExtension, hx, one_smul]

/-- The full first derivative agrees on a neighborhood of K, not merely at
points of K. No differentiability premise is required for germ locality. -/
theorem fderiv_compactExtension_eventuallyEq {K Ω : Set E} (hK : IsCompact K) (hΩ : IsOpen Ω)
    (hKΩ : K ⊆ Ω) (f : E → F) :
    fderiv ℝ (compactExtension hK hΩ hKΩ f) =ᶠ[𝓝ˢ K] fderiv ℝ f := by
  filter_upwards [(compactExtension_eventuallyEq hK hΩ hKΩ f).eventually_nhdsSet] with x hx
  exact Filter.EventuallyEq.fderiv_eq hx

/-- A common neighborhood gives value and full derivative agreement for all
members of a family, regardless of the cardinality of the index type. -/
theorem compactExtension_family_eventuallyEq {κ : Type*}
    {K Ω : Set E} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (f : κ → E → F) :
    ∀ᶠ x in 𝓝ˢ K, ∀ i,
      compactExtension hK hΩ hKΩ (f i) x = f i x ∧
        fderiv ℝ (compactExtension hK hΩ hKΩ (f i)) x = fderiv ℝ (f i) x := by
  filter_upwards [(compactCutoff_spec hK hΩ hKΩ).2.2.2.1.eventually_nhdsSet] with x hx
  intro i
  have he : compactExtension hK hΩ hKΩ (f i) =ᶠ[𝓝 x] f i := by
    filter_upwards [hx] with y hy
    simp only [compactExtension, hy, one_smul]
  exact ⟨he.self_of_nhds, he.fderiv_eq⟩

end Smoothability.CoefficientExtension
