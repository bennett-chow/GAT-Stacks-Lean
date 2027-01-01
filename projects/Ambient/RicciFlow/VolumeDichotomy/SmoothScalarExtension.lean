/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Topology.Manifold.ContMDiff.OpenSubtype
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # Jointly smooth extension by zero with uniform spatial support

Only the requested time neighborhood is controlled. Uniform compact spatial
support keeps the extension smooth across the comparison-domain boundary;
no compact support in the entire time direction is required.
-/
noncomputable section
open Set Filter Function DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Extension by zero in space, retaining the original time coordinate. -/
def spatialZeroExtension (U : TopologicalSpace.Opens M) (u : ℝ → M → ℝ) : ℝ → M → ℝ := by
  classical
  exact fun t x => if x ∈ U then u t x else 0

/-- Exact equality on the open comparison image, for every time. -/
theorem spatialZeroExtension_apply (U : TopologicalSpace.Opens M) (u : ℝ → M → ℝ)
    {x : M} (hx : x ∈ U) (t : ℝ) : spatialZeroExtension U u t x = u t x := by
  simp only [spatialZeroExtension, ite_eq_left hx]

/-- Uniform spatial support is preserved, including for time-dependent cutoffs. -/
theorem spatialZeroExtension_eq_zero
    (U : TopologicalSpace.Opens M) (u : ℝ → M → ℝ) {S : Set ℝ} {C : Set M}
    (hzero : ∀ t ∈ S, ∀ x ∈ U, x ∉ C → u t x = 0)
    {t : ℝ} (ht : t ∈ S) {x : M} (hx : x ∉ C) :
    spatialZeroExtension U u t x = 0 := by
  by_cases hU : x ∈ U
  · rw [spatialZeroExtension_apply U u hU]
    exact hzero t ht x hU hx
  · simp only [spatialZeroExtension, ite_eq_right hU]

/-- Actual joint smoothness across the comparison-domain boundary. The support
set is only required closed; the geometric application supplies a compact image. -/
theorem spatialZeroExtension_contMDiffOn
    (U : TopologicalSpace.Opens M) (u : ℝ → M → ℝ) {S : Set ℝ} {C : Set M}
    (hC : IsClosed C) (hCU : C ⊆ U)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (uncurry u) (S ×ˢ (U : Set M)))
    (hzero : ∀ t ∈ S, ∀ x ∈ U, x ∉ C → u t x = 0) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (uncurry (spatialZeroExtension U u)) (S ×ˢ univ) := by
  intro p hp
  by_cases hx : p.2 ∈ U
  · have hO : univ ×ˢ (U : Set M) ∈ 𝓝 p :=
      (isOpen_univ.prod U.isOpen).mem_nhds ⟨mem_univ _, hx⟩
    have hlocal : S ×ˢ (U : Set M) ∈ 𝓝[S ×ˢ (univ : Set M)] p := by
      have he : S ×ˢ (U : Set M) = (S ×ˢ (univ : Set M)) ∩ (univ ×ˢ (U : Set M)) := by
        ext z
        simp
      rw [he]
      exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hO)
    apply ((hu p ⟨hp.1, hx⟩).mono_of_mem_nhdsWithin hlocal).congr_of_eventuallyEq
    · filter_upwards [mem_nhdsWithin_of_mem_nhds hO] with z hz
      exact spatialZeroExtension_apply U u hz.2 z.1
    · exact spatialZeroExtension_apply U u hx p.1
  · have hxC : p.2 ∉ C := fun h => hx (hCU h)
    have hO : univ ×ˢ Cᶜ ∈ 𝓝 p :=
      (isOpen_univ.prod hC.isOpen_compl).mem_nhds ⟨mem_univ _, hxC⟩
    apply contMDiffWithinAt_const.congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hO] with z hz hzO
      exact spatialZeroExtension_eq_zero U u hzero hz.1 hzO.2
    · exact spatialZeroExtension_eq_zero U u hzero hp.1 hxC

/-- All ordinary time derivatives inside the image are exact because equality
holds at the fixed spatial point for every time. -/
theorem spatialZeroExtension_derivWithin
    (U : TopologicalSpace.Opens M) (u : ℝ → M → ℝ) {x : M} (hx : x ∈ U)
    (S : Set ℝ) (t : ℝ) :
    derivWithin (fun s => spatialZeroExtension U u s x) S t =
      derivWithin (fun s => u s x) S t := by
  congr 1
  funext s
  exact spatialZeroExtension_apply U u hx s

end RicciFlow.VolumeDichotomy
