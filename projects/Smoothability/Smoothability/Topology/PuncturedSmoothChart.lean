/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.PuncturedChart
public import Smoothability.Topology.PuncturedManifold
public import Mathlib.Geometry.Euclidean.Inversion.Calculus

/-! # Smoothness of the punctured coordinate transition -/

public section
noncomputable section

open Set Topology TopologicalSpace EuclideanGeometry
open scoped Manifold ContDiff

namespace Smoothability

universe u
variable {E M : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] [T1Space M] [ChartedSpace E M]

/-- Euclidean inversion is smooth on the actual punctured model space. -/
theorem contMDiff_puncturedInversionHomeomorph :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (puncturedInversionHomeomorph (E := E)) := by
  apply (ContMDiff.subtypeVal_comp_iff (puncturedOpens (0 : E)) _).mp
  intro x
  change ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞
    (fun v : puncturedOpens (0 : E) => inversion (0 : E) 1 (v : E)) x
  apply (contMDiffAt_subtype_iff (U := puncturedOpens (0 : E))).mpr
  exact (contDiffAt_const.inversion contDiffAt_const contDiffAt_id x.property).contMDiffAt

/-- A smooth full coordinate map is smooth after restricting to punctured images. -/
theorem contMDiff_puncturedChartHomeomorph (f : C(E, M)) (hf : IsOpenEmbedding f)
    (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (puncturedChartHomeomorph f hf) := by
  apply (ContMDiff.subtypeVal_comp_iff (puncturedChartRange f hf) _).mp
  apply (ContMDiff.subtypeVal_comp_iff (puncturedOpens (f 0)) _).mp
  exact hs.comp (contMDiff_subtype_val (U := puncturedOpens (0 : E)))

/-- Smoothness of the inverse coordinate map persists on the punctured image. -/
theorem contMDiff_puncturedChartHomeomorph_symm (f : C(E, M)) (hf : IsOpenEmbedding f)
    (q : M → E) (hq : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ q (range f))
    (hqi : ∀ x, q (f x) = x) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (puncturedChartHomeomorph f hf).symm := by
  apply (ContMDiff.subtypeVal_comp_iff (puncturedOpens (0 : E)) _).mp
  have hc : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞
      (fun x : puncturedChartRange f hf => ((x : ↥({f 0}ᶜ : Set M)) : M)) :=
    (contMDiff_subtype_val (U := puncturedOpens (f 0))).comp contMDiff_subtype_val
  have hm (x : puncturedChartRange f hf) : ((x : ↥({f 0}ᶜ : Set M)) : M) ∈ range f := by
    obtain ⟨v, hv⟩ := x.property
    exact ⟨v, congrArg Subtype.val hv⟩
  have h := hq.comp_contMDiff hc hm
  apply h.congr
  intro x
  obtain ⟨v, rfl⟩ := (puncturedChartHomeomorph f hf).surjective x
  change ((puncturedChartHomeomorph f hf).symm (puncturedChartHomeomorph f hf v) : E) = q (f v)
  rw [Homeomorph.symm_apply_apply, hqi]

variable {N : Type u} [TopologicalSpace N] [T1Space N] [ChartedSpace E N]

/-- The actual connected-sum overlap transition is smooth for smooth coordinate
parametrizations with smooth inverse maps on their ranges. -/
theorem contMDiff_inversionGluingHomeomorph
    (f : C(E, M)) (hf : IsOpenEmbedding f) (g : C(E, N)) (hg : IsOpenEmbedding g)
    (hg' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ g)
    (q : M → E) (hq : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ q (range f))
    (hqi : ∀ x, q (f x) = x) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (inversionGluingHomeomorph f hf g hg) := by
  exact (contMDiff_puncturedChartHomeomorph g hg hg').comp
    (contMDiff_puncturedInversionHomeomorph.comp
      (contMDiff_puncturedChartHomeomorph_symm f hf q hq hqi))

/-- The inverse transition is smooth under the corresponding inverse-chart hypothesis. -/
theorem contMDiff_inversionGluingHomeomorph_symm
    (f : C(E, M)) (hf : IsOpenEmbedding f) (g : C(E, N)) (hg : IsOpenEmbedding g)
    (hf' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f)
    (q : N → E) (hq : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ q (range g))
    (hqi : ∀ x, q (g x) = x) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (inversionGluingHomeomorph f hf g hg).symm := by
  exact (contMDiff_puncturedChartHomeomorph f hf hf').comp
    (contMDiff_puncturedInversionHomeomorph.comp
      (contMDiff_puncturedChartHomeomorph_symm g hg q hq hqi))

end Smoothability
