/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of regular parameters with holomorphic charts.
-/
import MovingGram
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # Full-rank injective holomorphic parameters give a chart

The complex inverse function theorem gives openness at every point of
the parameter domain. Injectivity then gives a single inverse on its
image. In particular, we need not shrink the support of a test form.
-/

noncomputable section
open Set Filter Manifold
open scoped Manifold ContDiff Topology

namespace MMPCheck

open private moving_real_derivative from MovingGram

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace V] [ChartedSpace E V]

local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)

private theorem parameter_derivative (ψ : E → V) (z : E)
    (h : ContMDiffAt IC IC ∞ ψ z) (hi : Function.Injective (mfderiv II II ψ z)) :
    ∃ A : E ≃L[ℂ] E, HasFDerivAt (chartAt E (ψ z) ∘ ψ) A.toContinuousLinearMap z ∧
      ContDiffAt ℂ ∞ (chartAt E (ψ z) ∘ ψ) z := by
  have hm := h.mdifferentiableAt (by simp)
  let L : E →L[ℂ] E := mfderiv IC IC ψ z
  have hj : Function.Injective (mfderiv II II ψ z : E →L[ℝ] E) := hi
  rw [moving_real_derivative ψ z hm] at hj
  let A := (L.toLinearMap.linearEquivOfInjective hj rfl).toContinuousLinearEquiv
  have hd : HasFDerivWithinAt (chartAt E (ψ z) ∘ ψ) L (Set.range IC) z :=
    hm.hasMFDerivAt.2
  exact ⟨A, hd.hasFDerivAt (by simp), (contMDiffAt_iff_target.mp h).2.contDiffAt⟩

variable [IsManifold 𝓘(ℂ, E) ∞ V]

/-- An admissible parametrization is the inverse of a single chart of
the maximal complex atlas, with the prescribed parameter domain. -/
theorem regular_parameters {D : Set E} {ψ : E → V} (ho : IsOpen D) (hi : InjOn ψ D)
    (hψ : ∀ z ∈ D, ContMDiffAt IC IC ∞ ψ z ∧ Function.Injective (mfderiv II II ψ z)) :
    ∃ c : OpenPartialHomeomorph V E, c ∈ IsManifold.maximalAtlas IC ∞ V ∧
      c.target = D ∧ ⇑c.symm = ψ := by
  let : CompleteSpace E := FiniteDimensional.complete ℂ E
  have hc : ContMDiffOn IC IC ∞ ψ D := fun z hz => (hψ z hz).1.contMDiffWithinAt
  have hopen : IsOpenMap (D.domRestrict ψ) := by
    apply IsOpenMap.of_nhds_le
    intro x
    change 𝓝 (ψ x.1) ≤ Filter.map (ψ ∘ Subtype.val) (𝓝 x)
    rw [← Filter.map_map, ho.isOpenEmbedding_subtypeVal.map_nhds_eq]
    let z := x.1
    let b := chartAt E (ψ z)
    have hb : ψ z ∈ b.source := mem_chart_source E (ψ z)
    obtain ⟨h, hj⟩ := hψ z x.2
    obtain ⟨A, hA, hs⟩ := parameter_derivative ψ z h hj
    have ht : Filter.map (b ∘ ψ) (𝓝 z) = 𝓝 (b (ψ z)) :=
      (hs.hasStrictFDerivAt' hA (by simp)).map_nhds_eq_of_equiv
    have he : b.symm ∘ (b ∘ ψ) =ᶠ[𝓝 z] ψ :=
      h.continuousAt.eventually (b.eventually_left_inverse hb)
    exact (calc
      Filter.map ψ (𝓝 z) = Filter.map (b.symm ∘ (b ∘ ψ)) (𝓝 z) := (map_congr he).symm
      _ = Filter.map b.symm (𝓝 (b (ψ z))) := by rw [← Filter.map_map, ht]
      _ = 𝓝 (ψ z) := b.symm_map_nhds_eq hb).ge
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict (hi.toPartialEquiv ψ D)
    hc.continuousOn hopen ho
  refine ⟨e.symm, e.symm.mem_maximalAtlas_of_contMDiffOn ?_ hc, rfl, rfl⟩
  intro y hy
  change y ∈ ψ '' D at hy
  obtain ⟨z, hz, rfl⟩ := hy
  let b := e.trans (chartAt E (ψ z))
  have hb : z ∈ b.source := ⟨hz, mem_chart_source E (ψ z)⟩
  obtain ⟨A, hA, hs⟩ := parameter_derivative ψ z (hψ z hz).1 (hψ z hz).2
  have hinv : ContDiffAt ℂ ∞ b.symm (b z) := by
    apply b.contDiffAt_symm (f₀' := A) (b.map_source hb)
    · rw [b.left_inv hb]
      exact hA
    · rw [b.left_inv hb]
      exact hs
  apply ContMDiffAt.contMDiffWithinAt
  exact contMDiffAt_iff_source.mpr hinv.contMDiffAt.contMDiffWithinAt

end MMPCheck
end
