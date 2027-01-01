/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.RicciFlow

/-!
# Time shifts of smooth Ricci flows

A smooth Ricci flow `(g_t)_{t ∈ J}` (`RicciFlow.Geometry.IsRicciFlowOn`) shifted in time,
`s ↦ g (τ + s)`, is a smooth Ricci flow on the shifted time set `(τ + ·)⁻¹' J`. This is the
repository's form of DifferentialGeometry's `isSolutionOn_timeShift` (for `IsSolutionOn`). It is
used in the proof of Bamler's Theorem 9.24 (*Compactness theory of the space of super Ricci
flows*, TeX l.6240), where the flows of the flow-box charts at the base times `t_i` are read in
the time `s = t - t_i` relative to the base time before Hamilton's compactness theorem is applied
(lane B1R, planned by scout S-924B).

## Main results

- `MetricFamilyLocallySmoothOn.comp_const_add`: local smooth extendibility across a slab passes to
  the time-shifted family.
- `IsRicciFlowOn.comp_const_add`: the time shift of a smooth Ricci flow.
-/

open Set Filter Bundle
open DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Heat.Evolving

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Local smooth extendibility under a time shift**: if `g` is locally smoothly extendible
across the slab `[τ + c, τ + d]`, then `s ↦ g (τ + s)` is across `[c, d]`; the local extensions
are composed with the smooth map `(s, x) ↦ (τ + s, x)`.
Used for Theorem 9.24, TeX l.6240 (risk R1 of S-924B). -/
theorem MetricFamilyLocallySmoothOn.comp_const_add {g : ℝ → SmoothRiemannianMetric I M}
    {τ c d : ℝ} (h : MetricFamilyLocallySmoothOn g (τ + c) (τ + d)) :
    MetricFamilyLocallySmoothOn (fun s => g (τ + s)) c d := by
  intro p hp
  set T : ℝ × M → ℝ × M := fun z => (τ + z.1, z.2) with hTdef
  have hT : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ T :=
    (contMDiff_const.add contMDiff_fst).prodMk contMDiff_snd
  have hTp : T p ∈ Icc (τ + c) (τ + d) ×ˢ (univ : Set M) :=
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, mem_univ _⟩
  obtain ⟨U, hU, l, hl, heq⟩ := h (T p) hTp
  refine ⟨T ⁻¹' U, hT.continuous.continuousAt.preimage_mem_nhds hU, fun z => l (T z),
    hl.comp hT.contMDiffOn fun z hz => hz, fun z hz hzS => heq (T z) hz ?_⟩
  exact ⟨⟨by linarith [hzS.1.1], by linarith [hzS.1.2]⟩, mem_univ _⟩

end RicciFlow.Analysis.Heat.Evolving

namespace RicciFlow.Geometry

open RicciFlow.Analysis.Heat.Evolving

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]

/-- **The time shift of a smooth Ricci flow**: if `(g_t)_{t ∈ J}` is a smooth Ricci flow, then
`(g_{τ + s})_{s}` is a smooth Ricci flow on `(τ + ·)⁻¹' J`. The local smooth extensions are
shifted (`MetricFamilyLocallySmoothOn.comp_const_add`), and the equation `∂_s g = -2 Ric` follows
from the chain rule for `s ↦ τ + s`. Used for Theorem 9.24, TeX l.6240 (risk R1 of S-924B). -/
theorem IsRicciFlowOn.comp_const_add {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (h : IsRicciFlowOn g J) (τ : ℝ) :
    IsRicciFlowOn (fun s => g (τ + s)) ((fun s => τ + s) ⁻¹' J) where
  locallySmooth c hc d hd hcd :=
    (h.locallySmooth (τ + c) hc (τ + d) hd (by linarith)).comp_const_add
  equation t ht x v w := by
    have hτ : HasDerivWithinAt (fun s => τ + s) 1 ((fun s => τ + s) ⁻¹' J) t :=
      ((hasDerivAt_id t).const_add τ).hasDerivWithinAt
    have h1 := (h.equation (τ + t) ht x v w).comp t hτ fun s hs => hs
    simpa only [Function.comp_def, mul_one] using h1

end RicciFlow.Geometry
