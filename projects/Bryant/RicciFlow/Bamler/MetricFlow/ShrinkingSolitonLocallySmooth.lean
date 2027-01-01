/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.EvolvingLocallySmooth
import RicciFlow.Bamler.MetricFlow.ShrinkingSolitonPotential

/-!
# The soliton flow of Example 3.44 extends smoothly across compact slabs

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Example 3.44
(p. 1158). Let `(M, g, f)` be a compact gradient shrinking soliton and
`g_t = |t| Φ_{-log|t|}^* g`, `t < 0`, its Ricci flow (`shrinkerFlow`).

The compact evolving heat-kernel theorem assumes the local smooth extension hypothesis
`RicciFlow.Analysis.Heat.Evolving.MetricFamilyLocallySmoothOn g a b`. Near every point of
`[a, b] × M`, the metric must agree on the slab with a jointly smooth local section of the
bundle of bilinear forms. Closed-slab smoothness `MetricFamilySmoothOn` alone does not give
this, since it asks only for continuity at the endpoint times. This file proves the hypothesis
for the soliton flow on every slab of `(-∞, 0)`. The soliton flow is defined on the whole open
interval `(-∞, 0)`, so this is an instance of the generic results of
`RicciFlow.Analysis.Heat.EvolvingLocallySmooth` for families on open time sets.

- `contMDiffOn_shrinkerFlow_inner`: the metric tensor `(t, x) ↦ g_t(x)` of the soliton flow is
  jointly smooth on the open set `(-∞, 0) × M`. This is the generic
  `contMDiffOn_of_forall_metricFamilySmoothOn` applied to the closed-slab smoothness
  `metricFamilySmoothOn_shrinkerFlow` on every slab of `(-∞, 0)`.
- `metricFamilyLocallySmoothOn_shrinkerFlow`: **local smooth extendibility.** For `d < 0`, the
  soliton flow is locally smoothly extendible on `[c, d]`
  (`MetricFamilyLocallySmoothOn.of_contMDiffOn`). The extension is the flow itself, on the open
  neighbourhood `(-∞, 0) × M` of the slab. No order hypothesis `c ≤ d` is needed: for `d < c`
  the slab is empty.
- `shrinkerFlow_exists_isMetricSoliton_of_heatKernels`: journal Example 3.44 with the explicit
  potential, conditional only on heat-kernel existence for locally smoothly extendible
  families, which is the form of the compact evolving heat-kernel theorem. It strengthens
  `shrinkerFlow_exists_isMetricSoliton_of_slabs`, which has the same conclusion.
-/

open Bundle Set Filter MeasureTheory
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry (gradientRicciSoliton)
open scoped Manifold ContDiff Topology

namespace Bamler.SmoothFlow

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]

section LocallySmooth

variable (g₀ : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
  (hsol : gradientRicciSoliton (I := I) g₀ f 1)

omit [NeZero (Module.finrank ℝ E)] in
/-- **Joint smoothness of the soliton flow.** The metric tensor `(t, x) ↦ g_t(x)` of
`g_t = |t| Φ_{-log|t|}^* g` is a smooth section of the bundle of bilinear forms on the open set
`(-∞, 0) × M`. It is smooth on every closed slab of `(-∞, 0)`
(`metricFamilySmoothOn_shrinkerFlow`), so `contMDiffOn_of_forall_metricFamilySmoothOn`
applies. -/
theorem contMDiffOn_shrinkerFlow_inner :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (shrinkerFlow g₀ f hsol p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Iio 0 ×ˢ (univ : Set M)) :=
  contMDiffOn_of_forall_metricFamilySmoothOn isOpen_Iio fun _ _ hcd hsub =>
    metricFamilySmoothOn_shrinkerFlow g₀ f hsol hcd.le (hsub ⟨hcd.le, le_rfl⟩)

omit [NeZero (Module.finrank ℝ E)] in
/-- **The soliton flow is locally smoothly extendible on every slab `[c, d] ⊂ (-∞, 0)`**, the
metric hypothesis of the compact evolving heat-kernel theorem. The extension is the flow itself,
which is jointly smooth on the open neighbourhood `(-∞, 0) × M` of the slab
(`contMDiffOn_shrinkerFlow_inner`, `MetricFamilyLocallySmoothOn.of_contMDiffOn`). For `d < c`
the slab is empty and the claim is vacuous, so no order hypothesis is needed. -/
theorem metricFamilyLocallySmoothOn_shrinkerFlow {c d : ℝ} (hd : d < 0) :
    MetricFamilyLocallySmoothOn (shrinkerFlow g₀ f hsol) c d :=
  .of_contMDiffOn (contMDiffOn_shrinkerFlow_inner g₀ f hsol)
    ((isOpen_Iio.prod isOpen_univ).mem_nhdsSet.2 fun _ hp => ⟨hp.1.2.trans_lt hd, trivial⟩)

end LocallySmooth

attribute [local instance] borelOf

section Potential

variable {g₀ : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
  {hsol : gradientRicciSoliton (I := I) g₀ f 1}

/-- **Journal Example 3.44 with the explicit potential, from heat-kernel existence for locally
smoothly extendible families.** Let `(M, g, f)` be a compact gradient shrinking soliton
normalized by `∫ (4π)^{-n/2} e^{-f} dg = 1`, and `g_t = |t| φ_t^* g`, `t < 0`, its Ricci flow.
Assume that on each slab `[c, d] ⊂ (-∞, 0)`, `c < d`, on which `g_t` is locally smoothly
extendible, it has a heat kernel (`CompactEvolvingHeatKernelConclusion`). This is what the
compact evolving heat-kernel theorem provides. The local smooth extendibility itself is proved
(`metricFamilyLocallySmoothOn_shrinkerFlow`). Then one kernel `K` satisfies the contract on all
slabs, and on the resulting metric flow `dμ_t = (4π|t|)^{-n/2} e^{-f_t} dg_t` is a soliton
potential, the only conjugate heat flow invariant under the `ψ_λ`.

This strengthens `shrinkerFlow_exists_isMetricSoliton_of_slabs`, which has the same conclusion
and assumes a heat kernel on every slab. Here `hex` asks for one only where `g_t` is locally
smoothly extendible; by `metricFamilyLocallySmoothOn_shrinkerFlow` that is every slab, so the
two hypotheses are equivalent. It is the form that the compact evolving heat-kernel theorem
`exists_unique_evolving_heat_kernel` discharges directly:
```
shrinkerFlow_exists_isMetricSoliton_of_heatKernels hnorm
  (fun c d hcd _ hloc => exists_unique_evolving_heat_kernel c d hcd _ hloc)
```
-/
theorem shrinkerFlow_exists_isMetricSoliton_of_heatKernels
    (hnorm : ∫ x, (4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-f x)
      ∂riemannianVolumeMeasure I M g₀ = 1)
    (hex : ∀ c d : ℝ, c < d → d < 0 →
      MetricFamilyLocallySmoothOn (shrinkerFlow g₀ f hsol) c d →
        CompactEvolvingHeatKernelConclusion (shrinkerFlow g₀ f hsol) c d) :
    ∃ (K : KernelFunction M) (hK : ∀ s ∈ Iio (0 : ℝ), ∀ t ∈ Iio (0 : ℝ), s < t →
        IsEvolvingHeatKernel (shrinkerFlow g₀ f hsol) s t K),
      MetricFlow.IsMetricSoliton (shrinkerMetricFlow hK) (shrinkerPotential hK hnorm) ∧
        (shrinkerSelfSimilarMaps hK).IsInvariant (shrinkerPotential hK hnorm) ∧
        ∀ ν : (shrinkerMetricFlow hK).ConjugateHeatFlow,
          (shrinkerSelfSimilarMaps hK).IsInvariant ν → ν = shrinkerPotential hK hnorm :=
  shrinkerFlow_exists_isMetricSoliton_of_slabs hnorm fun c _ d hd hcd =>
    hex c d hcd hd (metricFamilyLocallySmoothOn_shrinkerFlow g₀ f hsol hd)

end Potential

end Bamler.SmoothFlow
