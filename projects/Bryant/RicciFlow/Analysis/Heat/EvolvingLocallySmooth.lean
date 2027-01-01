/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelContract
import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness

/-!
# Local smooth extendibility of a metric family and closed-slab smoothness

The kernel-existence target of the evolving heat-kernel program assumes the local smooth
extension hypothesis `RicciFlow.Analysis.Heat.Evolving.MetricFamilyLocallySmoothOn g a b`. Near
every point of `[a, b] × M`, the metric tensor agrees on the slab with a jointly smooth local
section of the bundle of bilinear forms. The evolving theorems of journal Theorem 3.36 assume
DifferentialGeometry's standard predicate
`MetricFamilySmoothOn (RealTimeInterval.closed a b hab) g`: smooth coefficients and frame
components at interior times, and continuity on the closed slab.

## From local smooth extendibility to closed-slab smoothness

- `MetricFamilyLocallySmoothOn.contMDiffOn`: local smooth extendibility gives joint smoothness of
  `(t, x) ↦ g_t(x)` within `[a, b] × M`.
- `MetricFamilyLocallySmoothOn.metricFamilySmoothOn`: **the bridge.** Local smooth extendibility
  implies `MetricFamilySmoothOn (RealTimeInterval.closed a b hab) g`. It goes through
  DifferentialGeometry's `metricFamilySmoothOn_of_contMDiffOn`.

Thus a consumer of the existence theorem needs only `MetricFamilyLocallySmoothOn` and can derive
the hypothesis of the evolving theorems. The converse fails: `MetricFamilySmoothOn` on the
closed slab gives only continuity at `t = a, b`, not a smooth extension past the endpoints.

## Smoothness on an open time set gives local smooth extendibility

The converse does hold for a family defined beyond the slab, which is how the hypothesis is
verified for flows on open time intervals.
- `contMDiffOn_of_forall_metricFamilySmoothOn`: if `g` is `MetricFamilySmoothOn` on every closed
  slab `[c, d] ⊆ J`, `c < d`, of an open set `J ⊆ ℝ`, then `(t, x) ↦ g_t(x)` is jointly smooth
  on `J × M`. Each `t ∈ J` lies in the open interior `(c, d) × M` of such a slab, on which
  DifferentialGeometry's `MetricFamilySmoothOn.metricCLMSection_contMDiffOn` applies.
- `MetricFamilyLocallySmoothOn.of_contMDiffOn`: joint smoothness on a neighbourhood of
  `[a, b] × M` gives `MetricFamilyLocallySmoothOn g a b`, with `g` itself as the extension.

Together: for `Icc a b ⊆ J` with `J` open, `MetricFamilyLocallySmoothOn.of_contMDiffOn
(contMDiffOn_of_forall_metricFamilySmoothOn hJ hg)` applied to the neighbourhood
`(hJ.prod isOpen_univ).mem_nhdsSet.2 (prod_mono hab subset_rfl)` proves
`MetricFamilyLocallySmoothOn g a b`.
-/

open Bundle Set Filter
open DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature (RealTimeInterval MetricFamilySmoothOn
  metricFamilySmoothOn_of_contMDiffOn)
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Heat.Evolving

section JointSmoothness

/- The Bamler I intake (the project notes) brings in Codex's module
`RicciFlow.Analysis.Heat.Evolving.KernelRegularity`, which declares this same theorem with the same
statement. The binders of this section are in the order of that declaration, so the two
elaborated statements coincide and Lean accepts the duplicate when both modules are imported.
The other declarations of this file keep their original binder order. -/
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Local smooth extendibility makes the metric tensor jointly smooth within the closed slab
`[a, b] × M`, as a section of the bundle of bilinear forms. -/
theorem MetricFamilyLocallySmoothOn.contMDiffOn
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc a b ×ˢ (univ : Set M)) := by
  intro p hp
  obtain ⟨U, hU, l, hl, hlg⟩ := hg p hp
  refine (hl.contMDiffAt hU).contMDiffWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [mem_nhdsWithin_of_mem_nhds hU, self_mem_nhdsWithin] with z hzU hz
    rw [hlg z hzU hz]
  · rw [hlg p (mem_of_mem_nhds hU) hp]

end JointSmoothness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ}

/-- **Bridge from local smooth extendibility to closed-slab smoothness.** A metric family that
extends smoothly near every point of `[a, b] × M` satisfies DifferentialGeometry's
`MetricFamilySmoothOn (RealTimeInterval.closed a b hab) g`, the smoothness hypothesis of the
evolving case of journal Theorem 3.36. -/
theorem MetricFamilyLocallySmoothOn.metricFamilySmoothOn
    (hg : MetricFamilyLocallySmoothOn g a b) (hab : a ≤ b) :
    MetricFamilySmoothOn (RealTimeInterval.closed a b hab) g :=
  metricFamilySmoothOn_of_contMDiffOn (RealTimeInterval.closed a b hab) g hg.contMDiffOn

omit [FiniteDimensional ℝ E] in
/-- **Local smooth extendibility from joint smoothness near the slab.** If the metric tensor
`(t, x) ↦ g_t(x)` is jointly smooth on a neighbourhood `U` of `[a, b] × M`, then `g` is locally
smoothly extendible on `[a, b]`; the local extension is `g` itself, on `U`. Any open set
containing `[a, b] × M` is such a neighbourhood (`IsOpen.mem_nhdsSet`). -/
theorem MetricFamilyLocallySmoothOn.of_contMDiffOn {U : Set (ℝ × M)}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) U)
    (hU : U ∈ 𝓝ˢ (Icc a b ×ˢ (univ : Set M))) :
    MetricFamilyLocallySmoothOn g a b :=
  fun p hp => ⟨U, mem_nhdsSet_iff_forall.1 hU p hp, fun z => (g z.1).inner z.2, hg,
    fun _ _ _ => rfl⟩

/-- **Joint smoothness on an open time set from closed-slab smoothness.** If `g` satisfies
`MetricFamilySmoothOn` on every closed slab `[c, d] ⊆ J`, `c < d`, of an open set `J ⊆ ℝ`, then
the metric tensor `(t, x) ↦ g_t(x)` is a smooth section of the bundle of bilinear forms on
`J × M`. Near `t ∈ J` it is smooth on the open interior `(c, d) × M` of a slab around `t`. -/
theorem contMDiffOn_of_forall_metricFamilySmoothOn {J : Set ℝ} (hJ : IsOpen J)
    (hg : ∀ c d : ℝ, ∀ hcd : c < d, Icc c d ⊆ J →
      MetricFamilySmoothOn (RealTimeInterval.closed c d hcd.le) g) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (J ×ˢ (univ : Set M)) := by
  intro p hp
  obtain ⟨c, d, -, hnhds, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds (hJ.mem_nhds hp.1)
  have ht : p.1 ∈ Ioo c d := Icc_mem_nhds_iff.1 hnhds
  have hslab := (hg c d (ht.1.trans ht.2) hsub).metricCLMSection_contMDiffOn
    (J := Ioo c d) subset_rfl
  exact (hslab.contMDiffAt
    ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ _⟩)).contMDiffWithinAt

end RicciFlow.Analysis.Heat.Evolving
