/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularChartBarrier
import RicciFlow.Geometry.Flow.RicciFlow.LocalHeatCutoffLocal

/-!
# Discharge of the chart heat barrier (label K)

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, proof of
Lemma 9.19; blueprint bp919, checkpoint CP2, stage 2 (gap G1).

`Bamler.MetricFlow.ChartHeatBarrierExists` is the localized form of Bamler I
(arXiv:2008.07093v3) Lemma 9.13 (`Lem_subsolution`, actual Ricci flows, Codex correction
C9limited) that Claim 9.19.1 assumes. It is proved here, with the template's constants
`c₀ = localHeatCutoffNormalizedOuterRadius (α / 2) K` and
`c₁ = localHeatCutoffNormalizedCoreRadius n (α / 2) K`, from the localized barrier chain
`RicciFlow.Geometry.LocalBarrier.exists_local_heat_cutoff_half_of_isCompact`. That chain removes
`[CompactSpace M]` and `[PreconnectedSpace M]` from Bamler I's barrier: compactness enters only
through the compact closure of the terminal ball, connectedness not at all, and completeness is
replaced by an auxiliary complete metric agreeing with the flow near that ball. It also allows
every slab of duration at most `r²` (blueprint finding F1). The barrier of that chain is the
explicit `localHeatBarrier`, locally Lipschitz in every chart on the open slab (IC-44); this
chart-Lipschitz clause of the K-Prop (S-PAIR L3) is passed on to Claim 9.19.1, where it is the
added premise of the integration lead's pairing
`RegularChart.antitoneOn_integral_mul_of_locallyLipschitz` (IC-47).
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Parabolic (IsBarrierHeatSubsolutionOn
  IsViscosityHeatSubsolutionOn)
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Bamler.MetricFlow

universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- **The chart heat barrier holds** (discharge of label K, gap G1): Bamler I Lemma 9.13 on a
relatively compact terminal ball of a σ-compact Hausdorff manifold, for any slab of duration at
most `r²`, with constants depending only on `(n, α, K)`, including the chart-Lipschitz clause
on the open slab. -/
theorem chartHeatBarrierExists : ChartHeatBarrierExists.{u} := by
  intro n hn α K hα hK
  have hα2 : 0 < α / 2 := half_pos hα
  obtain ⟨hc₁, hcle, hc₀⟩ := localHeatCutoffNormalized_radii n hα2 hK
  refine ⟨_, _, hc₁, hcle, hc₀,
    RicciFlow.Geometry.LocalBarrier.localHeatCutoffNormalizedOuterRadius_half_lt hα hK,
    fun M _ _ _ _ _ D S hS a b r hr hab hdur hslab hreg hg O hcpt hRic => ?_⟩
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact hn⟩
  obtain ⟨-, -, -, -, h⟩ :=
    RicciFlow.Geometry.LocalBarrier.exists_local_heat_cutoff_half_of_isCompact S.base.metric hr
      hα hK hab hdur hg (metricPDE_Icc S hS hslab hreg) O hcpt
      (fun s hs y hy v => ricci_quadratic_form_le_of_norm_le S y v (hRic s hs y hy))
  rw [finrank_euclideanSpace_fin] at h
  exact h

end Bamler.MetricFlow

end
