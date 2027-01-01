/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasIntrinsicRadius
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientFixedSubsequenceCharts
import RicciFlow.VolumeDichotomy.ClosedOriginalSliceRadiusLipschitz

/-! # One atlas radius with the physical distance bound on each prescribed patch -/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.SmoothKernel
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.PDE.RicciFlow RicciFlow.Geometry
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- The radius agrees with the original formula on all charts, and on every
precompact subpatch it obeys the unit spatial bound for that actual limiting
metric. The embeddings giving this bound also compare the distinguished masses
of all compact sets. One common function is selected before the chart or time. -/
theorem exists_original_atlas_radius_with_patch_distance_bound
    (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) (hσ : StrictMono σ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) :
    ∃ R : (P.originalOpenPairs none).flow.SpaceTime → ℝ≥0∞,
      (∀ j (p : (K j).lim.Carrier) t, R ((K j).lim.toSpaceTime (p,t)) =
        P.originalAncientChartRadius σ (K j) t p) ∧
      ∀ j t (ht : t ∈ interior (K j).lim.times) (W : Opens (K j).lim.Carrier) (p : W),
        let τ : (P.originalOpenPairs none).times := ⟨t, (K j).lim.times_subset (interior_subset ht)⟩
        let μ := ((P.originalOpenPairs none).conjugate.probability τ :
          Measure ((P.originalOpenPairs none).flow.Slice τ))
        ∃ (o : ℕ) (c : RegularSliceComparison ((K j).lim.metric t) p.val (fun i => P.metric i t)
            (P.sliceKernel t) (fun C => μ.real ((K j).lim.slice ⟨t, interior_subset ht⟩ '' C))),
          c.domain = W ∧ c.seq = (fun i => σ (i+o)) ∧
          (∀ i, ∃ hi : t ∈ ((K j).chart (i+o)).times, ∀ z : c.domain,
            c.embed i z = (((K j).chart (i+o)).slice ⟨t, hi⟩ ((K j).toCarrier (i+o) z.val)).val) ∧
          ∀ U : Opens c.domain, IsCompact (closure (U : Set c.domain)) → ∀ x y : U,
            R ((K j).lim.toSpaceTime (x.val.val, ⟨t, interior_subset ht⟩)) ≤
              R ((K j).lim.toSpaceTime (y.val.val, ⟨t, interior_subset ht⟩)) +
                riemannianEDistOf
                  ((((K j).lim.metric t).restrictOpen c.domain).restrictOpen U) x y := by
  obtain ⟨R, chart, _⟩ := P.exists_original_radius_on_ancient_atlas σ K
  refine ⟨R, chart, ?_⟩
  intro j t ht W p τ μ
  obtain ⟨o, comp⟩ := P.original_strict_past_comparisons_on_fixed_subsequence full hH σ hσ
    (fun _ : Unit => K j)
  obtain ⟨c, hW, seq, maps⟩ := comp id strictMono_id () t ht W p
  refine ⟨o, c, hW, seq, maps, ?_⟩
  intro U hU x y
  let rad (z : U) := limsup (fun i => curvatureRadius
    (toSolutionOn (P.metric (c.seq i)) (closedPoleSlab (P.depth (c.seq i)) h hh))
    (c.embed i z.val) t) atTop
  have identify (z : U) : P.originalAncientChartRadius σ (K j) t z.val.val = rad z := by
    rw [P.originalAncientChartRadius_eq_on_admitted_tail σ (K j) t z.val.val o
      (fun i => (maps i).choose)]
    apply congrArg (fun u : ℕ → ℝ≥0∞ => limsup u atTop)
    funext i
    let y := (((K j).chart (i+o)).slice ⟨t,(maps i).choose⟩ ((K j).toCarrier (i+o) z.val.val)).val
    change _ = curvatureRadius (toSolutionOn (P.metric (c.seq i))
      (closedPoleSlab (P.depth (c.seq i)) h hh)) (c.embed i z.val) t
    rw [(maps i).choose_spec z.val]
    exact congrArg (fun l => curvatureRadius (toSolutionOn (P.metric l)
      (closedPoleSlab (P.depth l) h hh)) y t) (congrFun seq i).symm
  rw [chart, chart, identify, identify]
  exact P.original_chart_radius_limsup_le_add_edist t c U hU x y

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
