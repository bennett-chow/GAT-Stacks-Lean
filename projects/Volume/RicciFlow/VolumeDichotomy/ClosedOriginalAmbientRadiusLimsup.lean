/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalSmoothRadiusExtraction
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasAfterSelection
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientRadiusDimension

/-! # Positive original radius limsup in an arbitrary source model

Select one positive-radius subsequence of the original presentation. Its
physical comparison atlas gives the source dimension at the limiting point.
-/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation

private theorem positive_radius_subsequence {f : ℕ → ℝ≥0∞}
    (hf : 0 < limsup f atTop) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ l : ℝ, 0 < l ∧
      ∀ᶠ k in atTop, ENNReal.ofReal l ≤ f (κ k) := by
  obtain ⟨κ, hκ, hlim⟩ := (MapClusterPt.limsup (u := f) (f := atTop)).tendsto_subseq
  have hrad : 0 < liminf (fun k => f (κ k)) atTop := hlim.liminf_eq.symm ▸ hf
  obtain ⟨l, _, hl, hlf⟩ := ENNReal.lt_iff_exists_real_btwn.mp hrad
  exact ⟨κ, hκ, l, ENNReal.ofReal_pos.mp hl,
    (eventually_lt_of_lt_liminf hlf).mono fun _ hk => hk.le⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h B : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}

/-- Any point in the smooth locus of a selected original comparison has
exactly the source manifold dimension. The atlas may select further rows. -/
theorem original_localDimension_of_mem_selected_smooth_locus
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh B Q)
    (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (z : (P.originalOpenPairs none).flow.SpaceTime)
    (hz : z ∈ P.originalSelectedSmoothLocus full hH σ) :
    Q.flow.HasLocalDimension (P.originalOpenPoint none z) (Module.finrank ℝ E) := by
  obtain ⟨κ, _, ι, _, K, cover, _⟩ :=
    P.exists_original_atlas_covering_selected_locus full hH σ hσ
  obtain ⟨i, y, ht, he⟩ := cover z hz
  have hd := P.original_strict_past_chart_dimension (σ ∘ κ) (K i) (interior_subset ht) y
  have dim : (P.originalOpenPairs none).flow.HasLocalDimension z (Module.finrank ℝ E) :=
    ⟨(K i).lim, hd, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp ht),
      (y, ⟨_, interior_subset ht⟩), he⟩
  have times : (P.originalOpenPairs none).times = Iio h := P.originalOpenPairs_times full none
  have hopen : IsOpen (P.originalOpenPairs none).times := times.symm ▸ isOpen_Iio
  have hleft (s : (P.originalOpenPairs none).times) :
      IsLeftAccumulationTime (P.originalOpenPairs none).times s :=
    isLeftAccumulationTime_of_Ioo_subset (a := (s : ℝ)-1) (by linarith)
      (fun q hq => times.ge (hq.2.trans (times.le s.2)))
  exact (hasLocalDimension_restrict_iff (F := Q.flow)
    (inter_subset_right : Iio h ∩ Q.times ⊆ Q.times)
    ((P.original_strict_past_setting full hH).ordConnected_times none)
    (hopen.preimage continuous_subtype_val) hleft z (Module.finrank ℝ E)).mp dim

/-- A positive limsup of the literal original closed-row curvature radii
implies intrinsic regularity of the original source dimension. No eventual
same-time condition or prescribed original chart is assumed. -/
theorem original_localDimension_of_original_radius_limsup_pos
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh B Q)
    (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (hterminal : Q.HasSingletonSlice h)
    (X : ∀ o, (P.poleRows o).flow.SpaceTime)
    (hx : P.comparison.PointConvergesWithin
      (fun o => (X o).time) (fun o => (X o).point) ∅)
    (ht : ((X none).time : ℝ) < h)
    (hpos : 0 < limsup (fun k => curvatureRadius
      (toSolutionOn (P.metric k) (closedPoleSlab (P.depth k) h hh))
      (X (some k)).point.val (X (some k)).time) atTop) :
    Q.flow.HasLocalDimension (X none) (Module.finrank ℝ E) := by
  let radius : ℕ → ℝ≥0∞ := fun k => curvatureRadius
    (toSolutionOn (P.metric k) (closedPoleSlab (P.depth k) h hh))
    (X (some k)).point.val (X (some k)).time
  obtain ⟨κ, hκ, l, hlpos, lower⟩ := positive_radius_subsequence (f := radius) hpos
  obtain ⟨u, e₀, _, _⟩ :=
    P.exists_original_strict_past_admitted_points_identity X hx ht
  have hs := P.original_selected_smooth_of_positive_original_subsequence
    full hH hterminal (u none) X e₀.symm hx κ hκ hlpos lower
  have hd := P.original_localDimension_of_mem_selected_smooth_locus
    full hH κ hκ (u none) hs
  exact e₀ ▸ hd

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
