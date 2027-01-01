/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupRadiusAtlas
import RicciFlow.Bamler.Regularity.CurvatureRadiusSpatial
import RicciFlow.Bamler.MetricFlow.ConvergenceChartSubseq

/-! # Local lower bounds for the original curvature radius on retained metric slices -/

noncomputable section
open Set Filter Function MeasureTheory Bamler Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler.MetricFlow Bamler.MetricFlow.Correspondence Bamler.MetricFlow.SmoothConvergence
open Bamler.MetricFlowPair Bamler.SmoothFlow RicciFlow.Bamler.Structure RicciFlow.Bamler.Volume
open RicciFlow.Bamler.Regularity
open Metric
open scoped Topology NNReal ENNReal ContDiff Manifold
universe u
namespace BryantBlueprint.FirstBlowupSlab
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)}
  {l : ℕ → ℝ≥0} [∀ n, NeZero (l n)] {a b : ℝ} {B : FirstBlowupSlab S t p l a b}
  {F : MetricFlow.{u} (Ioc a b)} {ν : F.ConjugateHeatFlow}
local notation "Q" => ofConjugateHeatFlowSupport ν



/-- A positive limiting radius controls every original point in a fixed retained
ambient neighborhood. The center is realized by the actual chart and the radius
comparison uses the spatial Lipschitz inequality for the geometric curvature radius. -/
theorem neighborhood_radius_lower_of_chart
    {ρ : ℕ → ℕ} {U J : Set ℝ}
    {C : Correspondence (fun o => (B.nativePairs B.rescaled ν ρ o).flow) U}
    (K : ConvergenceChart (B.nativePairs B.rescaled ν ρ) C J)
    (hK : TimewiseTendsto K) (s : K.lim.times) (hs : (s : ℝ) < b)
    (y : K.lim.Carrier) {r₀ : ℝ≥0∞} {d : ℝ≥0} (hd : 0 < d) (hd' : (d : ℝ≥0∞) < r₀)
    (hlimit : ∀ xs : ∀ k, (B.nativePairs B.rescaled ν ρ (some k)).flow.SpaceTime,
      C.PointConvergesWithin (fun o => (extend (K.lim.toSpaceTime (y,s)) xs o).time)
        (fun o => (extend (K.lim.toSpaceTime (y,s)) xs o).point) J →
      Tendsto (fun k => curvatureRadius (B.solution (ρ k)) (xs k).point.val (xs k).time)
        atTop (𝓝 r₀))
    {ns : ℕ → ℕ} (hns : StrictMono ns)
    (htw : ConvergesWithinOnCompacts (fun o => B.nativePairs B.rescaled ν ρ (o.map ns))
      (C.reindex (Option.map ns)) (J ∪ {(s : ℝ)}))
    (hc : ∀ n, (s : ℝ) ∈ C.commonTimes (some (ns n)) none) :
    let r := (d : ℝ) / 4
    ∀ᶠ n in atTop, ∀ ξ,
      dist (C.embedding (some (ns n)) ⟨s,(hc n).1⟩ ξ)
        (C.embedding none ⟨s,(hc 0).2⟩ (K.lim.slice s y)) < r →
          ENNReal.ofReal r < curvatureRadius (B.solution (ρ (ns n))) ξ.val s := by
  classical
  let Ps := B.nativePairs B.rescaled ν ρ
  let xs : ∀ k, (Ps (some k)).flow.SpaceTime := fun k =>
    if h : (s : ℝ) ∈ (K.chart k).times then
      (K.chart k).toSpaceTime (K.toCarrier k y,⟨s,h⟩)
    else ⟨⟨s,K.lim.times_subset s.2⟩,Classical.choice ((Ps (some k)).nonempty_slice _)⟩
  have ht := (K.convergesIff_self y s xs).mpr (by
    refine ⟨fun _ => (y,(s : ℝ)),?_,tendsto_const_nhds⟩
    filter_upwards [K.eventually_embedding] with k hk
    exact ⟨hk.1 s.2,s.2,by simp only [xs,dite_eq_left (hk.1 s.2)]⟩)
  have hlim := hlimit xs ht
  have hd₀ : 0 < (d : ℝ) := by exact_mod_cast hd
  let r := (d : ℝ)/4
  have hr₀ : 0 < r := by dsimp [r]; positivity
  have he := (hlim.comp hns.tendsto_atTop).eventually (lt_mem_nhds hd')
  have hclose := hK ns hns s s.2 htw (fun tm h => by
    have hh : tm = b := h.unique B.greatest
    simpa only [hh] using hs) {y} isCompact_singleton r hr₀
  filter_upwards [he,hclose] with n hn hcn
  obtain ⟨htn,_,hnear⟩ := hcn y (mem_singleton _)
  let v := (K.chart (ns n)).slice ⟨s,htn⟩ (K.toCarrier (ns n) y)
  let j := C.embedding (some (ns n)) ⟨s,(hc n).1⟩
  let z₀ := C.embedding none ⟨s,(hc 0).2⟩ (K.lim.slice s y)
  have hv : (d : ℝ≥0∞) < curvatureRadius (B.solution (ρ (ns n))) v.val s := by
    have heq : xs (ns n) = (K.chart (ns n)).toSpaceTime
        (K.toCarrier (ns n) y,⟨s,htn⟩) := by simp only [xs,dite_eq_left htn]
    change (d : ℝ≥0∞) < curvatureRadius (B.solution (ρ (ns n)))
      (xs (ns n)).point.val (xs (ns n)).time at hn
    rw [heq] at hn
    exact hn
  have hc₀ : dist (j v) z₀ < r :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).mp (by
      simpa only [← edist_dist] using hnear)
  intro ξ hξ
  have hδ : dist (j v) (j ξ) ≤ 2*r := (dist_triangle _ z₀ _).trans (by
    rw [dist_comm z₀ (j ξ)]
    change dist (j ξ) z₀ < r at hξ
    linarith)
  have heδ : riemannianEDistOf (B.metric (ρ (ns n)) s) v.val ξ.val ≤
      ENNReal.ofReal (2*r) := by
    change edist v ξ ≤ _
    rw [← (C.isometry_embedding (some (ns n)) ⟨s,(hc n).1⟩).edist_eq,edist_dist]
    exact ENNReal.ofReal_le_ofReal hδ
  have hlip := curvatureRadius_le_add_riemannianEDistOf (B.solution (ρ (ns n))) v.val ξ.val s
  by_contra! hbad
  have hbd := hv.trans_le (hlip.trans (add_le_add hbad heδ))
  rw [← ENNReal.ofReal_add hr₀.le (by positivity)] at hbd
  have hdd : ENNReal.ofReal (r+2*r) ≤ (d : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by dsimp [r]; linarith)
  exact hbd.not_ge hdd

/-- A positive limiting radius controls every original point in a fixed retained
ambient neighborhood. The center is realized by the actual chart and the radius
comparison uses the spatial Lipschitz inequality for the geometric curvature radius. -/
theorem exists_neighborhood_radius_lower_of_chart
    {ρ : ℕ → ℕ} {U J : Set ℝ}
    {C : Correspondence (fun o => (B.nativePairs B.rescaled ν ρ o).flow) U}
    (K : ConvergenceChart (B.nativePairs B.rescaled ν ρ) C J)
    (hK : TimewiseTendsto K) (s : K.lim.times) (hs : (s : ℝ) < b)
    (y : K.lim.Carrier) {r₀ : ℝ≥0∞} (hr : 0 < r₀)
    (hlimit : ∀ xs : ∀ k, (B.nativePairs B.rescaled ν ρ (some k)).flow.SpaceTime,
      C.PointConvergesWithin (fun o => (extend (K.lim.toSpaceTime (y,s)) xs o).time)
        (fun o => (extend (K.lim.toSpaceTime (y,s)) xs o).point) J →
      Tendsto (fun k => curvatureRadius (B.solution (ρ k)) (xs k).point.val (xs k).time)
        atTop (𝓝 r₀))
    {ns : ℕ → ℕ} (hns : StrictMono ns)
    (htw : ConvergesWithinOnCompacts (fun o => B.nativePairs B.rescaled ν ρ (o.map ns))
      (C.reindex (Option.map ns)) (J ∪ {(s : ℝ)}))
    (hc : ∀ n, (s : ℝ) ∈ C.commonTimes (some (ns n)) none) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop, ∀ ξ,
      dist (C.embedding (some (ns n)) ⟨s,(hc n).1⟩ ξ)
        (C.embedding none ⟨s,(hc 0).2⟩ (K.lim.slice s y)) < r →
          ENNReal.ofReal r < curvatureRadius (B.solution (ρ (ns n))) ξ.val s := by
  obtain ⟨d,hd,hd'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr
  have hd₀ : 0 < (d : ℝ) := by exact_mod_cast hd
  exact ⟨d/4,div_pos hd₀ (by norm_num),neighborhood_radius_lower_of_chart K hK s hs y
    (by exact_mod_cast hd₀) hd' hlimit hns htw hc⟩

end BryantBlueprint.FirstBlowupSlab
