/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SplitRegularChartProduct
import RicciFlow.VolumeDichotomy.WorldlineComposition

/-! # The specified Gaussian coordinate is stationary on maximal native worldlines -/
noncomputable section
open Set Filter Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Geometry RicciFlow.Geometry.RicciFlowSpacetime
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u
variable {h : ℝ} {F : MetricFlow.{u} (Iio h)} (L : InteriorGaussianSplit F)

/-- The chart line of a fixed spatial point keeps its actual Gaussian coordinate
through every bounded interior chart window. -/
theorem InteriorGaussianSplit.lineCoordinate_eq_on_chart_window
    (hall : ∀ t : Iio h, ∀ y : F.Slice t, F.HasLocalDimension ⟨t, y⟩ 4)
    (hint : F.IsIntrinsic) (hc : AmbientRegularCurvatureCone F)
    (φ : F.RegularChart) (hd : φ.dim = 4) {l u : ℝ} (hw : Ioo l u ⊆ φ.openTimes)
    {s r : ℝ} (hs : s ∈ Ioo l u) (hr : r ∈ Ioo l u) (x : φ.Carrier) :
    L.lineCoordinate ⟨r,φ.times_subset (hw hr).1⟩ (φ.slice ⟨r,(hw hr).1⟩ x) =
      L.lineCoordinate ⟨s,φ.times_subset (hw hs).1⟩ (φ.slice ⟨s,(hw hs).1⟩ x) := by
  have hgeom (v : ℝ) (hv : v ∈ Ioo l u) := L.chart_lineCoordinate_smooth_harmonic_unit
    ⟨v,φ.times_subset (hw hv).1⟩ (hall _) (hint _)
    (fun ψ ht y w => ricciTensor_nonnegative_of_curvatureOperator_nonnegative _ _ (hc ψ v ht y) w)
    φ (hw hv) hd
  have heq (v : ℝ) (hv : v ∈ Ioo l u) : L.chartLineCoordinate φ v =
      (fun a => L.lineCoordinate ⟨v,φ.times_subset (hw hv).1⟩ (φ.slice ⟨v,(hw hv).1⟩ a)) := by
    funext a
    simp only [InteriorGaussianSplit.chartLineCoordinate,dite_eq_left (hw hv).1]
  obtain ⟨B,_,hB,_⟩ := L.chart_common_parallel_normal_of_dense_good_times φ hw s hs hc
    (G := Ioo l u) Subset.rfl subset_closure s hs
    (fun v hv => heq v hv ▸ (hgeom v hv).1)
    (fun v hv => heq v hv ▸ (hgeom v hv).2.1)
    (fun v hv => heq v hv ▸ (hgeom v hv).2.2)
  exact (congrFun (heq r hr).symm x).trans (((hB r hr x).trans (hB s hs x).symm).trans
    (congrFun (heq s hs) x))

/-- Canonical real coordinate of a regular spacetime point. -/
def InteriorGaussianSplit.regularPointCoordinate (x : F.regularPart) : ℝ :=
  L.lineCoordinate x.val.time x.val.point

/-- On its entire maximal interval, an actual survival trajectory has constant
canonical Gaussian coordinate, including any reference time at which the
trajectory was chosen. -/
theorem InteriorGaussianSplit.lineCoordinate_survivalPoint_eq
    (hall : ∀ t : Iio h, ∀ y : F.Slice t, F.HasLocalDimension ⟨t, y⟩ 4)
    (hint : F.IsIntrinsic) (hcone : AmbientRegularCurvatureCone F)
    (hin : (Iio h).Nontrivial)
    (hc : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (x : F.regularPart) {a b : ℝ}
    (ha : a ∈ (F.regularPartSpacetime ordConnected_Iio hin hc).survivalTimes x)
    (hb : b ∈ (F.regularPartSpacetime ordConnected_Iio hin hc).survivalTimes x) :
    let S := F.regularPartSpacetime ordConnected_Iio hin hc
    L.regularPointCoordinate (S.survivalPoint x b) =
      L.regularPointCoordinate (S.survivalPoint x a) := by
  intro S
  let T := S.survivalTimes x
  let f := fun r : T => L.regularPointCoordinate (S.survivalPoint x r)
  let : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.mp
    (S.ordConnected_survivalTimes x).isPreconnected
  have hl : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro s
    let y := S.survivalPoint x s
    obtain ⟨φ,hd,hφ,hp⟩ := hall y.val.time y.val.point
    obtain ⟨⟨w,τ⟩,hw⟩ := φ.mem_range_toRegularPartChart (x := y) hφ hp
    have ht : (τ : ℝ) = s := (congrArg S.time hw).trans (S.time_survivalPoint s.2)
    have hn := φ.openTimes_mem_nhdsWithin τ τ.2
    rw [nhdsWithin_eq_nhds.mpr (isOpen_Iio.mem_nhds (φ.times_subset τ.2.1))] at hn
    obtain ⟨l,u,hτ,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hn
    have hs : (s : ℝ) ∈ Ioo l u := ht ▸ hτ
    have hev : ∀ᶠ r : T in 𝓝 s, (r : ℝ) ∈ Ioo l u :=
      continuous_subtype_val.continuousAt (isOpen_Ioo.mem_nhds hs)
    filter_upwards [hev] with r hr
    have hpath := survivesTo_chart_of_mem_times (𝓢 := S) (φ := φ.toRegularPartChart)
      ⟨φ,rfl⟩ w τ.2 (hsub hr)
    rw [hw] at hpath
    have he := (worldline_survival_compose (S.survivesTo_survivalPoint s.2) hpath).survivalPoint_eq
    change L.regularPointCoordinate (S.survivalPoint x r) = L.regularPointCoordinate y
    rw [he,← hw]
    exact L.lineCoordinate_eq_on_chart_window hall hint hcone φ hd hsub hτ hr w
  exact hl.apply_eq_of_preconnectedSpace ⟨b,hb⟩ ⟨a,ha⟩

end RicciFlow.VolumeDichotomy
