/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularChartCapRank
import RicciFlow.VolumeDichotomy.WorldlineMonotoneRank

/-! # Comparing curvature rank between arbitrary points of different ancient slices -/
noncomputable section
open Set Filter Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold Topology
namespace RicciFlow.VolumeDichotomy
universe u
variable {h : ℝ} {F : MetricFlow.{u} (Iio h)} {L : InteriorGaussianSplit F}
  {hreg : ∀ t : Iio h, ∀ x : F.Slice t, F.HasLocalDimension ⟨t, x⟩ 4}
  {hint : ∀ t : Iio h, F.IsIntrinsicAt t}

/-- Connectedness of each native slice makes its capped rank a single integer.
The local Ricci-flow comparisons for any one chart through each time make that
integer nondecreasing on the entire ancient interval. -/
theorem InteriorGaussianSplit.SmoothFactorGeometry.rank_le_between_slices
    (H : L.SmoothFactorGeometry hreg hint) (hc : AmbientRegularCurvatureCone F)
    (hne : ∀ t : Iio h, Nonempty (F.Slice t))
    {a b : ℝ} (hb : b < h) (hab : a ≤ b)
    (x : SliceManifold F a 4) (y : SliceManifold F b 4) :
    ambientRankUpToTwo (SliceManifold.metric F a 4) x ≤
      ambientRankUpToTwo (SliceManifold.metric F b 4) y := by
  classical
  have hin : (Iio h).Nontrivial :=
    ⟨h-1,by change h-1<h; linarith,h-2,by change h-2<h; linarith,by linarith⟩
  have hM (t : ℝ) (ht : t < h) :
      Nonempty (SliceManifold F t 4) ∧ ConnectedSpace (SliceManifold F t 4) := by
    obtain ⟨z⟩ := hne ⟨t,ht⟩
    let R := goodSliceRealization F ordConnected_Iio hin ht 4 z (hreg _) (hint _)
    exact ⟨⟨R.model.basepoint⟩,R.connectedSpace (hint _)⟩
  let f := fun t => if ht : t < h then ambientRankUpToTwo (SliceManifold.metric F t 4)
    (Classical.choice (hM t ht).1) else 0
  have hval (t : ℝ) (ht : t < h) (z : SliceManifold F t 4) :
      f t = ambientRankUpToTwo (SliceManifold.metric F t 4) z := by
    let : ConnectedSpace (SliceManifold F t 4) := (hM t ht).2
    simp only [f,dite_eq_left ht]
    exact (H.slice_rank_locally_constant hc t).apply_eq_of_preconnectedSpace _ _
  rw [← hval a (lt_of_le_of_lt hab hb) x,← hval b hb y]
  apply le_endpoints_of_locally_monotoneOn f hab
  intro t ht
  obtain ⟨z⟩ := (hM t (lt_of_le_of_lt ht.2 hb)).1
  obtain ⟨φ,⟨htφ,hd⟩,w,hw⟩ := z.exists_eq_toSliceManifold
  obtain ⟨s,u,htu,hwin,hmono⟩ := (H.chart_rank_window hc φ hd htφ w).2
  refine ⟨Ioo s u,isOpen_Ioo,htu,?_⟩
  intro r hr q hq hrq
  have he (v : ℝ) (hv : v ∈ Ioo s u) : f v = ambientRankUpToTwo (φ.metric v) w :=
    (hval v (φ.times_subset (hwin hv).1) (φ.toSliceManifold (hwin hv) hd w)).trans
      (ambientRankUpToTwo_toSliceManifold φ (hwin hv) hd w)
  rw [he r hr.1,he q hq.1]
  exact hmono hr.1 hq.1 hrq

end RicciFlow.VolumeDichotomy
