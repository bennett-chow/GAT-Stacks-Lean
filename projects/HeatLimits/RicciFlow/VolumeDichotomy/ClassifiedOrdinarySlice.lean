/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.OrdinaryFactorCurvatureData
import RicciFlow.VolumeDichotomy.NativeEarlierRoundCylinder
import RicciFlow.VolumeDichotomy.RoundFlatSliceRealization

/-! # Round-flat realization on a specified native ancient slice -/
noncomputable section
open Set TopologicalSpace Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Topology.Morse RicciFlow.Geometry
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
universe u
attribute [local instance] SpecificMetricThreeFactor.metricSpace SpecificMetricThreeFactor.charted
  SpecificMetricThreeFactor.smooth SpecificMetricThreeFactor.sigmaCompact

/-- Classify the ordinary three-factor on the entire past of the chosen slice,
then cross its round-cylinder cover with the specified Gaussian line. -/
theorem InteriorGaussianSplit.round_flat_of_ordinary_rank_one_past
    {h : ℝ} {F : MetricFlow.{u} (Iio h)} (L : InteriorGaussianSplit F)
    (hin : (Iio h).Nontrivial)
    (hc : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (hall : ∀ t : Iio h, ∀ y : F.Slice t, F.HasLocalDimension ⟨t, y⟩ 4)
    (hint : F.IsIntrinsic) (hne : ∀ t : Iio h, Nonempty (F.Slice t))
    (hcone : AmbientRegularCurvatureCone F) {C : ℝ} (hC : 0 ≤ C)
    (htime : ForwardFlowBoxScalarControl F ordConnected_Iio hin hc 4 C)
    {τ : ℝ} (hτ : τ ≤ h) (s : Iio τ) {κ : ℝ}
    (hscalar : ∀ r < τ, ∃ K : ℝ, ∀ y : SliceManifold F r 4,
      metricScalarAt (SliceManifold.metric F r 4) y ≤ K)
    (hrank : ∀ r ≤ (s : ℝ), ∀ x : SliceManifold F r 4,
      ambientRankUpToTwo (SliceManifold.metric F r 4) x = 1 ∧
        0 < metricScalarAt (SliceManifold.metric F r 4) x)
    (hκ : 0 < κ) (H : L.HasOrdinarySpecifiedPastFactor hin hc ⟨s,s.2.trans_le hτ⟩ τ κ) :
    HasRoundSurfaceFlatPlaneRealization (SliceManifold.metric F s 4) := by
  let a : Iio h := ⟨s,s.2.trans_le hτ⟩
  let A : Opens (SliceManifold F a 4) := ⊤
  let G := SliceManifold.flowBoxMetric ordConnected_Iio hin hc A
  obtain ⟨D,hflow,hcomplete,hRC,hslab,hprod,_⟩ :=
    L.rank_one_ordinary_past_curvature_data hin hc hall hint hne hcone hC htime hτ s hscalar
      (Iic (s : ℝ)) (fun r _ hr => hrank r hr) H
  let q := fun r => (Diffeomorph.pullbackMetricCross (G r) D.product).sliceFst 0
  let : ConnectedSpace D.Carrier := D.connected
  obtain ⟨o⟩ := (inferInstance : Nonempty D.Carrier)
  have hb (l b : ℝ) (hbs : b ≤ (s : ℝ)) :
      ∃ K : ℝ, ∀ t ∈ Icc l b, ∀ x, metricScalarAt (q t) x ≤ K := by
    by_cases hlb : l ≤ b
    · exact hslab l b hlb (hbs.trans_lt s.2)
    · exact ⟨0,fun _ ht => (hlb (ht.1.trans ht.2)).elim⟩
  obtain ⟨c,hc₀,φ,hφ,hsur,hq⟩ := exists_local_roundCylinder_of_native_ancient_rankOne
    q hflow s.2 o (fun r hr => (hcomplete r (hr.trans_lt s.2)).1)
    (fun r hr x => (hRC r (hr.trans_lt s.2) hr x).2)
    (fun r hr x => (hRC r (hr.trans_lt s.2) hr x).1) hb hκ
    (fun r hr => (hcomplete r (hr.trans_lt s.2)).2)
  obtain ⟨Φ,hΦ⟩ := hprod s s.2
  exact roundFlatSlice_of_roundCylinder_factor (SliceManifold.metric F s 4) (q s)
    Φ hΦ hc₀ φ hφ hsur hq

end RicciFlow.VolumeDichotomy
