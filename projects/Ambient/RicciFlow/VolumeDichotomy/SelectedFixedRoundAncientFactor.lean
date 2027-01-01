/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SelectedRoundFlatLimit
import RicciFlow.VolumeDichotomy.NativeRoundCylinderFamily
import RicciFlow.VolumeDichotomy.NormalizedRoundCylinderFamily

import RicciFlow.VolumeDichotomy.CoordinatedOrdinaryFactor
import RicciFlow.VolumeDichotomy.NativeSpecifiedZeroLevel

/-! # One fixed normalized round ancient family on the original selected factor -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Bamler Bamler.MetricFlow Bamler.SmoothFlow
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow.Soliton
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Entropy RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal NNReal
open DifferentialGeometry.CheegerGromovCompactness
namespace RicciFlow.VolumeDichotomy
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} {N : Type u} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M]
  [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

variable {W : CandidateCanonicalLimitWitness (N := N) g f hn o} {μ : M → ℝ → Measure M}
  {p : ℕ → M} {hp : ∀ n, 0 < metricScalarAt g (p n)}
  {h : ℝ} {hh : 0 < h} {hs : ∀ n, h ≤ metricScalarAt g (p n) / 2} {R : ℝ}
  {extra : ℕ → Set M → ℕ → Prop}

namespace SelectedScalarLimit
variable (Z : SelectedScalarLimit W μ p hp hh hs R extra)


attribute [local instance] SpecificMetricThreeFactor.metricSpace SpecificMetricThreeFactor.charted
  SpecificMetricThreeFactor.smooth SpecificMetricThreeFactor.sigmaCompact
local notation "SphereTwo" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
private local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

set_option maxHeartbeats 800000 in
-- The identification compares three manifold models and the native metric slice.
/-- The selected rank-one scalar-normalized limit has one complete specified
three-factor carrying an actual native Ricci flow through zero. One fixed
surjective round-cylinder local isometry realizes its entire ancient family,
with the exact sphere scale 2(1-t). Actual native slice product maps remain
visible at every time of the ordinary interval. -/
theorem exists_fixed_normalized_round_ancient_factor
    (hin : (Iio h).Nontrivial)
    (hall : ∀ (t : Iio h) (y : Z.limit.strictPast.Slice t),
      Z.limit.strictPast.HasLocalDimension ⟨t, y⟩ 4)
    (hbounds : HasRegularCurvatureEstimates Z.limit.strictPast)
    (hrank : ∀ r ≤ (0 : ℝ), ∀ x : SliceManifold Z.limit.strictPast r 4,
      ambientRankUpToTwo (SliceManifold.metric Z.limit.strictPast r 4) x = 1 ∧
        0 < metricScalarAt (SliceManifold.metric Z.limit.strictPast r 4) x)
    (hex : ClosedFourDimensionalRegularSliceExhaustion E N)
    {η : ℝ} (hη : 0 < η)
    (hvol : ∀ r < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn r) η)
    (hCV : CohnVossenSurfaceStatement.{u})
    (x₀ : SliceManifold Z.limit.strictPast 0 4)
    (hx : metricScalarAt (SliceManifold.metric Z.limit.strictPast 0 4) x₀ = 1) :
    ∃ ε : ℝ, ∃ hε : 0 < ε, ∃ hεh : ε < h,
      let a : Iio h := ⟨0, hh⟩
      let A : TopologicalSpace.Opens (SliceManifold Z.limit.strictPast a 4) := ⊤
      let G := SliceManifold.flowBoxMetric ordConnected_Iio hin Z.limit.compatible_charts A
      ∃ D : SpecificMetricThreeFactor (G 0) (Z.split.factor.Slice a),
        let q := fun r => (Diffeomorph.pullbackMetricCross (G r) D.product).sliceFst 0
        RicciFlow.Geometry.IsRicciFlowOn q (Iio ε) ∧
        (∀ r < ε, RiemannianMetricComplete (q r) ∧
          SpatialScalarNoncollapse (q r) (η / 8^4 / 2)) ∧
        (∀ (r : ℝ) (hr : r < ε), ∃ Φ : (D.Carrier × ℝ) ≃ₘ⟮
            𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 3).prod 𝓘(ℝ, ℝ), 𝓡 4⟯
            SliceManifold Z.limit.strictPast r 4,
          Diffeomorph.pullbackMetricCross (SliceManifold.metric Z.limit.strictPast r 4) Φ =
            (q r).prod (euclideanMetric (E := ℝ)) ∧
          let t : Iio h := ⟨r,hr.trans hεh⟩
          (∀ (n : D.Carrier) (z : ℝ), Z.split.nativeSliceCoordinate t (Φ (n,z)) = z) ∧
          ∃ e : D.Carrier ≃ Z.split.factor.Slice t,
            (∀ n, e n = ((Z.split.identify t).symm
              (SliceManifold.toSlice t.2 (Φ (n,0)))).ofLp.1) ∧
            ∀ x y, edist (e x) (e y) = riemannianEDistOf (q r) x y) ∧
        ∃ φ : SphereTwo × ℝ → D.Carrier,
          ∃ hφ : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ))
              𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 3) ∞ φ,
            Function.Surjective φ ∧ ∀ (t : ℝ) (ht : t ≤ 0),
              localPullMetric (q t) φ hφ =
                (scaleMetric (2 * (1 - t)) (by linarith)
                  (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))).prod
                    (euclideanMetric (E := ℝ)) := by
  have hκ : 0 < η / 8^4 / 2 := by positivity
  have hb := Z.scalar_bounded_on_negative_rank_one_slice hin hall hbounds hrank hex hη hvol hCV
  have hS := (Z.round_flat_through_normalization_time hin hall hbounds hrank
    hex hη hvol hCV x₀ hx).2.1
  obtain ⟨_, C, _, hC, hchart⟩ := hbounds
  have htime := Z.forward_scalar_control hin Z.limit.compatible_charts hall
    (fun φ t ht x => (hchart φ t ht x).2)
  have hclosed (r : ℝ) (hr : r ≤ 0) : ∃ K : ℝ,
      ∀ y : SliceManifold Z.limit.strictPast r 4,
        metricScalarAt (SliceManifold.metric Z.limit.strictPast r 4) y ≤ K := by
    rcases hr.lt_or_eq with hlt | rfl
    · exact hb r hlt
    · exact ⟨1, fun y => (hS y).le⟩
  obtain ⟨ε, hε, hεh, hscalar, hfactor⟩ := Z.split.exists_ordinary_factor_through_zero hin
    Z.limit.compatible_charts hall Z.intrinsic Z.strictPast_nonempty Z.cone hC.le htime hh
    (Z.regular_native_spatial_noncollapse hin hall hex hvol) hclosed
  obtain ⟨D, hflow, hcomplete, hRC, hslab, hprod, hjets⟩ :=
    Z.split.coordinated_rank_one_ordinary_past_curvature_data hin Z.limit.compatible_charts hall
      Z.intrinsic Z.strictPast_nonempty Z.cone hC.le htime hεh.le ⟨0, hε⟩ hscalar
      (Iic 0) (fun r _ hr => hrank r hr) (hfactor ⟨0, hε⟩)
  let G := SliceManifold.flowBoxMetric ordConnected_Iio hin Z.limit.compatible_charts
    (⊤ : TopologicalSpace.Opens (SliceManifold Z.limit.strictPast 0 4))
  let q := fun r => (Diffeomorph.pullbackMetricCross (G r) D.product).sliceFst 0
  let : ConnectedSpace D.Carrier := D.connected
  obtain ⟨o⟩ := (inferInstance : Nonempty D.Carrier)
  have hbs (l b : ℝ) (hb₀ : b ≤ 0) : ∃ K : ℝ, ∀ t ∈ Icc l b, ∀ y,
      metricScalarAt (q t) y ≤ K := by
    by_cases hlb : l ≤ b
    · exact hslab l b hlb (hb₀.trans_lt hε)
    · exact ⟨0, fun _ ht => (hlb (ht.1.trans ht.2)).elim⟩
  obtain ⟨T, hT, φ, hφ, hsur, hfamily⟩ :=
    exists_fixed_local_roundCylinder_of_native_ancient_rankOne q hflow hε o
      (fun r hr => (hcomplete r (hr.trans_lt hε)).1)
      (fun r hr y => (hRC r (hr.trans_lt hε) hr y).2)
      (fun r hr y => (hRC r (hr.trans_lt hε) hr y).1) hbs hκ
      (fun r hr => (hcomplete r (hr.trans_lt hε)).2)
  obtain ⟨n, hnS, _⟩ := hjets 0 hε x₀
  have hn : metricScalarAt (q 0) n = 1 := hnS.symm.trans hx
  have hTone := roundCylinder_extinction_time_eq_one (q 0) hT φ hφ hsur
    (hfamily 0 le_rfl) n hn
  subst T
  refine ⟨ε,hε,hεh,D,hflow,hcomplete,?_,φ,hφ,hsur,hfamily⟩
  intro r hr
  let t : Iio h := ⟨r,hr.trans hεh⟩
  obtain ⟨Φ,hΦ,hcoord⟩ := hprod r hr
  obtain ⟨p₀⟩ := Z.strictPast_nonempty t
  exact ⟨Φ,hΦ,hcoord,Z.split.exists_native_specified_zero_level_equiv hin t p₀ (hall t)
    (Z.intrinsic t) (q r) Φ hΦ hcoord⟩

end SelectedScalarLimit
end RicciFlow.VolumeDichotomy
