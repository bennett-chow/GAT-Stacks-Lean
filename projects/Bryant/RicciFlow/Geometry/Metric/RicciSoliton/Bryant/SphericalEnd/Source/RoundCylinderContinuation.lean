/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundCylinderEvolution
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundBandRecenter
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.CurvatureContinuity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.IsometryComplete
import DifferentialGeometry.Geometry.Metric.Product.Completeness

/-! # Forward uniqueness from a single entire round three-cylinder slice

The forward comparison uses the pinned complete bounded-curvature uniqueness theorem.
Translation invariance of the actual cylinder reduces its curvature bound on a
closed negative time slab to compactness at axial height zero.
-/
noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff Topology
namespace BryantBlueprint.SphericalEnd
private abbrev J := (𝓡 3).prod 𝓘(ℝ, ℝ)
private local instance : Fact (Module.finrank ℝ (Euc 4) = 3 + 1) := ⟨by simp⟩
private local instance : NeZero (Module.finrank ℝ (Euc 3 × ℝ)) := ⟨by simp [Euc]⟩

theorem cylinderSliceMetric_complete (t : Iio (0 : ℝ)) :
    RiemannianMetricComplete (cylinderSliceMetric t) := by
  have ht : (t : ℝ) < 0 := t.2
  let h := scaleMetric (-4*(t:ℝ)) (by linarith) (roundMetric (E := Euc 4) (n := 3))
  have he : cylinderSliceMetric t = h.prod (euclideanMetric (E := ℝ)) := by
    ext p v w
    rw [cylinderSliceMetric_inner,SmoothRiemannianMetric.prod_inner]
    change _ = (-4*(t:ℝ)) * _ + inner ℝ (v.2 : ℝ) (w.2 : ℝ)
    rw [RCLike.inner_apply,conj_trivial,mul_comm (w.2 : ℝ) (v.2 : ℝ)]
    rfl
  rw [he]
  exact RiemannianMetricComplete.prod (RiemannianMetricComplete.of_compact h)
    euclideanMetric_complete

/-- Uniform full Riemann-tensor bound on the noncompact product on a fixed slab. -/
theorem ancientCylinderMetric_curvature_bound {a b : ℝ} (ha : a < b) (hb : b < 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ x : RoundCylinder,
      normSq0S (ancientCylinderMetric t) x 4 (metricRm04At (ancientCylinderMetric t) x) ≤ C := by
  let U : SolutionOn (I := J) (M := RoundCylinder)
      (RealTimeInterval.closedOpen a 0 (ha.trans hb)) :=
    { base.metric := ancientCylinderMetric }
  let K := (Icc a b) ×ˢ ((univ : Set RoundLink) ×ˢ ({0} : Set ℝ))
  have hk : IsCompact K := isCompact_Icc.prod (isCompact_univ.prod isCompact_singleton)
  have hc := (ancientCylinderMetric_isSolutionOn (ha.trans hb) le_rfl).continuousOn_rmNormSq
  let f (p : ℝ × RoundCylinder) := normSq0S (U.base.metric p.1) p.2 4 (U.base.rm04 p.1 p.2)
  have hcont : ContinuousOn f K := hc.mono fun p hp => ⟨⟨hp.1.1,hp.1.2.trans_lt hb⟩,mem_univ _⟩
  obtain ⟨C,hC⟩ := hk.bddAbove_image hcont
  refine ⟨max C 0,le_max_right ..,?_⟩
  intro t ht x
  let A := LinearIsometryEquiv.refl ℝ (Euc 4)
  let Φ := roundCylinderDiffeomorph (n := 3) A (-x.2)
  have hΦ : Diffeomorph.pullbackMetricCross (ancientCylinderMetric t) Φ =
      ancientCylinderMetric t := by
    rw [ancientCylinderMetric_eq (ht.2.trans_lt hb)]
    refine Eq.trans ?_ (localPull_cylinderSliceMetric_motion _ A (-x.2))
    ext p v w
    rw [Diffeomorph.pullbackMetricCross_inner,localPullMetric_inner]
  have hv := riemannNormSq_cross (ancientCylinderMetric t) Φ x
  rw [hΦ] at hv
  apply hv.le.trans
  apply (hC (mem_image_of_mem f (show (t,Φ x) ∈ K from
    ⟨ht,mem_univ _,by simp [Φ,roundCylinderDiffeomorph_apply]⟩))).trans (le_max_left ..)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

/-- Every smooth bounded-curvature continuation of the entire marked round slice
uses the same marking and has spherical coefficient `-4t` throughout the slab. -/
theorem roundCylinder_forward_unique {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {a b K : ℝ} (hab : a < b) (hb : b < 0)
    (hcarrier : Icc a b ⊆ D.carrier) (hregular : Ioo a b ⊆ D.regular)
    (hK : 0 ≤ K) (hcurv : ∀ t ∈ Icc a b, ∀ x : M,
      normSq0S (S.base.metric t) x 4 (S.base.rm04 t x) ≤ K)
    (Φ : M ≃ₘ⟮I,J⟯ RoundCylinder)
    (hinit : S.base.metric a = Diffeomorph.pullbackMetricCross
      (cylinderSliceMetric ⟨a,hab.trans hb⟩) Φ) :
    ∀ t ∈ Icc a b, ∀ ht : t < 0, S.base.metric t =
      Diffeomorph.pullbackMetricCross (cylinderSliceMetric ⟨t,ht⟩) Φ := by
  let r := a-1
  have hra : r < a := sub_lt_self _ zero_lt_one
  have hneg : r < 0 := hra.trans (hab.trans hb)
  let U : SolutionOn (I := J) (M := RoundCylinder) (RealTimeInterval.closedOpen r 0 hneg) :=
    { base.metric := ancientCylinderMetric }
  let V := U.pullback Φ
  have hU : IsSolutionOn U := ancientCylinderMetric_isSolutionOn hneg le_rfl
  have hV : IsSolutionOn V := hU.pullback U Φ
  have hcom := RiemannianMetricComplete.pullbackCross
    (cylinderSliceMetric ⟨r,hneg⟩) Φ (cylinderSliceMetric_complete _)
  obtain ⟨B,hB,hbound⟩ := ancientCylinderMetric_curvature_bound (hra.trans hab) hb
  have heq := forward_unique_on_closed_slab_of_complete_bounded_curvature_of_buffered_reference
    S V hS hV hra hab hcarrier (fun t ht => ⟨ht.1,ht.2.trans_lt hb⟩) hregular
    (fun t ht => ⟨ht.1,ht.2.trans hb⟩)
    (by
      change RiemannianMetricComplete (Diffeomorph.pullbackMetricCross (ancientCylinderMetric r) Φ)
      rwa [ancientCylinderMetric_eq hneg]) hK hB hcurv (fun t ht x => by
      change normSq0S (Diffeomorph.pullbackMetricCross (ancientCylinderMetric t) Φ) x 4
        (metricRm04At (Diffeomorph.pullbackMetricCross (ancientCylinderMetric t) Φ) x) ≤ B
      rw [riemannNormSq_cross]
      exact hbound t ht (Φ x)) (by
        change S.base.metric a = Diffeomorph.pullbackMetricCross (ancientCylinderMetric a) Φ
        rwa [ancientCylinderMetric_eq (hab.trans hb)])
  intro t ht hneg'
  simpa only [V,U,SolutionOn.pullback,ancientCylinderMetric_eq hneg'] using heq t ht

end BryantBlueprint.SphericalEnd
