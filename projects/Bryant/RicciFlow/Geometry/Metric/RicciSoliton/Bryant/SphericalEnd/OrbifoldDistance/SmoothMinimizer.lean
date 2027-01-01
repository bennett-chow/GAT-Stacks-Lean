/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldDistance.RegularSegmentLift
import DifferentialGeometry.Geometry.Comparison.Distance.Calabi
import DifferentialGeometry.Geometry.Geodesic.Naturality.MetricLocality
import DifferentialGeometry.Geometry.Exponential.MinimizingGeodesic

/-! # Smooth minimizing segments between regular endpoints

Complete the smooth metric away from the compact minimizing lens. The complete
metric dominates the physical metric everywhere and measures the same endpoint
distance. Every auxiliary minimizer therefore lies in the lens, where the
physical and auxiliary geodesic equations coincide.
-/
noncomputable section
open Filter Set Manifold Bundle MeasureTheory Metric
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
namespace BryantOrbifold.RiemannianMetric
variable {X : Type*} [MetricSpace X] [SecondCountableTopology X] {A : Atlas X}
  (g : RiemannianMetric A)

/-- Any smooth regular-locus competitor has at least the ambient endpoint
distance. The metric of the smooth competitor may dominate the physical one. -/
theorem dist_val_le_arcLength (hd : ∀ u v, edist u v = g.lengthEDist u v)
    (G : SmoothRiemannianMetric model A.regularOpen)
    (hdom : ∀ z v, g.regularMetric.inner z v v ≤ G.inner z v v)
    {η : ℝ → A.regularOpen} {a b : ℝ} (hab : a ≤ b)
    (hη : ContMDiffOn 𝓘(ℝ, ℝ) model 1 η (Icc a b)) :
    dist (η a).val (η b).val ≤ arcLength G η a b := by
  have h := ((g.edist_val_le_regularEDist hd _ _).trans
    (edistOf_mono _ _ hdom _ _)).trans (edistOf_le_arcLength G hab hη)
  rw [edist_dist] at h
  apply (ENNReal.ofReal_le_ofReal_iff ?_).mp h
  unfold arcLength
  apply intervalIntegral.integral_nonneg hab
  exact fun _ _ => Real.sqrt_nonneg _

omit [SecondCountableTopology X] in
/-- Unit speed on the parameter interval determines its arc length. -/
theorem arcLength_eq_sub_of_unit_on (G : SmoothRiemannianMetric model A.regularOpen)
    {η : ℝ → A.regularOpen} {a b : ℝ} (hab : a ≤ b)
    (hu : ∀ t ∈ Icc a b, G.inner (η t) (mfderiv 𝓘(ℝ, ℝ) model η t 1)
      (mfderiv 𝓘(ℝ, ℝ) model η t 1) = 1) : arcLength G η a b = b - a := by
  unfold arcLength
  calc
    _ = ∫ _t in a..b, (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hab] at ht
      exact (congrArg Real.sqrt (hu t ht)).trans Real.sqrt_one
    _ = _ := by simp

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem smooth_unit_segment {M : Type*} [TopologicalSpace M] [ChartedSpace V M]
    [IsManifold model ∞ M] [T3Space M] [SigmaCompactSpace M] [ConnectedSpace M]
    (G : SmoothRiemannianMetric model M) (hcomp : RiemannianMetricComplete G)
    (x y : M) (hxy : x ≠ y) :
    ∃ (γ : ℝ → M) (L : ℝ), 0 < L ∧ γ 0 = x ∧ γ L = y ∧ ContMDiff 𝓘(ℝ, ℝ) model ∞ γ ∧
      IsGeodesic G γ ∧ (∀ t, G.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) model γ t 1)
        (mfderiv 𝓘(ℝ, ℝ) model γ t 1) = 1) ∧ riemannianEDistOf G x y = ENNReal.ofReal L := by
  let : RiemannianBundle (fun z : M => TangentSpace model z) :=
    ⟨G.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle V (TangentSpace model : M → Type _) :=
    ⟨G.inner,G.contMDiff.continuous,fun _ _ _ => rfl⟩
  let : EMetricSpace M := .ofRiemannianMetric model _
  let : PseudoEMetricSpace M := inferInstance
  let : CompleteSpace M := hcomp.complete
  let hn : IsMetricNorm G := fun z v => tensor0SBundle_enorm_eq_riemannianBundle_enorm G z v
  obtain ⟨γ,L,hL,h0,h1,hγ,hgeo,hu,_,hend⟩ :=
    exists_smooth_unit_speed_minimizing_geodesic_between_points_of_ne G hn x y hxy
  exact ⟨γ,L,hL,h0,h1,hγ,hgeo,hu,(riemannianEDistOf_eq_riemannianEDist G hn x y).trans hend⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Every pair of distinct regular endpoints admits a globally smooth curve
whose closed minimizing interval has unit speed and solves the physical
geodesic equation. The distance identity is for the ambient orbifold metric. -/
theorem exists_smooth_regular_minimizer [ProperSpace X]
    (hd : ∀ u v, edist u v = g.lengthEDist u v) (hseg : HasArclengthSegments X)
    (x y : A.regularOpen) (hxy : x ≠ y) :
    ∃ (γ : ℝ → A.regularOpen) (L : ℝ), 0 < L ∧ γ 0 = x ∧ γ L = y ∧
      ContMDiff 𝓘(ℝ, ℝ) model ∞ γ ∧ IsGeodesicOn g.regularMetric γ (Icc 0 L) ∧
      (∀ t ∈ Icc 0 L, g.regularMetric.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) model γ t 1)
        (mfderiv 𝓘(ℝ, ℝ) model γ t 1) = 1) ∧
      ∀ a ∈ Icc 0 L, ∀ b ∈ Icc 0 L, dist (γ a).val (γ b).val = |a - b| := by
  let : Nonempty A.regularOpen := ⟨x⟩
  let : ConnectedSpace A.regularOpen := g.connectedSpace_regularOpen_of_segments hd hseg
  let : LocallyCompactSpace A.regularOpen := ChartedSpace.locallyCompactSpace V _
  obtain ⟨G,W,hcomp,hW,hKW,he,hdom⟩ := exists_riemannianMetricComplete_eqOn_of_isCompact
    g.regularMetric (g.isCompact_regular_minimizingLens hd (arms_of_segments hseg) x y)
  have hxyDist : riemannianEDistOf G x y = edist x.val y.val :=
    le_antisymm (g.auxEDist_le_of_eqOn_minimizingLens hd hseg x y G hW hKW he)
      ((g.edist_val_le_regularEDist hd x y).trans (edistOf_mono _ _ hdom _ _))
  obtain ⟨γ,L,hL,h0,h1,hγ,hgeo,hu,hend⟩ := smooth_unit_segment G hcomp x y hxy
  have hdist : dist x.val y.val = L := by
    rw [hxyDist,edist_dist] at hend
    exact (ENNReal.ofReal_eq_ofReal_iff dist_nonneg hL.le).mp hend
  have hup (a b : ℝ) (hab : a ≤ b) : dist (γ a).val (γ b).val ≤ b-a :=
    (g.dist_val_le_arcLength hd G hdom hab (hγ.of_le (by simp)).contMDiffOn).trans_eq
      (arcLength_eq_sub_of_unit_on G hab (fun t _ => hu t))
  have hi (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ L) (hab : a ≤ b) :
      dist (γ a).val (γ b).val = b-a := by
    have ha' := dist_triangle (γ 0).val (γ a).val (γ L).val
    have hb' := dist_triangle (γ a).val (γ b).val (γ L).val
    have hfull : dist (γ 0).val (γ L).val = L := h0 ▸ h1 ▸ hdist
    exact le_antisymm (hup _ _ hab) (by linarith [hup 0 a ha,hup b L hb])
  have hwin (t : ℝ) (ht : t ∈ Icc 0 L) : γ t ∈ W := by
    apply hKW
    change dist x.val (γ t).val + dist (γ t).val y.val = dist x.val y.val
    rw [hdist,← h0,← h1,hi _ _ le_rfl ht.2 ht.1,hi _ _ ht.1 le_rfl ht.2]
    ring
  refine ⟨γ,L,hL,h0,h1,hγ,?_,?_,?_⟩
  · intro t ht
    apply (hasGeodesicEquationAt_iff_of_metric_eventuallyEq _ G ?_).mpr (hgeo t)
    filter_upwards [hW.mem_nhds (hwin t ht)] with z hz
    simp only [he z hz,implies_true]
  · intro t ht
    rw [← he _ (hwin t ht)]
    exact hu t
  · intro a ha b hb
    rcases le_total a b with hab | hba
    · rw [hi _ _ ha.1 hb.2 hab,abs_of_nonpos (sub_nonpos.mpr hab)]
      ring
    · rw [dist_comm,hi _ _ hb.1 ha.2 hba,abs_of_nonneg (sub_nonneg.mpr hba)]

end BryantOrbifold.RiemannianMetric
