/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldDistance.WeightedSupport
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldDistance.SteadyOneEnd
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.PositiveInwardSide
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.OrbifoldBalls

/-!
# Compact inward sides in the ambient orbifold

Take a distant regular point in the open side and a nearest point on its compact
regular cross-section. The ambient distance has a smooth upper support near that
nearest point. The resulting tangential Hessian comparison contradicts the positive
uniform weighted mean-curvature excess of the level, as in the smooth case.
-/
open Set Filter Bundle Manifold Metric
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open BryantBlueprint BryantBlueprint.SphericalEnd
noncomputable section
namespace BryantOrbifold.RiemannianMetric
variable {X : Type*} [MetricSpace X] [SecondCountableTopology X] [ProperSpace X] {A : Atlas X}
  (g : RiemannianMetric A)

/-- A compact radially pinched section in the regular locus has relatively compact inward
side in the ambient metric, including any singular points of that side. -/
theorem isCompact_inward_side_of_regular_pinch
    (hd : ∀ u v, edist u v = g.lengthEDist u v) (hseg : HasArclengthSegments X)
    (f : C^∞⟮model, A.regularOpen; ℝ⟯) (hs : gradientRicciSoliton g.regularMetric (-f) 0)
    {B : ℝ} (hB : 0 ≤ B) (hE : ∀ y, hamiltonEnergy g.regularMetric f y = B ^ 2)
    (hR : ∀ y, 0 ≤ metricScalarAt g.regularMetric y)
    {K : Set A.regularOpen} (hK : IsCompact K) (hne : K.Nonempty)
    {U : Set X} (hU : IsOpen U) (hfront : frontier U ⊆ Subtype.val '' K)
    (hin : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, y.val ∈ U → f y < f x)
    (hpin : ∀ x ∈ K, let v := gradFun g.regularMetric f x
      2 * ricciTensor g.regularMetric x v v <
        metricScalarAt g.regularMetric x * normGradSqFun g.regularMetric f x) :
    IsCompact (closure U) := by
  let : LocallyCompactSpace A.regularOpen := ChartedSpace.locallyCompactSpace V _
  obtain ⟨δ,hδ,hgap⟩ := exists_uniform_inward_gap g.regularMetric f hs hE hK hne hpin
  let K' := (Subtype.val : A.regularOpen → X) '' K
  have hK' : IsCompact K' := hK.image continuous_subtype_val
  have hne' : K'.Nonempty := hne.image _
  by_contra h
  obtain ⟨z,hz,hfar⟩ := Geometry.Topology.exists_infDist_gt_of_not_isCompact_closure
    hK' hne' h (6 / δ)
  have hW : IsOpen (U ∩ {y : X | 6/δ < infDist y K'}) :=
    hU.inter (isOpen_lt continuous_const (continuous_infDist_pt K'))
  obtain ⟨O,hO,hreg⟩ := A.dense_regularOpen.inter_open_nonempty _ hW ⟨z,hz,hfar⟩
  let P : A.regularOpen := ⟨O,hreg⟩
  have hr : 0 < infDist O K' := (div_pos (by norm_num : (0 : ℝ) < 6) hδ).trans hO.2
  obtain ⟨_,⟨x,hx,rfl⟩,hDist⟩ := hK'.exists_infDist_eq_dist hne' O
  have hPx : P ≠ x := fun h => by
    have hv : O = x.val := congrArg Subtype.val h
    rw [hDist,hv,dist_self] at hr
    exact hr.false
  have hball := (g.isPathConnected_ball hd O hr).isConnected.isPreconnected
  have hsub : ball O (infDist O K') ⊆ U := by
    apply hball.subset_of_closure_inter_subset hU ⟨O,mem_ball_self hr,hO.1⟩
    rintro y ⟨hy, hb⟩
    by_contra hout
    have hf : y ∈ frontier U := by
      rw [frontier,hU.interior_eq]
      exact ⟨hy,hout⟩
    have hle := infDist_le_dist_of_mem (x := O) (hfront hf)
    exact (not_lt_of_ge hle) (by simpa only [mem_ball,dist_comm y O] using hb)
  obtain ⟨ρ,hxρ,hup,hunit,hrad,hcomp⟩ := g.exists_weighted_distance_upper_support hd hseg
    f hs hB (fun y => by
      have he := hE y
      change metricScalarAt _ y + normGradSqFun _ _ y = _ at he
      linarith [hR y]) P x hPx
  change ρ x = dist O x.val at hxρ
  have hc : ∀ᶠ y in 𝓝 x, f x ≤ f y → ρ x ≤ ρ y := by
    filter_upwards [hup,hin x hx] with y hle hin' hf
    rw [hxρ,← hDist]
    by_contra! hlt
    have hm : y.val ∈ ball O (infDist O K') := by
      exact mem_ball.mpr ((dist_comm _ _).trans_lt (hle.trans_lt hlt))
    exact hf.not_gt (hin' (hsub hm))
  obtain ⟨v,n,hv,hn,hg,hgap'⟩ := hgap x hx
  have hlower := drift_laplacian_ge_at_superlevel_contact g.regularMetric f ρ x n hv hn hg
    hunit hrad hc
  change _ ≤ laplacian (LeviCivita g.regularMetric) g.regularMetric ρ x +
    g.regularMetric.inner x (gradFun g.regularMetric f x) (gradFun g.regularMetric ρ x) at hlower
  change _ ≤ 6 / dist O x.val + B at hcomp
  rw [← hDist] at hcomp
  have hbound : δ ≤ 6 / infDist O K' := by linarith [hlower.trans hcomp]
  exact (not_lt_of_ge ((le_div_iff₀ hr).mp hbound))
    (by simpa only [mul_comm δ] using (div_lt_iff₀ hδ).mp hO.2)

end BryantOrbifold.RiemannianMetric
