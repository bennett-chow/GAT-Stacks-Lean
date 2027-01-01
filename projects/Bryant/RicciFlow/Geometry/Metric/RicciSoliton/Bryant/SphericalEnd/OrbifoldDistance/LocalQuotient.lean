/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldDistance.Nonexpanding
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.Isotropy
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Local metric quotient in an orbifold uniformizer

A truncated distance to a finite orbit descends to the chart image. At the
threshold it extends constantly outside a compact set in that image. Testing
this function against arbitrary chart chains recovers the finite-orbit quotient
distance in a neighborhood of the center.
-/

noncomputable section
open Bundle Set Filter Metric Manifold
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Riemannian
namespace BryantOrbifold
variable {X : Type*} [TopologicalSpace X] {A : Atlas X}

namespace RiemannianMetric

private theorem chartEDist_move_le (g : RiemannianMetric A) (p : X) (a : (A.chart p).group)
    (u v : (A.chart p).Domain) :
    g.chartEDist p ((A.chart p).move a.val u) ((A.chart p).move a.val v) ≤ g.chartEDist p u v := by
  let c := A.chart p
  let m := g.lift p
  have h (z : c.Domain) (w : TangentSpace model z) :
      m.inner (c.move a.val z) (mfderiv model model (c.move a.val) z w)
        (mfderiv model model (c.move a.val) z w) ≤ 1 * m.inner z w w := by
    erw [c.mfderiv_move_apply a.val z w,one_mul]
    exact (g.invariant p a z w w).le
  have hdist := edistOf_le_of_quad_of_localDiffeomorph m m _
    (c.moveDiffeomorph a.val).isLocalDiffeomorph
    zero_lt_one h u v
  simp only [Real.sqrt_one,ENNReal.ofReal_one,one_mul] at hdist
  exact hdist

/-- Deck transformations of a single chart preserve its intrinsic Riemannian distance. -/
theorem chartEDist_move (g : RiemannianMetric A) (p : X) (a : (A.chart p).group)
    (u v : (A.chart p).Domain) :
    g.chartEDist p ((A.chart p).move a.val u) ((A.chart p).move a.val v) = g.chartEDist p u v := by
  apply le_antisymm (g.chartEDist_move_le p a u v)
  have h := g.chartEDist_move_le p a⁻¹ ((A.chart p).move a.val u) ((A.chart p).move a.val v)
  have he (z : (A.chart p).Domain) :
      (A.chart p).move (a⁻¹).val ((A.chart p).move a.val z) = z :=
    Subtype.ext (a.val.symm_apply_apply z.val)
  rwa [he,he] at h

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- All sufficiently central pairs have ambient chain distance equal to the
minimum lifted distance over the finite isotropy group of the uniformizer. -/
theorem exists_chartEDist_quotient_nhds [T2Space X] (g : RiemannianMetric A) (p : X) :
    ∃ U ∈ 𝓝 (A.chart p).origin, ∀ x ∈ U, ∀ y ∈ U,
      g.lengthEDist ((A.chart p).project x) ((A.chart p).project y) =
        ⨅ a : (A.chart p).group, g.chartEDist p ((A.chart p).move a.val x) y := by
  classical
  let c := A.chart p
  let proj := c.project
  let o := c.origin
  let G := g.lift p
  let : RiemannianBundle (TangentSpace model : c.Domain → Type _) := ⟨G.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle V (TangentSpace model : c.Domain → Type _) :=
    ⟨G.inner,G.contMDiff.continuous,fun _ _ _ => rfl⟩
  let : ConnectedSpace c.Domain := isConnected_iff_connectedSpace.mp
    (isConnected_ball (x := (0 : V)) c.radius_pos)
  let D : MetricSpace c.Domain := HopfRinow.riemMetricSpace (I := model) (M := c.Domain)
  let : PseudoMetricSpace c.Domain := D.toPseudoMetricSpace
  let : PseudoEMetricSpace c.Domain := D.toPseudoMetricSpace.toPseudoEMetricSpace
  let : Dist c.Domain := D.toPseudoMetricSpace.toDist
  let : EDist c.Domain := @PseudoMetricSpace.toEDist c.Domain D.toPseudoMetricSpace
  have hdist (u v : c.Domain) : g.chartEDist p u v = edist u v :=
    (HopfRinow.riemMetric_realizes (I := model) u v).trans (edist_dist u v).symm
  have hiso (a : c.group) : Isometry (c.move a.val) :=
    fun x y => (hdist _ _).symm.trans ((g.chartEDist_move p a x y).trans (hdist x y))
  have ho (a : c.group) : c.move a.val o = o := Subtype.ext (map_zero a.val)
  have hmove {x y : c.Domain} (h : proj x = proj y) : ∃ a : c.group, c.move a.val x = y := by
    obtain ⟨a,ha,hxy⟩ := (c.fibers x y).mp h
    exact ⟨⟨a,ha⟩,Subtype.ext hxy⟩
  have hδ {x y : c.Domain} (h : proj x = proj y) : dist x o = dist y o := by
    obtain ⟨a,rfl⟩ := hmove h
    simpa only [ho] using ((hiso a).dist_eq x o).symm
  have : LocallyCompactSpace c.Domain := ChartedSpace.locallyCompactSpace V _
  obtain ⟨K,hK,hKo⟩ := exists_compact_mem_nhds o
  obtain ⟨r,hr,hrK⟩ := Metric.mem_nhds_iff.mp hKo
  let U := ball o (r/4)
  refine ⟨U,Metric.ball_mem_nhds o (by positivity),?_⟩
  intro x hx y hy
  change dist x o < r/4 at hx
  change dist y o < r/4 at hy
  let T := proj ⁻¹' {proj x}
  have hTx : x ∈ T := rfl
  have hTfin : T.Finite := by
    let : Finite c.group := c.finite
    apply (Set.finite_range (fun a : c.group => c.move a.val x)).subset
    intro z hz
    exact hmove (show proj z = proj x from hz).symm
  let d := fun z : c.Domain => min (infDist z T) (r/2)
  have hdLip : LipschitzWith 1 d := (lipschitz_infDist_pt T).min_const _
  have hinv {z w : c.Domain} (hzw : proj z = proj w) : d z = d w := by
    obtain ⟨a,rfl⟩ := hmove hzw
    have him : c.move a.val '' T = T := by
      ext z
      constructor
      · rintro ⟨t,ht,rfl⟩
        exact (c.project_move a t).trans ht
      · intro hz
        have hleft : c.move a.val (c.move (a⁻¹).val z) = z :=
          Subtype.ext (a.val.apply_symm_apply z.val)
        exact ⟨c.move (a⁻¹).val z,(c.project_move a⁻¹ z).trans hz,hleft⟩
    dsimp only [d]
    rw [← him,infDist_image (hiso a)]
    rw [him]
  let F (z : X) := if h : z ∈ range proj then d (Classical.choose h) else r/2
  have hF (z : c.Domain) : F (proj z) = d z := by
    have hz : proj z ∈ range proj := mem_range_self _
    exact (dite_eq_left hz).trans (hinv (Classical.choose_spec hz))
  have hcap (z : c.Domain) (hz : z ∉ K) : d z = r/2 := by
    apply min_eq_right
    by_contra! hlo
    obtain ⟨w,hw,hzw⟩ := (infDist_lt_iff ⟨x,hTx⟩).mp hlo
    apply hz (hrK ?_)
    change dist z o < r
    have hwo := hδ (show proj w = proj x from hw)
    linarith [dist_triangle z w o]
  have hout {z : X} (hz : z ∉ proj '' K) : F z = r/2 := by
    by_cases h : z ∈ range proj
    · obtain ⟨u,rfl⟩ := h
      exact (hF u).trans (hcap u (fun hu => hz (mem_image_of_mem proj hu)))
    · exact dite_eq_right h
  have htest (z : X) : ∃ (q : X) (u : (A.chart q).Domain), (A.chart q).project u = z ∧
      ∃ W ∈ 𝓝 u, ∀ v ∈ W, ∀ w ∈ W,
        edist (F ((A.chart q).project v)) (F ((A.chart q).project w)) ≤ g.chartEDist q v w := by
    by_cases hz : z ∈ range proj
    · obtain ⟨u,rfl⟩ := hz
      refine ⟨p,u,rfl,univ,univ_mem,fun v _ w _ => ?_⟩
      change edist (F (proj v)) (F (proj w)) ≤ g.chartEDist p v w
      simpa only [hF,hdist,ENNReal.coe_one,one_mul] using hdLip v w
    · have hKX := (hK.image c.continuous_project).isClosed
      let q := A.chart z
      let W := q.project ⁻¹' (proj '' K)ᶜ
      have hw : q.origin ∈ W := by
        change q.project q.origin ∉ proj '' K
        rw [A.center z]
        exact fun h => hz (image_subset_range _ _ h)
      refine ⟨z,q.origin,A.center z,W,
        (hKX.isOpen_compl.preimage q.continuous_project).mem_nhds hw,?_⟩
      intro u hu v hv
      rw [hout hu,hout hv,edist_self]
      exact bot_le
  have hlow := g.edist_le_lengthEDist_of_local_test F htest (proj x) (proj y)
  have hxy : dist y x < r/2 := by
    linarith [dist_triangle y o x,dist_comm o x]
  have hd0 : d x = 0 := by
    exact (min_eq_left ((infDist_zero_of_mem hTx).trans_le (by positivity))).trans
      (infDist_zero_of_mem hTx)
  have hdy : d y = infDist y T := min_eq_left ((infDist_le_dist_of_mem hTx).trans hxy.le)
  rw [hF,hF,hd0,hdy,edist_dist,Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg infDist_nonneg] at hlow
  apply le_antisymm
  · apply le_iInf
    intro a
    have h := g.lengthEDist_le_chartEDist p (c.move a.val x) y
    rwa [c.project_move] at h
  · obtain ⟨w,hw,hew⟩ := hTfin.isCompact.exists_infDist_eq_dist ⟨x,hTx⟩ y
    obtain ⟨a,ha⟩ := hmove (show proj w = proj x from hw).symm
    refine (iInf_le (fun a : c.group => g.chartEDist p (c.move a.val x) y) a).trans ?_
    rw [ha,hdist,edist_dist,dist_comm w y,← hew]
    exact hlow

end RiemannianMetric
end BryantOrbifold
