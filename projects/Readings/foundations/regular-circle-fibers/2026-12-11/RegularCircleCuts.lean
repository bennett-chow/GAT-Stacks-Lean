/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Collapse.LocalExport.CircleChart
import DifferentialGeometry.Topology.Manifold.ImmersionCriterionInteriorTarget
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryLocalPacketsOn
import DifferentialGeometry.Geometry.Metric.Scaling.Rescale
import DifferentialGeometry.Geometry.Collapse.BoundaryRegisterExtConsumersBSTD2
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInteriorOrientation
import DifferentialGeometry.Geometry.Collapse.BoundaryScale.StandingSequence
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.RouteWLateSequenceC11R

/-! # Complete embedded circle levels in actual late cut pieces -/

set_option autoImplicit false
noncomputable section
open Set Function Metric Manifold GC.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Topology.Ehresmann
open DifferentialGeometry.Topology.Manifold
open scoped ContDiff Manifold Topology ENNReal

namespace RicciFlowStacksProject
universe u
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
variable {X : Type u} [mX : MetricSpace X] [ChartedSpace E₃ X] [IsManifold (𝓡 3) ∞ X]

/-- A smooth embedding of the standard circle parameterizes the complete
fiber of the rank-two coordinate map over every value in its base disk. -/
theorem local_circle_level_parameterized (c : CircleChart (𝓡 3) X) (z : E₂) (hz : ‖z‖ < 100) :
    ∃ γ : Circle → X, IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ γ ∧
      range γ = {y | y ∈ ball c.center 200 ∧ c.coord y = z} := by
  let V := diskPreimageOpens (ball c.center 200) isOpen_ball c.coord c.contMDiffOn_coord.continuousOn 100
  let f : V → planeBallOpens 100 := diskPreimageMap (ball c.center 200) isOpen_ball c.coord c.contMDiffOn_coord.continuousOn 100
  let a : planeBallOpens 100 := ⟨z,mem_planeBallOpens_iff.mpr hz⟩
  let hf : ContMDiff (𝓡 3) 𝓘(ℝ,E₂) ∞ f := c.contMDiff_restrict
  have hreg : ∀ y, f y=a → Surjective (mfderiv (𝓡 3) 𝓘(ℝ,E₂) f y) := fun y _ => c.surjective_mfderiv_restrict y
  let _ := regularFiberChartedSpace f a hf hreg
  obtain ⟨e⟩ := c.nonempty_circle_diffeomorph (by simp : Module.finrank ℝ E₃=3) a
  let γ (u : Circle) : X := (e u).1.1
  let _ := regularFiberIsManifold f a hf hreg
  have : Nonempty (Fin (Module.finrank ℝ E₃ - Module.finrank ℝ E₂)) := ⟨⟨0,by simp⟩⟩
  have incl : IsSmoothEmbedding _ (𝓡 3) ∞ (Subtype.val : {v : V // f v=a} → V) :=
    isSmoothEmbedding_of_injective_mfderiv_of_interior_GSF (by simp)
      (contMDiff_regularFiberInclusion f a hf hreg) _root_.Topology.IsEmbedding.subtypeVal
      (mfderiv_regularFiberInclusion_injective f a hf hreg) (fun _ => BoundarylessManifold.isInteriorPoint)
  have he := isSmoothEmbedding_of_isLocalDiffeomorph_of_injective e.isLocalDiffeomorph e.injective
  refine ⟨γ,((IsSmoothEmbedding.of_opens V).comp incl (by simp)).comp he (by simp),?_⟩
  ext y
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨(e u).1.2.1,congrArg Subtype.val (e u).2⟩
  · rintro ⟨hy,he⟩
    have hV : y ∈ V := ⟨hy,by change dist (c.coord y) 0 < 100;rw [he,dist_zero_right];exact hz⟩
    let p : V := ⟨y,hV⟩
    have hp : f p = a := Subtype.ext he
    obtain ⟨u,hu⟩ := e.surjective (⟨p,hp⟩ : {v // f v=a})
    exact ⟨u,congrArg (fun w : {v // f v=a} => w.1.1) hu⟩

/-- In chart units, every point within distance two lies on an entire
embedded circle. Its ambient radius is bounded uniformly by the chart's
enclosure. At the center the much smaller zero-level enclosure applies. -/
theorem local_circle_through_point (c : CircleChart (𝓡 3) X) (p : X) (hp : p ∈ ball c.center 2) :
    ∃ γ : Circle → X, IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ γ ∧
      p ∈ range γ ∧ range γ = {y | y ∈ ball c.center 200 ∧ c.coord y = c.coord p} ∧
      (∀ u : Circle, dist (γ u) c.center < 102) ∧
      (∀ u v : Circle, dist (γ u) (γ v) < 204) ∧
      (p = c.center → ∀ u v : Circle, dist (γ u) (γ v) < 4) := by
  have hdom := ball_subset_ball (show (2:ℝ)≤200 by norm_num) hp
  have hcent : c.center ∈ ball c.center 200 := mem_ball_self (by norm_num)
  have hnorm : ‖c.coord p‖ < 100 := by
    have hl := c.lipschitz.dist_le_mul p hdom c.center hcent
    rw [c.coord_center,dist_zero_right] at hl
    change ‖c.coord p‖ ≤ 2*dist p c.center at hl
    linarith [(show dist p c.center<2 from hp)]
  obtain ⟨γ,hemb,he⟩ := local_circle_level_parameterized c (c.coord p) hnorm
  have hon (u : Circle) : γ u ∈ ball c.center 200 ∧ c.coord (γ u) = c.coord p := by
    change γ u ∈ {y | y ∈ ball c.center 200 ∧ c.coord y = c.coord p}
    rw [← he]
    exact mem_range_self u
  have small (u : Circle) : dist (γ u) c.center < 102 := c.enclosure _ (hon u).1 ((hon u).2 ▸ hnorm)
  refine ⟨γ,hemb,he.symm ▸ ⟨hdom,rfl⟩,he,small,?_,?_⟩
  · intro u v
    linarith [dist_triangle_right (γ u) (γ v) c.center,small u,small v]
  · rintro rfl u v
    have cen (v : Circle) : dist (γ v) c.center < 2 := c.zero_enclosure _ (hon v).1 ((hon v).2.trans c.coord_center)
    linarith [dist_triangle_right (γ u) (γ v) c.center,cen u,cen v]

/-- The image is the complete level set of a smooth submersion on an
open neighborhood of the marked point. -/
def IsCircleLevel {X : Type u} [TopologicalSpace X] [ChartedSpace E₃ X]
    (p : X) (γ : Circle → X) : Prop :=
  ∃ (U : Set X) (η : X → E₂), IsOpen U ∧ p ∈ U ∧
    ContMDiffOn (𝓡 3) 𝓘(ℝ,E₂) ∞ η U ∧
    (∀ x ∈ U, Surjective (mfderiv (𝓡 3) 𝓘(ℝ,E₂) η x)) ∧
    range γ = {x | x ∈ U ∧ η x = η p}

/-- At a selected regular point the circle is in the physical interior.
For the ordinary metric the chart enclosure has diameter at most 204 times
the local smooth scale. Its full level set contains the marked point. -/
theorem regular_region_has_small_circle (ρ : X → ℝ) (hρ : ∀ x, 0 < ρ x) (β : ℕ → ℝ)
    (U₁ U₂ : Set X) (C : CircleFamilyOn (𝓡 3) X ρ hρ β U₁ U₂)
    (p : X) (hp : p ∈ U₁ ∩ scaledSplittingStratum.{u,0} ρ hρ β 2) :
    ∃ j ∈ C.centres, ∃ γ : Circle → X, IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ γ ∧
      p ∈ range γ ∧ IsCircleLevel p γ ∧ (∀ u : Circle, dist (γ u) j < 102*ρ j) ∧
      (∀ u v : Circle, dist (γ u) (γ v) < 204*ρ j) ∧
      (p = j → ∀ u v : Circle, dist (γ u) (γ v) < 4*ρ j) := by
  obtain ⟨j,hj,covered⟩ := C.covers p hp
  have hsmall : dist p j < 2*ρ j := covered (mem_ball_self (hρ p))
  let c := C.chart j hj
  have hc := C.chart_center j hj
  let orig := mX
  let r := ρ j
  have rpos : 0 < r := hρ j
  let m := orig.rescale r⁻¹ (inv_pos.mpr rpos)
  have hnear : @dist X m.toDist p c.center < 2 := by
    rw [hc,MetricSpace.rescale_dist,inv_mul_eq_div,div_lt_iff₀ rpos]
    exact hsmall
  obtain ⟨γ,he,hpγ,hlevel,hcent,hdiam,hzero⟩ := @local_circle_through_point X m _ _ c p hnear
  refine ⟨j,hj,γ,he,hpγ,?_,?_,?_,?_⟩
  · refine ⟨_, c.coord, @isOpen_ball _ m.toPseudoMetricSpace _ _, ?_,
      c.contMDiffOn_coord, c.rank, hlevel⟩
    exact lt_trans hnear (by norm_num : (2:ℝ)<200)
  · intro u
    have h := hcent u
    rw [hc,MetricSpace.rescale_dist,inv_mul_eq_div,div_lt_iff₀ rpos] at h
    exact h
  · intro u v
    have h := hdiam u v
    rwa [MetricSpace.rescale_dist,inv_mul_eq_div,div_lt_iff₀ rpos] at h
  · intro h u v
    have h := hzero (h.trans hc.symm) u v
    rwa [MetricSpace.rescale_dist,inv_mul_eq_div,div_lt_iff₀ rpos] at h

end RicciFlowStacksProject
end

set_option autoImplicit false
noncomputable section
open Set Function Filter Metric Manifold Bundle
open DifferentialGeometry DifferentialGeometry.Geometry.Collapse GC.MetricGeometry GC.Endpoint
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open scoped ContDiff Manifold Topology ENNReal

namespace RicciFlowStacksProject
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
attribute [local instance] interiorCharted_BDRY1 interiorManifold_BDRY1
  interiorChartedT_BDRY1 interiorManifoldT_BDRY1 BoundaryStandingSequence_BSTD1.conn

/-- The first volume ratios are strictly positive and sub-Euclidean,
and the tolerance for a two-dimensional splitting is small and positive. -/
def RegularCircleThresholds (β : ℕ → ℝ) (w w' : ℝ) : Prop :=
  0 < w' ∧ w' < w ∧ w < euclideanThreeUnitBallVolume ∧ 0 < β 2 ∧ β 2 < 1/100

/-- An entire regular fiber through a marked interior point, measured by the
intrinsic distance in the original compact piece, on its own lower curvature scale. -/
def RegularCircleEstimate (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
    (g : SmoothRiemannianMetric W.model W.Carrier) (β : ℕ → ℝ)
    (w w' : ℝ) (n : ℕ) : Prop :=
  ∃ ρ : W.Carrier → ℝ, ∃ hρ : ∀ x, 0 < ρ x,
    ContMDiff W.model 𝓘(ℝ, ℝ) ∞ ρ ∧
    (∀ x, firstVolumeScale g x w / 2 < ρ x ∧ ρ x < 2 * firstVolumeScale g x w') ∧
    ∀ p : W.pieceInterior ⊤, ENNReal.ofReal 10 < distanceToBoundary W g p →
      @scaledSplittingRank.{0,0} W.Carrier (inducedMetricSpace g) ρ hρ β p.val = 2 →
      ∃ γ : Circle → W.pieceInterior ⊤, IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ γ ∧ p ∈ range γ ∧ IsCircleLevel p γ ∧
        (∀ u v : Circle, riemannianEDistOf g (γ u).val (γ v).val < ENNReal.ofReal (408 * ρ p)) ∧
        ENNReal.ofReal ((n : ℝ)*ρ p) < curvatureRadius g p

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
/-- A common choice of thresholds gives small actual level circles through
every eligible two-stratum point, on every sufficiently late member of
every sequence satisfying relative volume collapse with derivative control. -/
theorem regular_circles_from_relative_collapse (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) :
    ∃ δ₀ > 0, ∃ (β : ℕ → ℝ) (w w' : ℝ), RegularCircleThresholds β w w' ∧
      ∀ S : BoundaryStandingSequence_BSTD1 K A δ₀, ∀ᶠ n : ℕ in atTop,
        RegularCircleEstimate (S.W n) (S.g n) β w w' (n+1) := by
  obtain ⟨_, _, _, _, _, χ, _, _⟩ := exists_chainThresholds_chainE_BSTD2 K (show 0 < (1:ℝ) by norm_num)
  obtain ⟨Ex⟩ := nonempty_boundaryEarlyChoicesX_BSTD2 K hK A hA χ
  let E := Ex.toBoundaryEarlyOver_BSTD1
  let w' := E.w / (2 * (1 + 2 * E.Λ⁻¹)^3)
  have hΛ := E.Λ_pos
  have hw := E.w_pos
  have hw' : 0 < w' := by dsimp [w']; positivity
  have hw'w : w' < E.w := by
    apply div_lt_self hw
    have h : 1 ≤ (1+2*E.Λ⁻¹)^3 := one_le_pow₀ (by have := inv_pos.mpr hΛ; linarith)
    linarith
  refine ⟨_,(bdryThresholds_BSTD1 K hK A hA).δStar_pos,E.β,E.w,w',⟨hw',hw'w,E.w_lt_pi,E.β_two ▸ E.β₂_pos,E.β_two ▸ E.β₂_lt⟩,?_⟩
  intro S
  obtain ⟨V,hV,δ,_,_,htail⟩ := bdry_early_continuation_BSTD1 E S
  obtain ⟨N, hN⟩ := exists_nat_gt w'⁻¹
  filter_upwards [htail 1 one_pos 1 1 one_pos one_pos,eventually_ge_atTop N] with n hn hNn
  let m : ℝ := ((n+1:ℕ):ℝ)
  have hm1 : 1 ≤ m := by dsimp [m]; exact_mod_cast Nat.le_add_left 1 n
  have hm : 0 < m := zero_lt_one.trans_le hm1
  have hnm : m⁻¹ ≤ w' := by
    rw [inv_le_comm₀ hm hw']
    exact (le_of_lt hN).trans (by dsimp [m];exact_mod_cast Nat.le_trans hNn (Nat.le_succ n))
  obtain ⟨P,_,_,ρ,hρ,smooth,lip,window,_,_,_,_,_,_,_,hconn,ĝ,O,_,_,_,_,hcomplete,families⟩ := hn
  let _ := inducedMetricSpace ĝ
  obtain ⟨o⟩ := nonempty_interiorOrientation_BDRY5 (S.W n)
  obtain ⟨F,ranks,domains,_⟩ := families o
  refine ⟨ρ,hρ,smooth,window,?_⟩
  intro p pdist prank
  have rank' := (ranks p ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : 0 < (10:ℝ))).mpr (by norm_num : (5:ℝ)<10) |>.trans pdist)).trans prank
  obtain ⟨j,hj,γ,emb,hit,level,inside,diam,_⟩ := regular_region_has_small_circle _ _ _ _ _ F.circle p ⟨pdist,rank'⟩
  have jdist := (F.circle.centres_subset hj).1
  have same := (domains j jdist).2
  have large : 102 ≤ (2010000 + 2000000 * E.Δ + 400 * V + (E.β 1)⁻¹ + E.b⁻¹) := by
    have := E.Δ_pos; have := E.β₁_pos; have := E.b_pos; have := E.T_pos
    linarith [inv_pos.mpr E.β₁_pos,inv_pos.mpr E.b_pos]
  have inside' (u : Circle) := (inside u).trans_le (mul_le_mul_of_nonneg_right large (hρ j).le)
  have room := (inside' 1).trans_le' dist_nonneg
  obtain ⟨u₀,hu₀⟩ := hit
  have near := same p (hu₀ ▸ inside' u₀) j (mem_ball_self room)
  have l := lip p.val j.val
  rw [near,edist_dist,← ENNReal.ofReal_mul hΛ.le] at l
  have lp := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hΛ.le dist_nonneg)).mp l
  have lj : ρ j ≤ 2 * ρ p := by
    have hΔ := E.Δ_gt
    have hβ' : E.β₂ < 1 := E.β₂_lt.trans (by norm_num)
    have hΔ1 : 1 < E.Δ := lt_trans (by rw [lt_div_iff₀ E.β₂_pos]; linarith : 1 < 100 / E.β₂) hΔ
    have hΛsmall : E.Λ ≤ (1:ℝ)/204 := by
      have := E.Λ_c1
      nlinarith [mul_nonneg (sub_nonneg.mpr hΔ1.le) hΛ.le]
    have dd := hu₀ ▸ inside u₀
    have := mul_le_mul_of_nonneg_left dd.le hΛ.le
    have := mul_le_mul_of_nonneg_right hΛsmall (show 0 ≤ 102 * ρ j from mul_nonneg (by norm_num) (hρ j).le)
    linarith [neg_abs_le (ρ p.val - ρ j.val)]
  refine ⟨γ,emb,⟨u₀,hu₀⟩,level,?_,?_⟩
  · intro u v
    rw [same _ (inside' u) _ (inside' v),edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos (by norm_num) (hρ p.val))).mpr (by linarith [diam u v])
  · have hl := ofReal_two_mul_firstVolumeScale_lt_of_collapsed (S.g n) p.val hm1
        (boundaryCounterexampleRatio_mul_le S.δ₀ (Nat.le_add_left 1 n)) (S.coll n p pdist)
    have hanti := firstVolumeScale_anti_of_le (S.g n) p.val (inv_pos.mpr hm) hnm
    refine (ENNReal.ofReal_le_ofReal ?_).trans_lt hl
    have h := (window p.val).2
    change m * ρ p.val ≤ 2*m*firstVolumeScale (S.g n) p.val m⁻¹
    nlinarith [mul_le_mul_of_nonneg_left (h.le.trans (mul_le_mul_of_nonneg_left hanti (by norm_num : 0 ≤ (2:ℝ)))) hm.le]

end RicciFlowStacksProject
end

set_option autoImplicit false
noncomputable section
open Set Function Filter Metric Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology DifferentialGeometry.Topology
open GC.Endpoint GC.LongTime GC.MetricGeometry GC.Topology GC.GraphManifold
open scoped Manifold Topology ContDiff ENNReal

namespace RicciFlowStacksProject
attribute [local instance] interiorCharted_BDRY1 interiorManifold_BDRY1
  interiorChartedT_BDRY1 interiorManifoldT_BDRY1

/-- A larger gap between the local scale and the curvature radius includes
every smaller request, with precisely the same scale function and circles. -/
theorem RegularCircleEstimate.mono {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
    {g : SmoothRiemannianMetric W.model W.Carrier} {β : ℕ → ℝ} {w w' : ℝ} {k n : ℕ}
    (h : RegularCircleEstimate W g β w w' n) (hkn : k ≤ n) :
    RegularCircleEstimate W g β w w' k := by
  obtain ⟨ρ,hρ,hs,hw,h⟩ := h
  refine ⟨ρ,hρ,hs,hw,?_⟩
  intro p hp hr
  obtain ⟨γ,e,hm,level,diam,radius⟩ := h p hp hr
  exact ⟨γ,e,hm,level,diam,(ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hkn) (hρ p).le)).trans_lt radius⟩

/-- For any desired scale separation, sufficiently collapsed genuine
Riemannian pieces with cusp boundary have the regular circle conclusion. -/
theorem relative_threshold_for_regular_circles (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) :
    ∃ (β : ℕ → ℝ) (w w' : ℝ), RegularCircleThresholds β w w' ∧ ∀ k : ℕ,
      ∃ δ > 0, δ < euclideanThreeUnitBallVolume ∧
        ∀ (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
          (g : SmoothRiemannianMetric W.model W.Carrier), boundaryCollapseHypotheses W g K A δ →
            RegularCircleEstimate W g β w w' k := by
  classical
  obtain ⟨δ₀,hδ₀,β,w,w',th,tail⟩ := regular_circles_from_relative_collapse K hK A hA
  refine ⟨β,w,w',th,?_⟩
  intro k
  by_contra! fail
  let δ (n : ℕ) := boundaryCounterexampleRatio δ₀ (n+1)
  have wrong (n : ℕ) := fail (δ n) (boundaryCounterexampleRatio_pos hδ₀ (Nat.le_add_left 1 n))
    (boundaryCounterexampleRatio_lt_volume _ _)
  choose W conn g tests no using wrong
  let S : BoundaryStandingSequence_BSTD1 K A δ₀ :=
    ⟨δ₀,hδ₀,le_rfl,W,conn,g,fun n => (tests n).1.some,fun n => (tests n).2.1,fun n => (tests n).2.2⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp (tail S)
  let n := max N k
  exact no n ((hN n (le_max_left _ _)).mono ((le_max_right _ _).trans (Nat.le_succ _)))

/-- On an observed cut, retain the geometric origin of the metric on the
boundary piece. Other possibilities on this cut are a hyperbolic interior,
or a component with empty boundary. -/
def HasRegularCircleCuts {P : OrientedThreeStage.{0}} {g : P.Metric}
    {F : GC.Interface.RawSurgery P g} (s : RegularSlice F.observation)
    (β : ℕ → ℝ) (w w' : ℝ) (k : ℕ) : Prop :=
  ∀ C : ConnectedComponents s.stage.Carrier,
    ∃ D : TorusDecomposition (s.stage.toClosedOrientedManifold.component C),
      D.reconstructionAtlas.Incompressible D.reconstruction ∧
      ∀ i : Fin D.components.count,
        (∃ geometry : D.carrier.InteriorGeometry (D.components.piece i),
          isHyperbolicInteriorGeometry geometry) ∨
        (D.component i).model.boundary (D.component i).Carrier = ∅ ∨
        (let _ : ConnectedSpace (D.component i).Carrier := D.components.connected i
         ∃ h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier,
           isInducedCutMetric (s.componentMetric C) D i h ∧
           RegularCircleEstimate (D.component i) h β w w' k)

/-- For every late nonempty observation sequence in the same native flow
and every requested separation, the actual incompressible cuts can be made
so that all their collapsed boundary pieces have the small regular fibers. -/
theorem observed_regular_circle_cuts {P : OrientedThreeStage.{0}} {g : P.Metric}
    (F : GC.Interface.RawSurgery P g) (K : ℕ) (hK : 10 ≤ K) (tests : hasLateSequenceTests F K)
    (slices : ℕ → RegularSlice F.observation) (late : ∀ j : ℕ, (j : ℝ) < (slices j).time)
    (nonempty : ∀ j, Nonempty (slices j).stage.Carrier) :
    ∃ (β : ℕ → ℝ) (w w' : ℝ), RegularCircleThresholds β w w' ∧ ∀ k : ℕ,
      ∀ᶠ n : ℕ in atTop, HasRegularCircleCuts (F:=F) (slices n) β w w' k := by
  obtain ⟨A,hA,tail⟩ := tests slices late nonempty
  obtain ⟨β,w,w',th,threshold⟩ := relative_threshold_for_regular_circles K hK A hA
  refine ⟨β,w,w',th,?_⟩
  intro k
  obtain ⟨δ,hδ,hδ',apply⟩ := threshold k
  obtain ⟨N,hN⟩ := tail δ hδ hδ'
  filter_upwards [eventually_ge_atTop N] with n hn
  intro C
  obtain ⟨D,⟨pieces⟩,inc⟩ := hN n hn C
  refine ⟨D,hasExteriorAreaObstructionAfter_iff.mp inc.toObstruction,?_⟩
  intro i
  let _ : ConnectedSpace (D.component i).Carrier := D.components.connected i
  cases pieces i with
  | hyperbolic h h' => exact Or.inl ⟨h,h'⟩
  | nonnegative _ _ closed _ => exact Or.inr (Or.inl closed)
  | collapsed h induced collapse =>
    obtain closed | relative := collapse
    · exact Or.inr (Or.inl closed.1)
    · exact Or.inr (Or.inr ⟨h,induced,apply _ h relative⟩)

/-- A flow with surgery starting from the prescribed initial metric has
the measured regular-circle conclusion. The theorem ranges over its
genuinely late nonempty observations. -/
theorem exists_surgery_with_regular_circle_cuts (P : OrientedThreeStage.{0}) (g : P.Metric)
    (K : ℕ) (hK : 20 ≤ K) :
    ∃ F : GC.Interface.RawSurgery P g,
      ∀ slices : ℕ → RegularSlice F.observation, (∀ n : ℕ, (n : ℝ) < (slices n).time) →
      (∀ n, Nonempty (slices n).stage.Carrier) →
      ∃ (β : ℕ → ℝ) (w w' : ℝ), RegularCircleThresholds β w w' ∧ ∀ k : ℕ,
        ∀ᶠ n : ℕ in atTop, HasRegularCircleCuts (F:=F) (slices n) β w w' k := by
  obtain ⟨_,F,_,_,_,_,tests⟩ := Ch11.exists_surgery_with_late_sequence_tests_C11R
    exists_surgery_with_decaying_accuracy_enhanced P g K hK
  exact ⟨F,observed_regular_circle_cuts F K (by omega) tests⟩

end RicciFlowStacksProject
end

#print axioms RicciFlowStacksProject.local_circle_level_parameterized
#print axioms RicciFlowStacksProject.local_circle_through_point
#print axioms RicciFlowStacksProject.IsCircleLevel
#print axioms RicciFlowStacksProject.regular_region_has_small_circle
#print axioms RicciFlowStacksProject.RegularCircleThresholds
#print axioms RicciFlowStacksProject.RegularCircleEstimate
#print axioms RicciFlowStacksProject.regular_circles_from_relative_collapse
#print axioms RicciFlowStacksProject.RegularCircleEstimate.mono
#print axioms RicciFlowStacksProject.relative_threshold_for_regular_circles
#print axioms RicciFlowStacksProject.HasRegularCircleCuts
#print axioms RicciFlowStacksProject.observed_regular_circle_cuts
#print axioms RicciFlowStacksProject.exists_surgery_with_regular_circle_cuts
