import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.Comparison.CoordinateControl

/-! Coincident projected body points must belong to one common source chart window. -/
noncomputable section
open Set Metric Filter Function Manifold
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.HarmonicRadius
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u
variable {n : ℕ} {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
  [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
  {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)} {J : Type*} [Fintype J]
  {x : J → ∀ i, M i} {φ : J → ∀ i, OpenPartialHomeomorph (Euc n) (M i)}
  {r s : ℝ} {b β : ContDiffBump (0 : Euc n)}

/-- A possible collision between two distinct sheets is detected in a single, slightly
larger original chart. This controls injectivity across changes of chart. -/
theorem IsConvergentBodyAtlas.eventually_collision_in_window
    (h : IsConvergentBodyAtlas g x φ r s b β) (a d : J) (l : List J)
    {u v : ℝ} (hu : u < s) (hb : u ≤ b.rIn) (hv : u < v) {κ τ : ℕ → ℕ}
    (hκ : Tendsto κ atTop atTop) (hτ : Tendsto τ atTop atTop) :
    let F (i : ℕ) := bodyChartMap (fun j => φ j i) r b
    let P (i : ℕ) := bodyProjectionComposite (fun j => φ j i) r b β l
    ∀ᶠ i in atTop, ∀ z ∈ closedBall (0 : Euc n) u, ∀ w ∈ closedBall (0 : Euc n) u,
      P (τ i) (F (κ i) (φ a (κ i) z)) = P (τ i) (F (κ i) (φ d (κ i) w)) →
      φ d (κ i) w ∈ φ a (κ i) '' ball 0 v := by
  let F (i : ℕ) := bodyChartMap (fun j => φ j i) r b
  let P (i : ℕ) := bodyProjectionComposite (fun j => φ j i) r b β l
  let D := closedBall (0 : Euc n) u
  let A (i : ℕ) (z : Euc n × Euc n) := P (τ i) (F (κ i) (φ a (κ i) z.1)) =
    P (τ i) (F (κ i) (φ d (κ i) z.2)) → φ d (κ i) z.2 ∈ φ a (κ i) '' ball 0 v
  suffices H : ∀ᶠ i in atTop, ∀ z ∈ D ×ˢ D, A i z by
    exact H.mono fun i hi z hz w hw => hi (z,w) ⟨hz,hw⟩
  apply Metric.eventually_forall_of_compact_moving ((isCompact_closedBall _ _).prod
    (isCompact_closedBall _ _))
  intro σ hσ z hz y hy hzy
  choose G hG using fun a => (h.sheet a).jets
  have hcross (j : J) := (hG j).cross_projection (h.projection l) isOpen_ball
    (fun i => ((h.sheet j).smooth i).differentiableOn (by simp))
    (fun i z => (bodyProjectionComposite_properties (fun k => h.chart k i) b β h.bump_inside
      (h.cutoff_inside.trans h.window_inside) l).2.1 (φ j i z)) hκ hτ
  have hy₁ := closedBall_subset_ball hu hy.1
  have hy₂ := closedBall_subset_ball hu hy.2
  have ha := (hcross a y.1 hy₁ _ hzy.fst_nhds σ hσ.tendsto_atTop).fst_nhds
  have hd := (hcross d y.2 hy₂ _ hzy.snd_nhds σ hσ.tendsto_atTop).fst_nhds
  by_cases he : (G a y.1).1 = (G d y.2).1
  · have hslot : (G a y.1).1 a = (y.1,1) := by
      have ht := (continuous_apply a).continuousAt.tendsto.comp
        (hG a y.1 hy₁ (fun _ => y.1) tendsto_const_nhds id tendsto_id).fst_nhds
      apply tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds
      exact Eventually.of_forall fun i => bodyChartMap_coord (fun j => h.chart j i) b h.bump_inside
        (closedBall_subset_closedBall hb hy.1)
    rw [he] at hslot
    have hd' := (hG d y.2 hy₂ _ hzy.snd_nhds (κ ∘ σ) (hκ.comp hσ.tendsto_atTop)).fst_nhds
    have hwt := (continuous_snd.comp (continuous_apply a)).continuousAt.tendsto.comp hd'
    have hrd := (bodyReadout_smooth a).continuous.continuousAt.tendsto.comp hd'
    rw [bodyReadout_of_unit_block hslot] at hrd
    have hgt : (1 / 2 : ℝ) < ((G d y.2).1 a).2 := by rw [hslot]; norm_num
    filter_upwards [hwt.eventually_const_lt hgt,
      hrd.eventually (isOpen_ball.mem_nhds (closedBall_subset_ball hv hy.1))] with i hi hq _
    obtain ⟨q,_,hq',hread⟩ := bodyReadout_image (fun j => h.chart j (κ (σ i))) b a
      (φ d (κ (σ i)) (z i).2) hi
    exact ⟨q,hread ▸ hq,hq'⟩
  · have hpos := (ha.dist hd).eventually_const_lt (dist_pos.mpr he)
    filter_upwards [hpos] with i hi hbad
    exact ((dist_pos.mp hi) hbad).elim

end DifferentialGeometry.FourManifold
