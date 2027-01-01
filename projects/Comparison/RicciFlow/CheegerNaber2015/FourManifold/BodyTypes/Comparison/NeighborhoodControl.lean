import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.Comparison.CollisionWindow

/-! Uniform injectivity and coverage of the ambient comparison on the whole body neighborhood. -/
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

/-- The union of open chart windows of the given parameter radius. -/
def bodyWindow {X : Type*} [TopologicalSpace X] (φ : J → OpenPartialHomeomorph (Euc n) X)
    (u : ℝ) : Set X := ⋃ j, φ j '' ball 0 u

omit [Fintype J] in
theorem isOpen_bodyWindow {X : Type*} [TopologicalSpace X] (φ : J → OpenPartialHomeomorph (Euc n) X)
    {u : ℝ} (h : ∀ j, ball 0 u ⊆ (φ j).source) : IsOpen (bodyWindow φ u) :=
  isOpen_iUnion fun j => (φ j).isOpen_image_of_subset_source isOpen_ball (h j)

/-- Cross projected coordinates converge uniformly to the identity on each fixed smaller
parameter disk. Their restrictions to the disk are injective and have invertible differentials. -/
theorem IsConvergentBodyAtlas.eventually_window_coordinate_control
    (h : IsConvergentBodyAtlas g x φ r s b β) (a : J) (l : List J)
    {v ε : ℝ} (hv : v < min s b.rIn) (hε : 0 < ε) {κ τ : ℕ → ℕ}
    (hκ : Tendsto κ atTop atTop) (hτ : Tendsto τ atTop atTop) :
    let F (i : ℕ) := bodyChartMap (fun j => φ j i) r b
    let P (i : ℕ) := bodyProjectionComposite (fun j => φ j i) r b β l
    let q (i : ℕ) := bodyReadout a ∘ P (τ i) ∘ F (κ i) ∘ φ a (κ i)
    ∀ᶠ i in atTop, (∀ z ∈ closedBall (0 : Euc n) v, dist (q i z) z < ε) ∧
      InjOn (q i) (closedBall 0 v) ∧
      ∀ z ∈ closedBall (0 : Euc n) v, Bijective (fderiv ℝ (q i) z) := by
  let F (i : ℕ) := bodyChartMap (fun j => φ j i) r b
  let P (i : ℕ) := bodyProjectionComposite (fun j => φ j i) r b β l
  let q (i : ℕ) := bodyReadout a ∘ P (τ i) ∘ F (κ i) ∘ φ a (κ i)
  have hjet := h.cross_readout_chart a l (min_le_left ..) (min_le_right ..) hκ hτ
  have hcl := hjet.eventually_close_id (isCompact_closedBall _ _) (closedBall_subset_ball hv)
    (lt_min hε (by norm_num : (0:ℝ) < 1/2))
  filter_upwards [hcl] with i hi
  refine ⟨fun z hz => (hi z hz).1.trans_le (min_le_left ..),
    injectiveOn_and_bijective_fderiv_of_close_id (convex_closedBall _ _) (fun z hz => ?_)
      (fun z hz => (hi z hz).2.le.trans (min_le_right ..))⟩
  have hs := (((h.projection l).smooth (τ i)).comp ((h.sheet a).smooth (κ i)) (mapsTo_univ ..))
  have hmem := isOpen_ball.mem_nhds (closedBall_subset_ball (hv.trans_le (min_le_left ..)) hz)
  have hs' := ((bodyReadout_smooth a).contDiffOn.comp hs (mapsTo_univ ..)).contDiffAt hmem
  exact hs'.differentiableAt (by simp)

/-- The comparison of the whole original moving body with the other original body is
injective on the union of all smaller source windows, including across overlapping charts. -/
theorem IsConvergentBodyAtlas.eventually_injective_window_projection
    (h : IsConvergentBodyAtlas g x φ r s b β) (l : List J) {u v : ℝ}
    (hu : u < v) (hv : v < min s b.rIn) {κ τ : ℕ → ℕ} (hκ : Tendsto κ atTop atTop)
    (hτ : Tendsto τ atTop atTop) :
    let F (i : ℕ) := bodyChartMap (fun j => φ j i) r b
    let P (i : ℕ) := bodyProjectionComposite (fun j => φ j i) r b β l
    ∀ᶠ i in atTop, InjOn (P (τ i) ∘ F (κ i)) (bodyWindow (fun j => φ j (κ i)) u) := by
  have hrow (j : J) := h.eventually_window_coordinate_control j l hv (by norm_num : (0:ℝ) < 1) hκ hτ
  have hcoll (a d : J) := h.eventually_collision_in_window a d l
    (hu.trans (hv.trans_le (min_le_left ..))) (hu.trans (hv.trans_le (min_le_right ..))).le hu hκ hτ
  have hj := Filter.eventually_all.mpr hrow
  have hc := Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr (hcoll a)
  filter_upwards [hj,hc] with i hi hcol y hy y' hy' he
  obtain ⟨a,z,hz,rfl⟩ := mem_iUnion.mp hy
  obtain ⟨d,w,hw,rfl⟩ := mem_iUnion.mp hy'
  obtain ⟨v',hv',hev⟩ := hcol a d z (ball_subset_closedBall hz) w (ball_subset_closedBall hw) he
  rw [← hev] at he ⊢
  have he' := congrArg (bodyReadout a) he
  have hz' := (hi a).2.1 (ball_subset_closedBall (ball_subset_ball hu.le hz))
    (ball_subset_closedBall hv') he'
  rw [hz']

end DifferentialGeometry.FourManifold
