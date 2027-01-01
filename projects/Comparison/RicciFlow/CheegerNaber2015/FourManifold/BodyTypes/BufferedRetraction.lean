import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.Retraction
import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.ChartCompactness

/-! A common finite composition of chart projections retracts a neighborhood of each body. -/
noncomputable section
open Set Metric Filter Function Manifold
open scoped ContDiff Manifold Topology
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.HarmonicRadius
variable {n : ℕ} {J M : Type*} [Fintype J] [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {g : SmoothRiemannianMetric (𝓡 n) M}
    {x : J → M} {r : ℝ} {φ : J → OpenPartialHomeomorph (Coordinates n) M}
local notation "E" => Coordinates n
local notation "V" => J → Coordinates n × ℝ

/-- The ordered list is external, and hence may be fixed for a sequence of body charts.
Each projection fixes the full image and collapses the neighborhood of its own sheet. -/
def bodyProjectionComposite (φ : J → OpenPartialHomeomorph E M) (r : ℝ)
    (b β : ContDiffBump (0 : E)) (l : List J) : V → V :=
  l.foldr (fun j f => bodyChartProjection φ r b β j ∘ f) id

theorem bodyProjectionComposite_properties (h : ∀ j, IsChart g (x j) r (φ j))
    (b β : ContDiffBump (0 : E)) (hb : b.rOut < r) (hβ : β.rOut < r) (l : List J) :
    let F := bodyChartMap φ r b
    let P := bodyProjectionComposite φ r b β l
    ContDiff ℝ ∞ P ∧ (∀ y, P (F y) = F y) ∧ ∀ j ∈ l, ∀ z ∈ ball 0 (min b.rIn β.rIn),
      ∀ᶠ v in 𝓝 (F (φ j z)), P v ∈ range F := by
  let F := bodyChartMap φ r b
  let P := bodyProjectionComposite φ r b β
  have hfix j {w : V} (hw : w ∈ range F) : bodyChartProjection φ r b β j w = w := by
    obtain ⟨y,rfl⟩ := hw
    exact bodyChartProjection_fix h b β j y
  induction l with
  | nil => exact ⟨contDiff_id,fun _ => rfl,by simp⟩
  | cons k l ih =>
    obtain ⟨hPs,hPi,hPk⟩ := ih
    change ∀ y, P l (F y) = F y at hPi
    refine ⟨(bodyChartProjection_smooth h b β hb hβ k).comp hPs,fun y => ?_,fun j hj z hz => ?_⟩
    · change bodyChartProjection φ r b β k (P l (F y)) = F y
      rw [hPi,bodyChartProjection_fix h]
    rcases List.mem_cons.mp hj with hequal | hj
    · subst j
      let a := F (φ k z)
      have hv : a k = (z,1) := bodyChartMap_coord h b hb
        (ball_subset_closedBall ((ball_subset_ball (min_le_left ..)) hz))
      have ha : bodyReadout k a = z := bodyReadout_of_unit_block hv
      have hp : Tendsto (P l) (𝓝 a) (𝓝 a) := by
        have ht : Tendsto (P l) (𝓝 a) (𝓝 (P l (F (φ k z)))) := hPs.continuous.continuousAt
        rwa [hPi] at ht
      have hg : ∀ᶠ w in 𝓝 a, 3 / 4 < (w k).2 := by
        have hc : Continuous (fun w : V => (w k).2) := continuous_snd.comp (continuous_apply k)
        apply hc.continuousAt.eventually_const_lt
        change (3 / 4 : ℝ) < (a k).2
        rw [hv]
        norm_num
      have hu : ∀ᶠ w in 𝓝 a, bodyReadout k w ∈ ball (0 : E) β.rIn :=
        (bodyReadout_smooth k).continuous.continuousAt
          (isOpen_ball.mem_nhds (ha ▸ ((ball_subset_ball (min_le_right ..)) hz)))
      filter_upwards [hp.eventually hg,hp.eventually hu] with v hvg hvu
      change bodyChartProjection φ r b β k (P l v) ∈ range F
      rw [bodyChartProjection_collapse _ _ _ _ _ _ hvg.le (ball_subset_closedBall hvu)]
      exact mem_range_self _
    · filter_upwards [hPk j hj z hz] with v hv
      change bodyChartProjection φ r b β k (P l v) ∈ range F
      rw [hfix k hv]
      exact hv

/-- There is one smooth ambient retraction for the entire open covered neighborhood, with
an explicit formula using only the ordered chart blocks. -/
theorem exists_body_projection_neighborhood (h : ∀ j, IsChart g (x j) r (φ j))
    (b β : ContDiffBump (0 : E)) (hb : b.rOut < r) (hβ : β.rOut < r)
    (l : List J) (hl : ∀ j, j ∈ l) :
    let F := bodyChartMap φ r b
    let P := bodyProjectionComposite φ r b β l
    ∃ U : Set V, IsOpen U ∧ F '' (⋃ j, φ j '' ball 0 (min b.rIn β.rIn)) ⊆ U ∧
      MapsTo P U (range F) ∧ (∀ y, P (F y) = F y) ∧ ContDiff ℝ ∞ P := by
  obtain ⟨hs,hfix,hcollapse⟩ := bodyProjectionComposite_properties h b β hb hβ l
  exact ⟨interior _,isOpen_interior,by
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨j,z,hz,rfl⟩ := mem_iUnion.mp hy
    exact mem_interior_iff_mem_nhds.mpr (hcollapse j (hl j) z hz),fun _ hw =>
      (interior_subset (s := {v | bodyProjectionComposite φ r b β l v ∈
        range (bodyChartMap φ r b)})) hw,
    hfix,hs⟩

end DifferentialGeometry.FourManifold
