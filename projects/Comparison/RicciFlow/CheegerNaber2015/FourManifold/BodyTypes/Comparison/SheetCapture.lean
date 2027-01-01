import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.Comparison.ConvergentAtlas

/-! Exact capture of an original smooth body sheet by the other body's ambient projection. -/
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

/-- On a closed central chart window, the ambient map into the other body lands exactly
on its corresponding chart. Its inverse coordinate is given by the common smooth readout. -/
theorem IsConvergentBodyAtlas.eventually_cross_projection_on_sheet
    (h : IsConvergentBodyAtlas g x φ r s b β) (a : J) (l : List J) (ha : a ∈ l)
    {t : ℝ} (ht : t < s) (hb : t ≤ b.rIn) (hβ : t < β.rIn) {κ τ : ℕ → ℕ}
    (hκ : Tendsto κ atTop atTop) (hτ : Tendsto τ atTop atTop) :
    let F (i : ℕ) := bodyChartMap (fun j => φ j i) r b
    let P (i : ℕ) := bodyProjectionComposite (fun j => φ j i) r b β l
    ∀ᶠ i in atTop, ∀ z ∈ closedBall (0 : Euc n) t,
      let w := P (τ i) (F (κ i) (φ a (κ i) z))
      w = F (τ i) (φ a (τ i) (bodyReadout a w)) := by
  let F (i : ℕ) := bodyChartMap (fun j => φ j i) r b
  let P (l : List J) (i : ℕ) := bodyProjectionComposite (fun j => φ j i) r b β l
  obtain ⟨G,hG⟩ := (h.sheet a).jets
  apply Metric.eventually_forall_of_compact_moving (isCompact_closedBall _ _)
  intro σ hσ z hz y hy hzy
  let K := κ ∘ σ
  let T := τ ∘ σ
  let w (l : List J) (i : ℕ) := P l (T i) (F (K i) (φ a (K i) (z i)))
  have hK := hκ.comp hσ.tendsto_atTop
  have hT := hτ.comp hσ.tendsto_atTop
  have hwin := closedBall_subset_ball ht hy
  have hconv (L : List J) : Tendsto (w L) atTop (𝓝 (G y).1) := by
    have hc := hG.cross_projection (h.projection L) isOpen_ball
      (fun i => ((h.sheet a).smooth i).differentiableOn (by simp))
      (fun i z => (bodyProjectionComposite_properties (fun j => h.chart j i) b β h.bump_inside
        (h.cutoff_inside.trans h.window_inside) L).2.1 (φ a i z)) hK hT
    exact (hc y hwin z hzy id tendsto_id).fst_nhds
  have hg : (G y).1 a = (y,1) := by
    have hc := (continuous_apply a).continuousAt.tendsto.comp
      (hG y hwin (fun _ => y) tendsto_const_nhds id tendsto_id).fst_nhds
    apply tendsto_nhds_unique_of_eventuallyEq hc tendsto_const_nhds
    exact Eventually.of_forall fun i => bodyChartMap_coord (fun j => h.chart j i) b h.bump_inside
      (closedBall_subset_closedBall hb hy)
  have hread : bodyReadout a (G y).1 = y := bodyReadout_of_unit_block hg
  have hwt (L : List J) : ∀ᶠ i in atTop, 3 / 4 < (w L i a).2 := by
    have hc := (continuous_snd.comp (continuous_apply a)).continuousAt.tendsto.comp (hconv L)
    have hv : (3 / 4 : ℝ) < ((G y).1 a).2 := by rw [hg]; norm_num
    exact hc.eventually_const_lt hv
  have hcoord (L : List J) : ∀ᶠ i in atTop, bodyReadout a (w L i) ∈ ball 0 β.rIn := by
    have hc := (bodyReadout_smooth a).continuous.continuousAt.tendsto.comp (hconv L)
    rw [hread] at hc
    exact hc.eventually (isOpen_ball.mem_nhds (closedBall_subset_ball hβ hy))
  have hmem : ∀ L : List J, a ∈ L → ∀ᶠ i in atTop, w L i ∈ range (F (T i)) := by
    intro L
    induction L with
    | nil => simp
    | cons j L ih =>
      intro he
      rcases List.mem_cons.mp he with he | he
      · subst j
        filter_upwards [hwt L,hcoord L] with i hi hq
        change bodyChartProjection _ r b β a (w L i) ∈ range (F (T i))
        rw [bodyChartProjection_collapse _ r b β a (w L i) hi.le (ball_subset_closedBall hq)]
        exact mem_range_self _
      · filter_upwards [ih he] with i hi
        obtain ⟨p,hp⟩ := hi
        change bodyChartProjection _ r b β j (w L i) ∈ range (F (T i))
        rw [← hp,bodyChartProjection_fix (fun k => h.chart k (T i))]
        exact mem_range_self _
  filter_upwards [hmem l ha,hwt l] with i hi hw
  obtain ⟨p,hp⟩ := hi
  obtain ⟨q,_,hφq,hq⟩ := bodyReadout_image (fun j => h.chart j (T i)) b a p
    (by change 1 / 2 < (F (T i) p a).2; rw [hp]; linarith)
  change w l i = F (T i) (φ a (T i) (bodyReadout a (w l i)))
  rw [← hp,hq,hφq]

end DifferentialGeometry.FourManifold
