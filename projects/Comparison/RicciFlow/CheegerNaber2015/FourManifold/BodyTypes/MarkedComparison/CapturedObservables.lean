import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.MarkedComparison.RetainedMap

/-! Uniform comparison of genuine scalar observables under the retained smooth body transfer. -/
noncomputable section
open Set Filter Function Metric Manifold TopologicalSpace
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.HarmonicRadius
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u

/-- A buffered disk in each target chart lies in the image of the original body transfer. -/
theorem bodyWindow_subset_transfer_image {n : ℕ} {M N J : Type*}
    [TopologicalSpace M] [TopologicalSpace N] (φ : J → OpenPartialHomeomorph (Euc n) M)
    (ψ : J → OpenPartialHomeomorph (Euc n) N) (T : M → N) (q : J → Euc n → Euc n)
    {u α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) (hu : α + 2 * ε < u)
    (hq : ∀ a, ContinuousOn (q a) (ball 0 u))
    (hT : ∀ a z, z ∈ ball 0 u → T (φ a z) = ψ a (q a z) ∧ dist (q a z) z < ε) :
    bodyWindow ψ α ⊆ T '' bodyWindow φ u := by
  let d := α + ε
  have hdu : d < u := by dsimp [d]; linarith
  intro p hp
  obtain ⟨j,w,hw,rfl⟩ := mem_iUnion.mp hp
  have hfd := closedBall_subset_chart_image_of_close_id (f := q j) (ε := ε)
    (show 0 < d by dsimp [d]; positivity) ((hq j).mono (closedBall_subset_ball hdu))
    (fun z hz => (hT j z (closedBall_subset_ball hdu hz)).2.le)
  obtain ⟨z,hz,he⟩ := hfd (by simpa only [d,add_sub_cancel_right] using ball_subset_closedBall hw)
  have hz' := closedBall_subset_ball hdu hz
  exact ⟨φ j z,mem_iUnion.mpr ⟨j,mem_image_of_mem _ hz'⟩,(hT j z hz').1.trans (congrArg _ he)⟩

/-- One original smooth transfer captures every target core window and compares the original
markings in C¹ in every overlapping source chart. The derivative is that of the actual transported
function. -/
theorem IsConvergentBodyAtlas.eventually_transfer_observables {n : ℕ} {M : ℕ → Type u}
    [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, Nonempty (M i)]
    {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)} {J : Type*} [Fintype J]
    {x : J → ∀ i, M i} {φ : J → ∀ i, OpenPartialHomeomorph (Euc n) (M i)}
    {r s : ℝ} {b β : ContDiffBump (0 : Euc n)} (h : IsConvergentBodyAtlas g x φ r s b β)
    (l : List J) (hl : ∀ j, j ∈ l) {α u v ε γ : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (hag : α + 2 * ε < u) (hu : u + ε < b.rIn) (huv : u < v) (hv : v < min s b.rIn)
    (hβ : u < β.rIn) (hγ : 0 < γ) (f : ∀ i, M i → ℝ)
    (hf : ∀ a, HasSmoothJetLimit (fun i => f i ∘ φ a i) (ball 0 s))
    {κ τ : ℕ → ℕ} (hκ : Tendsto κ atTop atTop) (hτ : Tendsto τ atTop atTop) :
    let U (i : ℕ) := bodyWindow (fun j => φ j i) u
    let T (i : ℕ) := bodyTransfer (fun j => φ j (κ i)) (fun j => φ j (τ i)) r b β l
    ∀ᶠ i in atTop, InjOn (T i) (U (κ i)) ∧ IsLocalDiffeomorphOn (𝓡 n) (𝓡 n) ∞ (T i) (U (κ i)) ∧
      bodyWindow (fun j => φ j (τ i)) α ⊆ T i '' U (κ i) ∧
      ∀ a z, z ∈ ball 0 u → |f (τ i) (T i (φ a (κ i) z)) - f (κ i) (φ a (κ i) z)| < γ ∧
        ‖fderiv ℝ (f (τ i) ∘ T i ∘ φ a (κ i)) z - fderiv ℝ (f (κ i) ∘ φ a (κ i)) z‖ < γ := by
  let F (i : ℕ) := bodyChartMap (fun j => φ j i) r b
  let P (i : ℕ) := bodyProjectionComposite (fun j => φ j i) r b β l
  let q (i : ℕ) (j : J) := bodyReadout j ∘ P (τ i) ∘ F (κ i) ∘ φ j (κ i)
  let T (i : ℕ) := bodyTransfer (fun j => φ j (κ i)) (fun j => φ j (τ i)) r b β l
  have hsub := huv.trans (hv.trans_le (min_le_left ..))
  have hobs := Filter.eventually_all.mpr fun j => h.eventually_cross_observable j l (hf j)
    hκ hτ (huv.trans hv) hγ
  filter_upwards [h.eventually_transfer_formula l hl hε hu huv hv hβ hκ hτ,hobs] with i hi hj
  obtain ⟨hinj,hloc,hT⟩ := hi
  refine ⟨hinj,hloc,bodyWindow_subset_transfer_image _ _ (T i) (q i) hα hε hag (fun a => ?_) hT,
    fun a z hz => ?_⟩
  · have hs := ((h.projection l).smooth (τ i)).comp ((h.sheet a).smooth (κ i)) (mapsTo_univ ..)
    exact (((bodyReadout_smooth a).contDiffOn.comp hs (mapsTo_univ ..)).mono
      (ball_subset_ball hsub.le)).continuousOn
  · have he : f (τ i) ∘ T i ∘ φ a (κ i) =ᶠ[𝓝 z] f (τ i) ∘ φ a (τ i) ∘ q i a := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw using congrArg (f (τ i)) (hT a w hw).1
    have hj' := hj a z (ball_subset_closedBall hz)
    change |f (τ i) (T i (φ a (κ i) z)) - f (κ i) (φ a (κ i) z)| < γ ∧
      ‖fderiv ℝ (f (τ i) ∘ T i ∘ φ a (κ i)) z - fderiv ℝ (f (κ i) ∘ φ a (κ i)) z‖ < γ
    have he' : T i (φ a (κ i) z) = φ a (τ i) (q i a z) := (hT a z hz).1
    rw [he',he.fderiv_eq]
    exact hj'

end DifferentialGeometry.FourManifold
