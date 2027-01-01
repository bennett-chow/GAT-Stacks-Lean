import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.Comparison.OpenBody
import DifferentialGeometry.Topology.Manifold.InverseFunction

/-! Smooth diffeomorphisms of original body regions from ambient projection estimates. -/
noncomputable section
open Set Metric Filter Function Manifold TopologicalSpace
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Topology (isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv)
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- A smooth comparison with accurate values, nonsingular coordinate derivatives and exact
sheet capture gives a common smooth open body type on the two original manifolds. -/
theorem exists_diffeomorph_to_reference_window {n : ℕ} {M N J : Type*}
    [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    [TopologicalSpace N] [ChartedSpace (Euc n) N] [IsManifold (𝓡 n) ∞ N] [Nonempty N]
    {g : SmoothRiemannianMetric (𝓡 n) M} {g' : SmoothRiemannianMetric (𝓡 n) N}
    {x : J → M} {y : J → N} (φ : J → OpenPartialHomeomorph (Euc n) M)
    (ψ : J → OpenPartialHomeomorph (Euc n) N) {r : ℝ}
    (hφ : ∀ j, IsChart g (x j) r (φ j)) (hψ : ∀ j, IsChart g' (y j) r (ψ j))
    (b : ContDiffBump (0 : Euc n)) (hb : b.rOut < r)
    {α m u ε : ℝ} (hm : 0 < m) (hmu : m < u) (hε : 0 < ε)
    (hα : α + ε ≤ m) (hmε : m + 2 * ε ≤ u) (hu : u + ε < b.rIn)
    (Q : M → (J → Euc n × ℝ)) (hinj : InjOn Q (bodyWindow φ u))
    (q : J → Euc n → Euc n) (hq : ∀ j, ContDiffOn ℝ ∞ (q j) (ball 0 u))
    (hclose : ∀ j z, z ∈ ball 0 u → dist (q j z) z < ε)
    (hbij : ∀ j z, z ∈ ball 0 u → Bijective (fderiv ℝ (q j) z))
    (hsheet : ∀ j z, z ∈ ball 0 u → Q (φ j z) = bodyChartMap ψ r b (ψ j (q j z))) :
    let V : Opens N := ⟨bodyWindow ψ m,isOpen_bodyWindow ψ fun j =>
      (ball_subset_ball (show m ≤ r by linarith [b.rIn_lt_rOut])).trans (hψ j).source_subset⟩
    ∃ W : Opens M, bodyWindow φ α ⊆ W ∧ (W : Set M) ⊆ bodyWindow φ u ∧
      Nonempty (W ≃ₘ⟮𝓡 n, 𝓡 n⟯ V) := by
  let F := bodyChartMap ψ r b
  let U : Opens M := ⟨bodyWindow φ u,isOpen_bodyWindow φ fun j =>
    (ball_subset_ball (show u ≤ r by linarith [b.rIn_lt_rOut])).trans (hφ j).source_subset⟩
  let V : Opens N := ⟨bodyWindow ψ m,isOpen_bodyWindow ψ fun j =>
    (ball_subset_ball (show m ≤ r by linarith [b.rIn_lt_rOut])).trans (hψ j).source_subset⟩
  let S := ⋃ j, ψ j '' closedBall 0 b.rIn
  let T := invFunOn F S ∘ Q
  have hqb (j : J) {z : Euc n} (hz : z ∈ ball 0 u) : ‖q j z‖ < ‖z‖ + ε := by
    have hh := norm_le_norm_add_norm_sub' (q j z) z
    have hd := hclose j z hz
    rw [dist_eq_norm] at hd
    linarith
  have hmem (j : J) {z : Euc n} (hz : z ∈ ball 0 u) : q j z ∈ ball 0 b.rIn := by
    rw [mem_ball_zero_iff] at hz ⊢
    linarith [hqb j (mem_ball_zero_iff.mpr hz)]
  have hT (j : J) {z : Euc n} (hz : z ∈ ball 0 u) : T (φ j z) = ψ j (q j z) := by
    dsimp only [T,comp_apply]
    rw [hsheet j z hz]
    exact (bodyChartMap_injOn hψ b hb).leftInvOn_invFunOn
      (mem_iUnion.mpr ⟨j,mem_image_of_mem _ (ball_subset_closedBall (hmem j hz))⟩)
  have hrecover (p : M) (hp : p ∈ U) : F (T p) = Q p := by
    obtain ⟨j,z,hz,rfl⟩ := mem_iUnion.mp hp
    rw [hT j hz]
    exact (hsheet j z hz).symm
  have hloc : IsLocalDiffeomorphOn (𝓡 n) (𝓡 n) ∞ T U := by
    rintro ⟨p,hp⟩
    obtain ⟨j,z,hz,rfl⟩ := mem_iUnion.mp hp
    have hqz := (ball_subset_ball (b.rIn_lt_rOut.trans hb).le) (hmem j hz)
    have hqc : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ (q j) z := by
      apply isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv isOpen_ball hz
        (hq j).contMDiffOn
      rw [mfderiv_eq_fderiv]
      exact ⟨(LinearEquiv.ofBijective _ (hbij j z hz)).toContinuousLinearEquiv,rfl⟩
    have ht := hqc.comp (K := 𝓡 n) (P := N) (harmonic_chart_local_diffeomorph (hψ j) hqz).1
    have ht' : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ (T ∘ φ j) z :=
      DifferentialGeometry.IsLocalDiffeomorphAt.of_eventuallyEq (by
        filter_upwards [isOpen_ball.mem_nhds hz] with z' hz' using hT j hz') ht
    exact isLocalDiffeomorphAt_of_comp (f := (φ j : Euc n → M)) (g := T) (x := z) ht'
      (harmonic_chart_local_diffeomorph (hφ j)
        (ball_subset_ball (by linarith [b.rIn_lt_rOut] : u ≤ r) hz)).1
  apply exists_open_body_of_local_comparison T U V
    (iUnion_mono fun j => image_mono (ball_subset_ball (by linarith : α ≤ u))) hloc
    (fun p hp p' hp' he => hinj hp hp' ((hrecover p hp).symm.trans ((congrArg F he).trans
      (hrecover p' hp'))))
  · rintro p hp
    obtain ⟨j,z,hz,rfl⟩ := mem_iUnion.mp hp
    have hz' := ball_subset_ball (by linarith : α ≤ u) hz
    rw [hT j hz']
    exact mem_iUnion.mpr ⟨j,mem_image_of_mem _ (mem_ball_zero_iff.mpr
      (by linarith [hqb j hz',mem_ball_zero_iff.mp hz]))⟩
  · intro p hp
    obtain ⟨j,w,hw,rfl⟩ := mem_iUnion.mp hp
    let d := (u+m)/2
    have hdu : d < u := by dsimp [d]; linarith only [hmu]
    have fd := closedBall_subset_chart_image_of_close_id (f := q j) (ε := ε)
      (show 0 < d by dsimp [d]; linarith)
      ((hq j).continuousOn.mono (closedBall_subset_ball hdu))
      (fun z hz => (hclose j z (closedBall_subset_ball hdu hz)).le)
    obtain ⟨z,hz,he⟩ := fd ((closedBall_subset_closedBall
      (show m ≤ d-ε by dsimp [d]; linarith)) (ball_subset_closedBall hw))
    have hz' := closedBall_subset_ball hdu hz
    exact ⟨φ j z,mem_iUnion.mpr ⟨j,mem_image_of_mem _ hz'⟩,(hT j hz').trans (congrArg _ he)⟩

end DifferentialGeometry.FourManifold
