import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.MarkedComparison.CrossObservables
import DifferentialGeometry.Topology.Manifold.InverseFunction

/-! The concrete cross-body map with its values retained for transporting marked functions. -/
noncomputable section
open Set Filter Function Metric Manifold TopologicalSpace
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Topology (isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv)
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- The chosen transfer agrees with the uniquely recovered target point wherever the
projected block lies on a target plateau. Off that region its values are immaterial. -/
def bodyTransfer {n : ℕ} {J M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [Nonempty N]
    (φ : J → OpenPartialHomeomorph (Euc n) M) (ψ : J → OpenPartialHomeomorph (Euc n) N)
    (r : ℝ) (b β : ContDiffBump (0 : Euc n)) (l : List J) : M → N :=
  invFunOn (bodyChartMap ψ r b) (⋃ j, ψ j '' closedBall 0 b.rIn) ∘
    bodyProjectionComposite ψ r b β l ∘ bodyChartMap φ r b

/-- This explicit map gives both an accurate parameter formula on every original chart
and an injective local diffeomorphism on their full union. -/
theorem IsConvergentBodyAtlas.eventually_transfer_formula {n : ℕ} {M : ℕ → Type*}
    [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, Nonempty (M i)]
    {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)} {J : Type*} [Fintype J]
    {x : J → ∀ i, M i} {φ : J → ∀ i, OpenPartialHomeomorph (Euc n) (M i)}
    {r s : ℝ} {b β : ContDiffBump (0 : Euc n)} (h : IsConvergentBodyAtlas g x φ r s b β)
    (l : List J) (hl : ∀ j, j ∈ l) {u v ε : ℝ} (hε : 0 < ε) (hu : u + ε < b.rIn)
    (huv : u < v) (hv : v < min s b.rIn) (hβ : u < β.rIn)
    {κ τ : ℕ → ℕ} (hκ : Tendsto κ atTop atTop) (hτ : Tendsto τ atTop atTop) :
    let F (i : ℕ) := bodyChartMap (fun j => φ j i) r b
    let P (i : ℕ) := bodyProjectionComposite (fun j => φ j i) r b β l
    let q (i : ℕ) (a : J) := bodyReadout a ∘ P (τ i) ∘ F (κ i) ∘ φ a (κ i)
    let T (i : ℕ) := bodyTransfer (fun j => φ j (κ i)) (fun j => φ j (τ i)) r b β l
    let U (i : ℕ) := bodyWindow (fun j => φ j (κ i)) u
    ∀ᶠ i in atTop, InjOn (T i) (U i) ∧ IsLocalDiffeomorphOn (𝓡 n) (𝓡 n) ∞ (T i) (U i) ∧
      ∀ a z, z ∈ ball 0 u → T i (φ a (κ i) z) = φ a (τ i) (q i a z) ∧ dist (q i a z) z < ε := by
  let F (i : ℕ) := bodyChartMap (fun j => φ j i) r b
  let P (i : ℕ) := bodyProjectionComposite (fun j => φ j i) r b β l
  let q (i : ℕ) (a : J) := bodyReadout a ∘ P (τ i) ∘ F (κ i) ∘ φ a (κ i)
  let T (i : ℕ) := bodyTransfer (fun j => φ j (κ i)) (fun j => φ j (τ i)) r b β l
  let U (i : ℕ) := bodyWindow (fun j => φ j (κ i)) u
  have hur := (huv.trans (hv.trans_le (min_le_right ..))).trans
    (b.rIn_lt_rOut.trans h.bump_inside)
  have hus := huv.trans (hv.trans_le (min_le_left ..))
  have hsub : ball (0 : Euc n) u ⊆ closedBall 0 v :=
    (ball_subset_ball huv.le).trans ball_subset_closedBall
  have hcc := Filter.eventually_all.mpr fun j =>
    h.eventually_window_coordinate_control j l hv hε hκ hτ
  have hsh := Filter.eventually_all.mpr fun j => h.eventually_cross_projection_on_sheet j l (hl j)
    hus (huv.trans (hv.trans_le (min_le_right ..))).le hβ hκ hτ
  filter_upwards [hcc,hsh,h.eventually_injective_window_projection l huv hv hκ hτ] with i hi hs hinj
  have hin (a : J) {z : Euc n} (hz : z ∈ ball 0 u) : q i a z ∈ ball 0 b.rIn := by
    have hd := (hi a).1 z (hsub hz)
    change dist (q i a z) z < ε at hd
    rw [dist_eq_norm] at hd
    rw [mem_ball_zero_iff] at hz ⊢
    linarith [norm_le_norm_add_norm_sub' (q i a z) z]
  have hq (a : J) {z : Euc n} (hz : z ∈ ball 0 u) : T i (φ a (κ i) z) = φ a (τ i) (q i a z) := by
    change invFunOn (F (τ i)) _ (P (τ i) (F (κ i) (φ a (κ i) z))) = _
    have hh : P (τ i) (F (κ i) (φ a (κ i) z)) = F (τ i) (φ a (τ i) (q i a z)) :=
      hs a z (ball_subset_closedBall hz)
    rw [hh]
    exact (bodyChartMap_injOn (fun j => h.chart j (τ i)) b h.bump_inside).leftInvOn_invFunOn
      (mem_iUnion.mpr ⟨a,mem_image_of_mem _ (ball_subset_closedBall (hin a hz))⟩)
  have hfact (p : M (κ i)) (hp : p ∈ U i) : F (τ i) (T i p) = P (τ i) (F (κ i) p) := by
    obtain ⟨a,z,hz,rfl⟩ := mem_iUnion.mp hp
    rw [hq a hz]
    exact (hs a z (ball_subset_closedBall hz)).symm
  refine ⟨fun y hy z hz he => hinj hy hz ((hfact y hy).symm.trans
    ((congrArg (F (τ i)) he).trans (hfact z hz))),?_,fun j z hz => ⟨hq j hz,(hi j).1 z (hsub hz)⟩⟩
  rintro ⟨p,hp⟩
  obtain ⟨a,z,hz,rfl⟩ := mem_iUnion.mp hp
  have hsm := ((h.projection l).smooth (τ i)).comp ((h.sheet a).smooth (κ i)) (mapsTo_univ ..)
  have hqc : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ (q i a) z := by
    apply isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv isOpen_ball
      (ball_subset_ball hus.le hz)
      ((bodyReadout_smooth a).contDiffOn.comp hsm (mapsTo_univ ..)).contMDiffOn
    rw [mfderiv_eq_fderiv]
    exact ⟨(LinearEquiv.ofBijective _ ((hi a).2.2 z (hsub hz))).toContinuousLinearEquiv,rfl⟩
  have hzt := ball_subset_ball (b.rIn_lt_rOut.trans h.bump_inside).le (hin a hz)
  have ht := hqc.comp (K := 𝓡 n) (P := M (τ i))
    (harmonic_chart_local_diffeomorph (h.chart a (τ i)) hzt).1
  have ht' : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ (T i ∘ φ a (κ i)) z :=
    DifferentialGeometry.IsLocalDiffeomorphAt.of_eventuallyEq (by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy using hq a hy) ht
  exact isLocalDiffeomorphAt_of_comp (f := (φ a (κ i) : Euc n → M (κ i))) (g := T i) (x := z) ht'
    (harmonic_chart_local_diffeomorph (h.chart a (κ i)) (ball_subset_ball hur.le hz)).1

end DifferentialGeometry.FourManifold
