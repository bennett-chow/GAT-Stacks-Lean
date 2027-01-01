import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.MarkedComparison.CapturedObservables
import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.MarkedComparison.OriginalCritical
import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.MarkedComparison.RegularCut
import DifferentialGeometry.Topology.Manifold.OpenEmbedding

/-! Canonical compact regular cuts of actual finite harmonic body windows. -/
noncomputable section
open Set Filter Function Metric Manifold TopologicalSpace
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Topology.Morse DifferentialGeometry.HarmonicRadius
local notation "E" => EuclideanSpace ℝ (Fin 4)

theorem isCompact_of_closed_subset_bodyWindow {M J : Type*} [Finite J] [TopologicalSpace M]
    (φ : J → OpenPartialHomeomorph E M) {α r : ℝ} (hα : α < r)
    (hφ : ∀ a, ball 0 r ⊆ (φ a).source) {S : Set M} (hc : IsClosed S)
    (hs : S ⊆ bodyWindow φ α) : IsCompact S := by
  apply (isCompact_iUnion (fun j => (isCompact_closedBall (0 : E) α).image_of_continuousOn
    ((φ j).continuousOn.mono ((closedBall_subset_ball hα).trans (hφ j))))).of_isClosed_subset hc
  exact hs.trans (iUnion_mono fun j => image_mono ball_subset_closedBall)

theorem regular_body_cut_of_window_slopes {M J : Type*} [TopologicalSpace M] [ChartedSpace E M]
    {f : M → ℝ} (hf : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ f) (φ : J → OpenPartialHomeomorph E M)
    {u d : ℝ} (hd : 0 < d) (hφ : ∀ a, ContMDiffOn (𝓡 4) (𝓡 4) ∞ (φ a) (ball 0 u))
    (hc : {x | f x = 0} ⊆ bodyWindow φ u)
    (hs : ∀ a z, z ∈ ball 0 u → f (φ a z) = 0 → ∃ w : E, d ≤ fderiv ℝ (f ∘ φ a) z w) :
    ∀ x, f x = 0 → ¬ IsCriticalPointAt (bodyMorseCoordinates 4) f x := by
  intro x hx hk
  obtain ⟨a,z,hz,he⟩ := mem_iUnion.mp (hc hx)
  obtain ⟨w,hw⟩ := hs a z hz (he.symm ▸ hx)
  have hsm := (hφ a).contMDiffAt (isOpen_ball.mem_nhds hz)
  have hD := mfderiv_comp z (hf.mdifferentiableAt (by simp)) (hsm.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hD
  have hcrit := (isCriticalPointAt_bodyMorse_iff hf x).mp hk
  change mfderiv (𝓡 4) 𝓘(ℝ) f x = 0 at hcrit
  have heval := DFunLike.congr_fun hD w
  change fderiv ℝ (f ∘ φ a) z w = mfderiv (𝓡 4) 𝓘(ℝ) f (φ a z) _ at heval
  rw [he,hcrit] at heval
  exact (hd.trans_le hw).ne' heval

/-- If the chart markings converge in their true first jets, uniformly transverse compact
cuts on the original manifolds eventually have the same smooth type, including their boundary. -/
theorem IsConvergentBodyAtlas.eventually_equivalent_cuts {M : ℕ → Type}
    [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)] [∀ i, IsManifold (𝓡 4) ∞ (M i)]
    [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)] [∀ i, Nonempty (M i)]
    {g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i)} {J : Type} [Fintype J]
    {x : J → ∀ i, M i} {φ : J → ∀ i, OpenPartialHomeomorph E (M i)}
    {r s : ℝ} {b β : ContDiffBump (0 : E)} (h : IsConvergentBodyAtlas g x φ r s b β)
    {α u v ε : ℝ} (hα : 0 < α) (hε : 0 < ε) (hag : α + 2 * ε < u)
    (hu : u + ε < b.rIn) (huv : u < v) (hv : v < min s b.rIn) (hβ : u < β.rIn)
    (f : ∀ i, M i → ℝ) (hf : ∀ i, ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (f i))
    (hr : ∀ i x, f i x = 0 → ¬ IsCriticalPointAt (bodyMorseCoordinates 4) (f i) x)
    (hj : ∀ a, HasSmoothJetLimit (fun i => f i ∘ φ a i) (ball 0 s))
    {η d : ℝ} (hη : 0 < η) (hd : 0 < d)
    (hc : ∀ i, {z | f i z ≤ 3 * η} ⊆ bodyWindow (fun a => φ a i) α)
    (ht : ∀ i a z, z ∈ ball 0 u → |f i (φ a i z)| ≤ 3 * η →
      ∃ w : E, ‖w‖ ≤ 1 ∧ d ≤ fderiv ℝ (f i ∘ φ a i) z w)
    {κ τ : ℕ → ℕ} (hκ : Tendsto κ atTop atTop) (hτ : Tendsto τ atTop atTop) :
    ∀ᶠ i in atTop, EquivalentFourBodyCuts (f (κ i)) (f (τ i))
      (contMDiff_bodyMorse_scalar (hf _)) (contMDiff_bodyMorse_scalar (hf _)) (hr _) (hr _) := by
  classical
  let l : List J := Finset.univ.toList
  have hl (a : J) : a ∈ l := Finset.mem_toList.mpr (Finset.mem_univ _)
  let γ := min η (d/2)
  have hγ : 0 < γ := lt_min hη (half_pos hd)
  have hur : u < r := by linarith [b.rIn_lt_rOut,h.bump_inside]
  have hau : α < u := by linarith
  filter_upwards [h.eventually_transfer_observables l hl hα hε hag hu huv hv hβ hγ f hj hκ hτ]
    with i hi
  let T := bodyTransfer (fun a => φ a (κ i)) (fun a => φ a (τ i)) r b β l
  let U : Opens (M (κ i)) := ⟨bodyWindow (fun a => φ a (κ i)) u,isOpen_bodyWindow _ fun a =>
    (ball_subset_ball hur.le).trans (h.chart a (κ i)).source_subset⟩
  obtain ⟨hinj,hloc,himage,hmark⟩ := hi
  have hres := isLocalDiffeomorph_restrict_open U
    (show IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ T U from hloc)
  let V := hres.image
  let e := DifferentialGeometry.Topology.Manifold.diffeomorphOntoImage
    (fun z : U => T z.val) hres (fun x y he => Subtype.ext (hinj x.property y.property he))
  let := ChartedSpace.secondCountable_of_sigmaCompact E (M (κ i))
  let := ChartedSpace.locallyCompactSpace E U
  apply equivalent_four_body_cuts_of_chart_comparison U V e T (fun _ => rfl)
    (fun a => φ a (κ i)) (Subset.rfl) (fun a => (h.chart a (κ i)).smooth.mono
      (ball_subset_ball hur.le)) _ _ _ _ _ _ hη hd
  · apply isCompact_of_closed_subset_bodyWindow _ (hau.trans hur)
      (fun a => (h.chart a (κ i)).source_subset)
      (isClosed_le (hf _).continuous.abs continuous_const)
    exact fun x hx => hc _ (show f (κ i) x ≤ 3 * η from (le_abs_self _).trans hx)
  · exact fun x hx => (iUnion_mono fun a => image_mono (ball_subset_ball hau.le)) (hc _ hx)
  · intro y hy
    obtain ⟨x,hx,he⟩ := himage (hc _ (by linarith : f (τ i) y ≤ 3 * η))
    exact ⟨⟨x,hx⟩,he⟩
  · exact fun a z hz => ((hmark a z hz).1.le).trans (min_le_left ..)
  · exact fun a z hz => ((hmark a z hz).2.le).trans (min_le_right ..)
  · exact ht _

end DifferentialGeometry.FourManifold
