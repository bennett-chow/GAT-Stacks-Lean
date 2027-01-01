import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.Original.IndexedCover

/-! Smooth finiteness of the buffered bodies under the original four-dimensional Ricci bounds. -/
noncomputable section
open Set Metric Filter Function Manifold TopologicalSpace
open scoped Topology ContDiff Manifold ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry DifferentialGeometry.HarmonicRadius
local notation "E" => EuclideanSpace ℝ (Fin 4)
universe u

/-- On a family of actual complete four-dimensional manifolds with a common Ricci lower bound,
ambient size bound and printed harmonic-radius lower bound on their cores, finitely many
original open neighborhoods model all half-radius to full-radius body neighborhoods. -/
theorem exists_finite_four_body_tube_catalogue {A : Type*} (M : A → Type u)
    [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
    [∀ i, IsManifold (𝓡 4) ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle (𝓡 4) (M i))]
    [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (p : ∀ i, M i) (K : ∀ i, Set (M i)) (hK : ∀ i, (K i).Nonempty) {κ R r : ℝ}
    (hκ : 0 ≤ κ) (hR : 0 ≤ R) (hr : 0 < r)
    (hRic : ∀ i, Geometry.Riemannian.BonnetMyers.RicciBoundedBelow (g i) (3 * (-(κ ^ 2))))
    (hreg : ∀ i x, x ∈ K i → ENNReal.ofReal r < harmonicRadius (g i) x)
    (hbound : ∀ i, K i ⊆ riemannianClosedBallOf (g i) (p i) R) :
    ∃ (T : Finset A) (B : ∀ j : T, Opens (M j.val)),
      (∀ j, bodyTube (g j.val) (K j.val) (r / 2) ⊆ B j ∧
        (B j : Set (M j.val)) ⊆ bodyTube (g j.val) (K j.val) r) ∧
      ∀ i, ∃ (j : T) (W : Opens (M i)), bodyTube (g i) (K i) (r / 2) ⊆ W ∧
        (W : Set (M i)) ⊆ bodyTube (g i) (K i) r ∧ Nonempty (W ≃ₘ⟮𝓡 4, 𝓡 4⟯ B j) := by
  classical
  choose c φ hφ hlo hhi using fun i => exists_indexed_four_body_atlas (g i) (hg i) (p i)
    (K i) (hK i) hκ hR hr (hRic i) (hreg i) (hbound i)
  let b : ContDiffBump (0:E) := ⟨116*r/128,120*r/128,by positivity,by linarith⟩
  let β : ContDiffBump (0:E) := ⟨112*r/128,116*r/128,by positivity,by linarith⟩
  let m := 100*r/128
  let u := 108*r/128
  let v := 112*r/128
  let ε := 2*r/128
  let s := 124*r/128
  have hb : b.rOut < r := by dsimp [b]; linarith
  have hβ : β.rOut < s := by dsimp [β,s]; linarith
  have hs : s < r := by dsimp [s]; linarith
  have hβ' : u < β.rIn := by dsimp [β,u]; linarith
  have hb' : u + ε < b.rIn := by dsimp [b,u,ε]; linarith
  have hv : v < min s b.rIn := lt_min (by dsimp [v,s]; linarith) (by dsimp [b,v]; linarith)
  have hα : 3*r/4 + ε ≤ m := by dsimp [m,ε]; linarith
  have hmε : m + 2*ε ≤ u := by dsimp [m,ε,u]; linarith
  obtain ⟨T,hT⟩ := exists_finite_harmonic_body_window_catalogue M g (fun j i => c i j)
    (fun j i => φ i j) (fun j i => hφ i j) b β hb hβ hs
    (show 0 < m by dsimp [m]; positivity) (show m < u by dsimp [m,u]; linarith)
    (show 0 < ε by dsimp [ε]; positivity) hα hmε hb' (show u < v by dsimp [u,v]; linarith) hv hβ'
  let B (j : T) : Opens (M j.val) := ⟨bodyWindow (φ j.val) m,isOpen_bodyWindow (φ j.val) fun k =>
    (ball_subset_ball (show m ≤ r by dsimp [m]; linarith)).trans (hφ j.val k).1.source_subset⟩
  refine ⟨T,B,fun j => ⟨(hlo j.val).trans ?_,(subset_trans ?_ (hhi j.val))⟩,fun i => ?_⟩
  · exact iUnion_mono fun k => image_mono (ball_subset_ball (by dsimp [m]; linarith))
  · exact iUnion_mono fun k => image_mono (ball_subset_ball (by dsimp [m]; linarith))
  · obtain ⟨j,hj,W,V,hWW,hWU,hV,hWV⟩ := hT i
    have he : V = B ⟨j,hj⟩ := SetLike.coe_injective hV
    subst V
    exact ⟨⟨j,hj⟩,W,(hlo i).trans hWW,hWU.trans ((iUnion_mono (fun k =>
      image_mono (ball_subset_ball (show u ≤ 9*r/10 by dsimp [u]; linarith)))).trans (hhi i)),hWV⟩

end DifferentialGeometry.FourManifold
