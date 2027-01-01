import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.Comparison.WindowCatalogue

/-! Fixed-size finite atlases obtained from the original ambient Riemannian body data. -/
noncomputable section
open Set Metric Filter Function Manifold TopologicalSpace
open scoped Topology ContDiff Manifold ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry DifferentialGeometry.HarmonicRadius
local notation "E" => EuclideanSpace ℝ (Fin 4)

/-- The actual open metric tube around an arbitrary marked core. -/
def bodyTube {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : SmoothRiemannianMetric (𝓡 n) M) (K : Set M) (r : ℝ) : Set M :=
  ⋃ x ∈ K, riemannianBallOf g x r

/-- The geometric blowup-normalized parameters give one uniform chart index type; unused
indices repeat an original centered chart. -/
theorem exists_indexed_four_body_atlas {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓡 4) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 4) M)]
    [SigmaCompactSpace M] [ConnectedSpace M] (g : SmoothRiemannianMetric (𝓡 4) M)
    (hg : RiemannianMetricComplete g) (p : M) (K : Set M) (hK : K.Nonempty) {κ R r : ℝ}
    (hκ : 0 ≤ κ) (hR : 0 ≤ R) (hr : 0 < r)
    (hRic : Geometry.Riemannian.BonnetMyers.RicciBoundedBelow g (3 * (-(κ ^ 2))))
    (hreg : ∀ x ∈ K, ENNReal.ofReal r < harmonicRadius g x)
    (hbound : K ⊆ riemannianClosedBallOf g p R) :
    let J := Fin (ricciBallCoverNumber 4 κ R (r / 32))
    ∃ (c : J → M) (φ : J → OpenPartialHomeomorph E M),
      (∀ j, IsEllipticChart g (Real.sqrt (1 - 4 / 1000)) (Real.sqrt (1 + 4 / 1000))
        (c j) r (φ j)) ∧ bodyTube g K (r / 2) ⊆ bodyWindow φ (3 * r / 4) ∧
      bodyWindow φ (9 * r / 10) ⊆ bodyTube g K r := by
  classical
  let := Manifold.metrizableSpace (𝓡 4) M
  let := g.toPseudoMetricSpace
  let : MetricSpace M := .ofT0PseudoMetricSpace M
  have hb : K ⊆ closedBall p R := by
    intro z hz
    have hh := hbound hz
    change edist p z ≤ ENNReal.ofReal R at hh
    rwa [mem_closedBall,dist_comm,← ENNReal.ofReal_le_ofReal_iff hR,← edist_dist]
  have htube (u : ℝ) : bodyTube g K u = ⋃ x ∈ K, ball x u := by
    apply iUnion₂_congr
    intro x _
    ext z
    change edist x z < ENNReal.ofReal u ↔ dist z x < u
    rw [edist_lt_ofReal,dist_comm]
  obtain ⟨T,φ,hcard,hφ,hsmall,hlarge⟩ := exists_four_body_harmonic_cover g hg p K
    hκ hR hr hRic hreg hb
  obtain ⟨z,hz⟩ := hK
  obtain ⟨a,_,_,_⟩ := mem_iUnion.mp (hsmall (mem_iUnion₂.mpr
    ⟨z,hz,mem_ball_self (by positivity)⟩))
  let e := Fintype.equivFin T
  have hN : Fintype.card T ≤ ricciBallCoverNumber 4 κ R (r / 32) := by simpa using hcard
  let J := Fin (ricciBallCoverNumber 4 κ R (r / 32))
  let k (i : J) := if hi : i.val < Fintype.card T then e.symm ⟨i.val,hi⟩ else a
  have hk : Surjective k := by
    intro j
    let i : J := ⟨(e j).val,(e j).isLt.trans_le hN⟩
    refine ⟨i,?_⟩
    dsimp only [k]
    split_ifs with hi
    · exact e.symm_apply_apply j
    · exact (hi (e j).isLt).elim
  refine ⟨fun i => (k i).val.val,fun i => φ (k i),fun i => ⟨hφ _,(hφ _).elliptic_of_dim_lt
    (by decide)⟩,?_,?_⟩
  · rw [htube]
    intro y hy
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hsmall hy)
    obtain ⟨i,rfl⟩ := hk j
    exact mem_iUnion.mpr ⟨i,hj⟩
  · rw [htube]
    intro y hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    exact hlarge (mem_iUnion.mpr ⟨k i,hi⟩)

end DifferentialGeometry.FourManifold
