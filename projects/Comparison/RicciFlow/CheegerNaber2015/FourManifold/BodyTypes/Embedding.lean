import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.ChartBlocks
import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.HarmonicCover
import DifferentialGeometry.Topology.Manifold.OpenSubtype

/-! Smooth embeddings of complete four-dimensional body neighborhoods into uniformly many blocks. -/
noncomputable section
open Set Metric Manifold Function Topology Filter
open scoped ContDiff Manifold Topology ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.HarmonicRadius
variable {n : ℕ} {J M : Type*} [Fintype J] [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {g : SmoothRiemannianMetric (𝓡 n) M}
    {x : J → M} {r : ℝ} {φ : J → OpenPartialHomeomorph (Coordinates n) M}
local notation "E" => Coordinates n

/-- The actual coordinate-block map restricts to a smooth embedding on any open set
covered by its plateau windows. Compactness of the larger closed windows rules out
spurious limit sheets in the range topology. -/
theorem bodyChartMap_embedding (h : ∀ j, IsChart g (x j) r (φ j)) (b : ContDiffBump (0 : E))
    (hb : b.rOut < r) (W : TopologicalSpace.Opens M)
    (hW : (W : Set M) ⊆ ⋃ j, φ j '' ball 0 b.rIn) :
    IsSmoothEmbedding (𝓡 n) 𝓘(ℝ,J → E × ℝ) ∞ (fun y : W => bodyChartMap φ r b y.val) := by
  let K := ⋃ j, φ j '' closedBall 0 b.rIn
  have hsub : (W : Set M) ⊆ K := hW.trans (iUnion_mono (fun j => image_mono ball_subset_closedBall))
  have hK : IsCompact K := isCompact_iUnion (fun j =>
    (isCompact_closedBall 0 b.rIn).image_of_continuousOn ((φ j).continuousOn.mono
      ((closedBall_subset_ball (b.rIn_lt_rOut.trans hb)).trans (h j).source_subset)))
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hs := bodyChartMap_smooth h b hb
  refine ⟨DifferentialGeometry.Topology.Manifold.isImmersion_of_injective_mfderiv (by simp)
    (hs.comp contMDiff_subtype_val) (fun y => ?_),?_⟩
  · change Injective (mfderiv (𝓡 n) 𝓘(ℝ,J → E × ℝ) (bodyChartMap φ r b ∘ (Subtype.val : W → M)) y)
    rw [mfderiv_comp _ (hs.mdifferentiableAt (by simp))
      (contMDiff_subtype_val.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)),mfderiv_subtype_val]
    exact bodyChartMap_injective_mfderiv h b hb (hW y.property)
  · have hF : IsEmbedding (fun y : K => bodyChartMap φ r b y.val) :=
      ((hs.continuous.comp continuous_subtype_val).isClosedEmbedding
        (fun u v he => Subtype.ext (bodyChartMap_injOn h b hb u.property v.property he))
          ).isEmbedding
    exact hF.comp (IsEmbedding.inclusion hsub)

/-- Native bounded-radius body data give an actual smooth Euclidean embedding of one
open neighborhood between the printed half- and full-radius tubes. -/
theorem exists_embedded_four_body_neighborhood {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Coordinates 4) M] [IsManifold (𝓡 4) ∞ M] [T2Space M]
    [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric (𝓡 4) M) (hg : RiemannianMetricComplete g) (p : M)
    (K : Set M) {κ R r : ℝ} (hκ : 0 ≤ κ) (hR : 0 ≤ R) (hr : 0 < r)
    (hRic : Geometry.Riemannian.BonnetMyers.RicciBoundedBelow g (3 * (-(κ ^ 2))))
    (hreg : ∀ x ∈ K, ENNReal.ofReal r < harmonicRadius g x) :
    letI := Manifold.metrizableSpace (𝓡 4) M
    letI := g.toPseudoMetricSpace
    letI : MetricSpace M := .ofT0PseudoMetricSpace M
    K ⊆ closedBall p R → ∃ (T : Finset K) (W : TopologicalSpace.Opens M)
      (φ : T → OpenPartialHomeomorph (Coordinates 4) M) (b : ContDiffBump (0 : Coordinates 4)),
      T.card ≤ ricciBallCoverNumber 4 κ R (r/32) ∧ b.rIn = 3*r/4 ∧ b.rOut = 9*r/10 ∧
      (∀ j : T, IsChart g j.val.val r (φ j)) ∧
      (⋃ x ∈ K, ball x (r/2)) ⊆ W ∧ (W : Set M) = (⋃ j : T, φ j '' ball 0 b.rIn) ∧
      (W : Set M) ⊆ ⋃ x ∈ K, ball x r ∧ IsSmoothEmbedding (𝓡 4) 𝓘(ℝ,T → Coordinates 4 × ℝ)
        ∞ (fun y : W => bodyChartMap φ r b y.val) := by
  let := Manifold.metrizableSpace (𝓡 4) M
  let := g.toPseudoMetricSpace
  let : MetricSpace M := .ofT0PseudoMetricSpace _
  intro hK
  obtain ⟨T,φ,hT,hφ,hlo,hhi⟩ := exists_four_body_harmonic_cover g hg p K hκ hR hr hRic hreg hK
  let b : ContDiffBump (0 : Coordinates 4) := ⟨3*r/4,9*r/10,by positivity,by linarith⟩
  have hb : b.rOut < r := by dsimp [b]; linarith
  let W : TopologicalSpace.Opens M := ⟨⋃ j : T, φ j '' ball 0 b.rIn,isOpen_iUnion
    (fun j => (φ j).isOpen_image_of_subset_source isOpen_ball
      ((ball_subset_ball (b.rIn_lt_rOut.trans hb).le).trans (hφ j).source_subset))⟩
  refine ⟨T,W,φ,b,hT,rfl,rfl,hφ,hlo,rfl,?_,bodyChartMap_embedding hφ b hb W Subset.rfl⟩
  exact (iUnion_mono (fun j => image_mono (ball_subset_ball b.rIn_lt_rOut.le))).trans hhi

end DifferentialGeometry.FourManifold
