import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.JointLimits
import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.BufferedRetraction

/-! First-jet compactness for the finite Euclidean maps used to embed body regions. -/
noncomputable section
open Set Metric Filter Manifold Function
open scoped ContDiff Manifold Topology NNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.HarmonicRadius
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u

/-- Rows of the Euclidean coordinate vector followed by the scalar chart weight. -/
def bodyBlockRow {n : ℕ} : Option (Fin n) → (Euc n × ℝ →L[ℝ] ℝ)
  | none => ContinuousLinearMap.snd ℝ _ _
  | some i => (EuclideanSpace.proj i : Euc n →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ _ _)

/-- Every value and spatial differential of the genuine Euclidean chart-block embeddings has
a common subsequence converging uniformly on the entire smaller closed coordinate ball. -/
theorem exists_convergent_body_embedding_rows {n : ℕ} {m L r s : ℝ} (hsr : s < r)
    (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) {J : Type*} [Finite J]
    (x : J → ∀ i, M i) (φ : J → ∀ i, OpenPartialHomeomorph (Euc n) (M i))
    (hφ : ∀ j i, IsEllipticChart (g i) m L (x j i) r (φ j i))
    (b : ContDiffBump (0 : Euc n)) (hb : b.rOut < r) :
    let F (i : ℕ) := bodyChartMap (fun j => φ j i) r b
    let f (j k : J) (a : Option (Fin n)) (i : ℕ) (z : Euc n) := bodyBlockRow a (F i (φ k i z) j)
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ j k a,
      ∃ G : closedBall (0 : Euc n) s → ℝ × (Euc n →L[ℝ] ℝ), Continuous G ∧
        TendstoUniformly (fun i (z : closedBall (0 : Euc n) s) =>
          (f j k a (σ i) z,fderiv ℝ (f j k a (σ i)) z.val)) G atTop := by
  let u (a : Option (Fin n)) (z : Euc n) := bodyBlockRow a (b z • z,b z)
  have hu (a : Option (Fin n)) : ContDiff ℝ ∞ (u a) :=
    (bodyBlockRow a).contDiff.comp ((b.contDiff.smul contDiff_id).prodMk b.contDiff)
  have hs (a : Option (Fin n)) : support (u a) ⊆ closedBall 0 b.rOut := by
    intro z hz
    by_contra hn
    have he := b.zero_of_le_dist (lt_of_not_ge (mt mem_closedBall.mpr hn)).le
    exact hz (by
      simp only [u,he,zero_smul]
      exact (bodyBlockRow a).map_zero)
  obtain ⟨σ,hσ,h⟩ := exists_joint_body_firstJet_limit hsr M g x φ hφ u hu
    (isCompact_closedBall 0 _) (closedBall_subset_ball hb) hs
  refine ⟨σ,hσ,fun j k a => ?_⟩
  have he (i : ℕ) : (fun z : Euc n => bodyBlockRow a
        (bodyChartMap (fun l => φ l i) r b (φ k i z) j)) = transplant (φ j i) r (u a) ∘ φ k i := by
    funext z
    by_cases hz : φ k i z ∈ φ j i '' ball 0 r
    · simp [bodyChartMap,transplant,u,hz]
    · simp [bodyChartMap,transplant,hz]
  obtain ⟨G,hG,hconv⟩ := h j k a
  refine ⟨G,hG,?_⟩
  change TendstoUniformly (fun i (z : closedBall (0 : Euc n) s) =>
    ((fun w => bodyBlockRow a (bodyChartMap (fun l => φ l (σ i)) r b (φ k (σ i) w) j)) z,
      fderiv ℝ (fun w => bodyBlockRow a
        (bodyChartMap (fun l => φ l (σ i)) r b (φ k (σ i) w) j)) z.val)) G atTop
  simp_rw [he]
  have hval (i : ℕ) (z : Euc n) := congrFun (he i) z
  simpa only [hval] using hconv

end DifferentialGeometry.FourManifold
