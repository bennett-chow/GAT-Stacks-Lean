import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.Comparison.JetAssembly

/-! Compactness of actual vector-valued chart-block embeddings on the common parameter window. -/
noncomputable section
open Set Metric Filter Function Manifold
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.HarmonicRadius
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u

/-- The ambient block maps in the moving genuine harmonic charts have a common continuous
value and differential limit for each chart on a closed interior window. -/
theorem exists_convergent_body_atlas_jets {n : ℕ} {m L r s : ℝ} (hsr : s < r)
    (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) {J : Type*} [Finite J]
    (x : J → ∀ i, M i) (φ : J → ∀ i, OpenPartialHomeomorph (Euc n) (M i))
    (hφ : ∀ j i, IsEllipticChart (g i) m L (x j i) r (φ j i))
    (b : ContDiffBump (0 : Euc n)) (hb : b.rOut < r) :
    let F (k : J) (i : ℕ) := bodyChartMap (fun j => φ j i) r b ∘ φ k i
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ k, ∃ G : closedBall (0 : Euc n) s →
      (J → Euc n × ℝ) × (Euc n →L[ℝ] (J → Euc n × ℝ)), Continuous G ∧
      TendstoUniformly (fun i (z : closedBall (0 : Euc n) s) =>
        (F k (σ i) z,fderiv ℝ (F k (σ i)) z.val)) G atTop := by
  let := Fintype.ofFinite J
  let F (k : J) (i : ℕ) := bodyChartMap (fun j => φ j i) r b ∘ φ k i
  let p (t : J × Option (Fin n)) : (J → Euc n × ℝ) →L[ℝ] ℝ :=
    (bodyBlockRow t.2).comp (ContinuousLinearMap.proj t.1)
  have hp (v w : J → Euc n × ℝ) (h : ∀ t, p t v = p t w) : v = w := by
    funext j
    refine Prod.ext ?_ (h (j,none))
    ext l
    exact h (j,some l)
  obtain ⟨σ,hσ,h⟩ := exists_convergent_body_embedding_rows hsr M g x φ hφ b hb
  refine ⟨σ,hσ,fun k => exists_uniform_vectorJet_of_rows p hp _ (fun t => ?_)⟩
  obtain ⟨G,hc,ht⟩ := h t.1 k t.2
  have hs (i : ℕ) : ContDiffOn ℝ ∞ (F k i) (ball 0 r) :=
    ((bodyChartMap_smooth (fun j => (hφ j i).1) b hb).comp_contMDiffOn (hφ k i).1.smooth).contDiffOn
  have hder (i : ℕ) (z : closedBall (0 : Euc n) s) :
      fderiv ℝ (p t ∘ F k i) z.val = (p t).comp (fderiv ℝ (F k i) z.val) := by
    rw [fderiv_comp _ (p t).differentiableAt (((hs i).contDiffAt
      (isOpen_ball.mem_nhds (closedBall_subset_ball hsr z.property))).differentiableAt (by simp)),
      (p t).fderiv]
  refine ⟨G,hc,?_⟩
  change TendstoUniformly (fun i (z : closedBall (0 : Euc n) s) =>
    (p t (F k (σ i) z),(p t).comp (fderiv ℝ (F k (σ i)) z.val))) G atTop
  simp_rw [← hder]
  exact ht

end DifferentialGeometry.FourManifold
