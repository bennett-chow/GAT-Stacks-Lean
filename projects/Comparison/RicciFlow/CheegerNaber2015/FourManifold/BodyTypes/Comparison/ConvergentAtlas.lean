import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.Comparison.CrossProjection

/-! Uniform chart coordinates for comparing distinct bodies from an actual geometric sequence. -/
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

/-- One extracted harmonic atlas sequence, including convergence of all its ambient projections. -/
structure IsConvergentBodyAtlas (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
    (x : J → ∀ i, M i) (φ : J → ∀ i, OpenPartialHomeomorph (Euc n) (M i))
    (r s : ℝ) (b β : ContDiffBump (0 : Euc n)) : Prop where
  chart : ∀ j i, IsChart (g i) (x j i) r (φ j i)
  bump_inside : b.rOut < r
  cutoff_inside : β.rOut < s
  window_inside : s < r
  sheet : ∀ k, HasSmoothJetLimit
    (fun i => bodyChartMap (fun j => φ j i) r b ∘ φ k i) (ball 0 s)
  projection : ∀ l, HasSmoothJetLimit
    (fun i => bodyProjectionComposite (fun j => φ j i) r b β l) univ

/-- Genuine elliptic harmonic charts produce these data on one original subsequence. -/
theorem exists_convergentBodyAtlas [∀ i, SigmaCompactSpace (M i)] {m L : ℝ} (hsr : s < r)
    (hφ : ∀ j i, IsEllipticChart (g i) m L (x j i) r (φ j i)) (hb : b.rOut < r) (hβ : β.rOut < s) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ IsConvergentBodyAtlas (fun i => g (σ i)) (fun j i => x j (σ i))
      (fun j i => φ j (σ i)) r s b β := by
  obtain ⟨σ,hσ,hF,hP⟩ := exists_convergent_body_projections hsr M g x φ hφ b β hb hβ
  exact ⟨σ,hσ,fun j i => (hφ j (σ i)).1,hb,hβ,hsr,hF,hP⟩

/-- In every central window the common coordinate readout of a cross projection converges
to the identity, together with its differential in operator norm. -/
theorem IsConvergentBodyAtlas.cross_readout_chart (h : IsConvergentBodyAtlas g x φ r s b β)
    (a : J) (l : List J) {t : ℝ} (ht : t ≤ s) (hb : t ≤ b.rIn) {κ τ : ℕ → ℕ}
    (hκ : Tendsto κ atTop atTop) (hτ : Tendsto τ atTop atTop) :
    let F (i : ℕ) := bodyChartMap (fun j => φ j i) r b
    let P (i : ℕ) := bodyProjectionComposite (fun j => φ j i) r b β l
    TendstoFirstJetsOn (fun i => bodyReadout a ∘ P (τ i) ∘ F (κ i) ∘ φ a (κ i))
      (ball 0 t) (fun z => (z,ContinuousLinearMap.id ℝ (Euc n))) := by
  obtain ⟨G,hG⟩ := (h.sheet a).jets
  have hG' : TendstoFirstJetsOn (fun i => bodyChartMap (fun j => φ j i) r b ∘ φ a i)
      (ball 0 t) G := fun z hz => hG z (ball_subset_ball ht hz)
  exact hG'.cross_readout (h.projection l) isOpen_ball
    (fun i => ((h.sheet a).smooth i).differentiableOn (by simp) |>.mono (ball_subset_ball ht))
    (fun i z => (bodyProjectionComposite_properties (fun j => h.chart j i) b β h.bump_inside
      (h.cutoff_inside.trans h.window_inside) l).2.1 (φ a i z))
    (bodyReadout_smooth a) (fun i z hz => bodyReadout_of_unit_block
      (bodyChartMap_coord (fun j => h.chart j i) b h.bump_inside
        (ball_subset_closedBall (ball_subset_ball hb hz)))) hκ hτ

end DifferentialGeometry.FourManifold
