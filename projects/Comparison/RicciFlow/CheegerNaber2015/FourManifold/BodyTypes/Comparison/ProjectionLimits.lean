import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.Comparison.JetOperations

/-! Joint first-jet convergence for genuine body embeddings and their ambient smooth projections. -/
noncomputable section
open Set Metric Filter Function Manifold
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.HarmonicRadius
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u

/-- The same original geometric subsequence controls all ambient retractions for every
fixed ordered list of body charts, including their differentials at moving ambient points. -/
theorem exists_convergent_body_projections {n : ℕ} {m L r s : ℝ} (hsr : s < r)
    (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) {J : Type*} [Fintype J]
    (x : J → ∀ i, M i) (φ : J → ∀ i, OpenPartialHomeomorph (Euc n) (M i))
    (hφ : ∀ j i, IsEllipticChart (g i) m L (x j i) r (φ j i))
    (b β : ContDiffBump (0 : Euc n)) (hb : b.rOut < r) (hβ : β.rOut < s) :
    let F (k : J) (i : ℕ) := bodyChartMap (fun j => φ j i) r b ∘ φ k i
    let P (l : List J) (i : ℕ) := bodyProjectionComposite (fun j => φ j i) r b β l
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ (∀ k, HasSmoothJetLimit (fun i => F k (σ i)) (ball 0 s)) ∧
      ∀ l, HasSmoothJetLimit (fun i => P l (σ i)) univ := by
  let F (k : J) (i : ℕ) := bodyChartMap (fun j => φ j i) r b ∘ φ k i
  let V := J → Euc n × ℝ
  obtain ⟨σ,hσ,h⟩ := exists_convergent_body_atlas_jets hsr M g x φ hφ b hb
  have hF (k : J) : HasSmoothJetLimit (fun i => F k (σ i)) (ball 0 s) := by
    obtain ⟨G,hc,ht⟩ := h k
    refine ⟨fun i => ?_,tendstoFirstJetsOn_of_uniform_closedBall hc ht⟩
    exact (((bodyChartMap_smooth (fun j => (hφ j (σ i)).1) b hb).comp_contMDiffOn
      (hφ k (σ i)).1.smooth).contDiffOn).mono (ball_subset_ball hsr.le)
  have hk (j : J) : HasSmoothJetLimit
      (fun i => bodyChartProjection (fun k => φ k (σ i)) r b β j) univ := by
    have hid := HasSmoothJetLimit.of_smooth (contDiff_id (E := V) (𝕜 := ℝ) (n := ∞)) univ
    have hread := HasSmoothJetLimit.of_smooth (bodyReadout_smooth (n := n) j) univ
    have hψ := ((hF j).cutoff β hβ).comp hread isOpen_univ
    have hβv := (HasSmoothJetLimit.of_smooth (β.contDiff.comp (bodyReadout_smooth j)) univ).combine
      hid isOpen_univ (contDiff_fst.smul contDiff_snd)
    have hΔ := hψ.combine hβv isOpen_univ (contDiff_fst.sub contDiff_snd)
    have hc : ContDiff ℝ ∞ (fun v : V => Real.smoothTransition (4*(v j).2-2)) :=
      Real.smoothTransition.contDiff.comp ((contDiff_const.mul
        (contDiff_snd.comp (contDiff_apply ℝ _ j))).sub contDiff_const)
    have hmove := (HasSmoothJetLimit.of_smooth hc univ).combine hΔ isOpen_univ
      (contDiff_fst.smul contDiff_snd)
    exact hid.combine hmove isOpen_univ (contDiff_fst.add contDiff_snd)
  refine ⟨σ,hσ,hF,fun l => ?_⟩
  induction l with
  | nil => exact HasSmoothJetLimit.of_smooth contDiff_id univ
  | cons j l ih => exact (hk j).comp ih isOpen_univ

end DifferentialGeometry.FourManifold
