import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.ChartCompactness

/-! Simultaneous first-jet convergence of the cutoff coordinates in a finite body atlas. -/
noncomputable section
open Set Metric Filter Manifold Function
open scoped ContDiff Manifold Topology NNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.HarmonicRadius
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u

/-- Simultaneous compactness for a finite family of actual cutoff coordinate changes, with
one indexing for every pair of chart windows and every scalar coordinate. -/
theorem exists_joint_body_firstJet_limit {n : ℕ} {m L r s : ℝ} (hsr : s < r)
    (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) {J A : Type*} [Finite J] [Finite A]
    (x : J → ∀ i, M i) (φ : J → ∀ i, OpenPartialHomeomorph (Euc n) (M i))
    (hφ : ∀ j i, IsEllipticChart (g i) m L (x j i) r (φ j i))
    (v : A → Euc n → ℝ) (hv : ∀ a, ContDiff ℝ ∞ (v a)) {K : Set (Euc n)}
    (hK : IsCompact K) (hKr : K ⊆ ball 0 r) (hsupp : ∀ a, support (v a) ⊆ K) :
    let f (j k : J) (a : A) (i : ℕ) := transplant (φ j i) r (v a) ∘ φ k i
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ j k a,
      ∃ G : closedBall (0 : Euc n) s → ℝ × (Euc n →L[ℝ] ℝ), Continuous G ∧
        TendstoUniformly (fun i (z : closedBall (0 : Euc n) s) =>
          (f j k a (σ i) z,fderiv ℝ (f j k a (σ i)) z.val)) G atTop := by
  classical
  let := Fintype.ofFinite J
  let := Fintype.ofFinite A
  let f (t : J × J × A) (i : ℕ) := transplant (φ t.1 i) r (v t.2.2) ∘ φ t.2.1 i
  let P (t : J × J × A) (σ : ℕ → ℕ) := ∃ G : closedBall (0 : Euc n) s → ℝ × (Euc n →L[ℝ] ℝ),
    Continuous G ∧ TendstoUniformly (fun i (z : closedBall (0 : Euc n) s) =>
      (f t (σ i) z,fderiv ℝ (f t (σ i)) z.val)) G atTop
  have all (S : Finset (J × J × A)) : ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ t ∈ S, P t σ := by
    induction S using Finset.induction_on with
    | empty => exact ⟨id,strictMono_id,by simp⟩
    | insert t S _ ih =>
      obtain ⟨σ,hσ,hprev⟩ := ih
      obtain ⟨τ,G,hτ,hc,ht⟩ := exists_body_chart_firstJet_limit hsr (fun i => M (σ i))
        (fun i => g (σ i)) (fun i => x t.1 (σ i)) (fun i => x t.2.1 (σ i))
        (fun i => φ t.1 (σ i)) (fun i => φ t.2.1 (σ i))
        (fun i => hφ t.1 (σ i)) (fun i => hφ t.2.1 (σ i)) (v t.2.2) (hv t.2.2) hK hKr (hsupp _)
      refine ⟨σ ∘ τ,hσ.comp hτ,fun a ha => ?_⟩
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact ⟨G,hc,ht⟩
      · obtain ⟨G',hc',ht'⟩ := hprev a ha
        refine ⟨G',hc',Metric.tendstoUniformly_iff.mpr (fun ε hε => ?_)⟩
        exact hτ.tendsto_atTop.eventually (Metric.tendstoUniformly_iff.mp ht' ε hε)
  obtain ⟨σ,hσ,hall⟩ := all Finset.univ
  exact ⟨σ,hσ,fun j k a => hall (j,k,a) (Finset.mem_univ _)⟩

end DifferentialGeometry.FourManifold
