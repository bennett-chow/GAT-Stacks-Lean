import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.Comparison.WindowCatalogue

/-! Joint compactness of marked scalar first jets and the actual harmonic body atlas. -/
noncomputable section
open Set Filter Metric Function Manifold
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.HarmonicRadius DifferentialGeometry.Geometry Geometry.Operator
  Geometry.Connection Geometry.Curvature Tensor0SBundle PoissonHessian
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u

theorem HasSmoothJetLimit.reindex {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {F : ℕ → E → V} {U : Set E}
    (H : HasSmoothJetLimit F U) {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) :
    HasSmoothJetLimit (fun i => F (σ i)) U :=
  ⟨fun i => H.smooth (σ i),H.jets.imp (fun _ ht => ht.reindex hσ)⟩

/-- Reindexing a convergent sequence of body atlases preserves both its sheets and its
ambient projection limits. -/
theorem IsConvergentBodyAtlas.reindex {n : ℕ} {M : ℕ → Type u}
    [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)]
    {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)} {J : Type*} [Fintype J]
    {x : J → ∀ i, M i} {φ : J → ∀ i, OpenPartialHomeomorph (Euc n) (M i)}
    {r s : ℝ} {b β : ContDiffBump (0 : Euc n)} (h : IsConvergentBodyAtlas g x φ r s b β)
    {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) :
    IsConvergentBodyAtlas (fun i => g (σ i)) (fun j i => x j (σ i))
      (fun j i => φ j (σ i)) r s b β := by
  exact ⟨fun j i => h.chart j (σ i),h.bump_inside,h.cutoff_inside,h.window_inside,
    fun k => (h.sheet k).reindex hσ,fun l => (h.projection l).reindex hσ⟩

/-- Smooth scalar observations of the original geometry with uniform value, gradient and
Hessian bounds have joint true first-jet limits in every marked harmonic chart. -/
theorem exists_marked_body_atlas_subsequence {n : ℕ} {m L r s A B C : ℝ} (hsr : s < r)
    (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) {J T : Type*} [Fintype J] [Finite T]
    (x : J → ∀ i, M i) (φ : J → ∀ i, OpenPartialHomeomorph (Euc n) (M i))
    (hφ : ∀ j i, IsEllipticChart (g i) m L (x j i) r (φ j i))
    (b β : ContDiffBump (0 : Euc n)) (hb : b.rOut < r) (hβ : β.rOut < s)
    (f : T → ∀ i, M i → ℝ) (hf : ∀ a i, ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (f a i)) (hC : 0 ≤ C)
    (hval : ∀ a i j z, z ∈ ball (0 : Euc n) r → ‖f a i (φ j i z)‖ ≤ A)
    (hgrad : ∀ a i j z, z ∈ ball (0 : Euc n) r →
      Real.sqrt (normGradSqFun (g i) (f a i) (φ j i z)) ≤ B)
    (hhess : ∀ a i j z, z ∈ ball (0 : Euc n) r →
      Real.sqrt (normSq0S (g i) (φ j i z) 2 (hessTensorAt (g i) (f a i) (φ j i z))) ≤ C) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ IsConvergentBodyAtlas (fun i => g (σ i)) (fun j i => x j (σ i))
      (fun j i => φ j (σ i)) r s b β ∧
      ∀ a j, HasSmoothJetLimit (fun i => f a (σ i) ∘ φ j (σ i)) (ball 0 s) := by
  classical
  let := Fintype.ofFinite T
  obtain ⟨τ,hτ,hbase⟩ := exists_convergentBodyAtlas hsr hφ hb hβ
  let F (t : T × J) (i : ℕ) := f t.1 i ∘ φ t.2 i
  let P (t : T × J) (σ : ℕ → ℕ) := HasSmoothJetLimit (fun i => F t (τ (σ i))) (ball 0 s)
  have hsm (t : T × J) (i : ℕ) : ContDiffOn ℝ ∞ (F t i) (ball 0 r) :=
    (hφ t.2 i).chart.contDiffOn_scalar_comp (hf t.1 i).contMDiffOn
  have hfin (D : Finset (T × J)) : ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ t ∈ D, P t σ := by
    induction D using Finset.induction_on with
    | empty => exact ⟨id,strictMono_id,by simp⟩
    | insert t D _ ih =>
      obtain ⟨σ,hσ,hprev⟩ := ih
      let ι := τ ∘ σ
      obtain ⟨ρ,G,hρ,hct,hconv⟩ := exists_uniform_firstJet_subseq hsr
        (fun i => F t (ι i)) (fun i => hsm t (ι i))
        (fun i z hz => hval t.1 (ι i) t.2 z (closedBall_subset_ball hsr hz))
        (fun i z hz => norm_fderiv_comp_le (hφ t.2 (ι i)) (hf t.1 (ι i)).contMDiffOn ⟨z,hz⟩
          (hgrad t.1 (ι i) t.2 z hz))
        (fun i z hz => norm_second_derivative_comp_chart_le (hφ t.2 (ι i)) (hf t.1 (ι i))
          ⟨z,hz⟩ hC (hgrad t.1 (ι i) t.2 z hz) (hhess t.1 (ι i) t.2 z hz))
      refine ⟨σ ∘ ρ,hσ.comp hρ,fun a ha => ?_⟩
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact ⟨fun i => (hsm a _).mono (ball_subset_ball hsr.le),
          tendstoFirstJetsOn_of_uniform_closedBall hct hconv⟩
      · have H := hprev a ha
        exact ⟨fun i => H.smooth (ρ i),H.jets.imp (fun _ h => h.reindex hρ.tendsto_atTop)⟩
  obtain ⟨ρ,hρ,Hall⟩ := hfin Finset.univ
  exact ⟨τ ∘ ρ,hτ.comp hρ,hbase.reindex hρ.tendsto_atTop,fun a j => Hall (a,j) (Finset.mem_univ _)⟩

end DifferentialGeometry.FourManifold
