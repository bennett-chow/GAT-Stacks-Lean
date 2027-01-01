/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.DiagonalTangentScales
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.DiagonalPhysicalWindows

/-! # Transferring finite geometric bounds from round diagonals to individual tangent rows -/
noncomputable section
open Set Filter Function MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped NNReal ENNReal Topology
namespace BryantBlueprint.SphericalEnd
universe u v

private theorem eventually_rows_of_subsequence_thresholds (G : ℕ → ℕ → Prop)
    (h : ∀ σ : ℕ → ℕ, StrictMono σ → ∃ K : ℕ → ℕ, ∀ k : ℕ → ℕ,
      (∀ i, K i ≤ k i) → ∃ i, G (σ i) (k i)) :
    ∀ᶠ j in atTop, ∀ᶠ n in atTop, G j n := by
  by_contra hn
  obtain ⟨σ,hσ,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  obtain ⟨K,hK⟩ := h σ hσ
  choose k hbadk hdeep using fun i =>
    ((not_eventually.mp (hbad i)).and_eventually (eventually_ge_atTop (K i))).exists
  obtain ⟨i,hi⟩ := hK k hdeep
  exact hbadk i hi

/-- A fixed-order geometric condition detected somewhere along every diagonal at the
measured seed holds eventually in each sufficiently late row, on the same steady
dilations as the inner tangent. The quantifiers permit the inner threshold to
depend on the row. -/
theorem eventually_rows_of_tangent_diagonals {I : Set ℝ} (F : MetricFlow.{u} I)
    (t : I) (x : F.Slice t) (hI : Iic (t : ℝ) ⊆ I)
    (V : ℕ → MetricFlowPair.{u} (Iic (0 : ℝ))) (Q : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (hQ : Q.HasSingletonSlice 0) (l : ℕ → ℕ → ℝ≥0) [hl : ∀ i k, NeZero (l i k)]
    (hz : ∀ i, Tendsto (fun k => (l i k : ℝ)) atTop (𝓝 0))
    (hrow : ∀ i, F.IsTangentFlowAlong t x (V i) (l i))
    (hlim : ∀ T : ℝ, 0 < T → Tendsto (fun i => modelWindowDistance (V i) Q T) atTop (𝓝 0))
    (G : ℕ → ℕ → Prop)
    (hseed : ∀ σ : ℕ → ℕ, StrictMono σ → ∀ k : ℕ → ℕ,
      Tendsto (fun i => (l (σ i) (k i) : ℝ)) atTop (𝓝 0) →
      @IsTangentFlowAlong I F t x Q (fun i => l (σ i) (k i)) (fun i => hl (σ i) (k i)) →
      ∃ i, G (σ i) (k i)) : ∀ᶠ j in atTop, ∀ᶠ n in atTop, G j n := by
  apply eventually_rows_of_subsequence_thresholds
  intro σ hσ
  obtain ⟨K,hK⟩ := exists_tail_diagonal_tangent_scales F t x hI (V ∘ σ) Q hQ
    (fun i => l (σ i)) (fun i => hz (σ i)) (fun i => hrow (σ i)) (fun T hT =>
      (hlim T hT).comp hσ.tendsto_atTop)
  exact ⟨K,fun k hk => hseed σ hσ k (hK k hk).1 (hK k hk).2⟩

/-- The same transfer on the actual closed physical flows keeps their own original
row correspondences and all their marked data. A single complete separable
correspondence realizes every sufficiently deep outer selection. -/
theorem eventually_rows_of_physical_diagonals {I : ℕ → ℕ → Set ℝ}
    (X : ∀ i k, MetricFlowPair.{u} (I i k)) (V : ℕ → MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Q : MetricFlowPair.{u} (Iic (0 : ℝ))) {A : ℕ → Set ℝ}
    (C : ∀ i, Correspondence.{u, v} (fun o => (windowFamily (X i) (V i) o).flow) (A i))
    (hc : ∀ i, ConvergesWithinOnCompacts (windowFamily (X i) (V i)) (C i) ∅)
    (hlim : ∀ T : ℝ, 0 < T → Tendsto (fun i => modelWindowDistance (V i) Q T) atTop (𝓝 0))
    (G : ℕ → ℕ → Prop)
    (hseed : ∀ σ : ℕ → ℕ, StrictMono σ → ∀ k : ℕ → ℕ,
      let P := windowFamily (fun i => X (σ i) (k i)) Q
      ∀ D : Correspondence.{u, u} (fun o => (P o).flow) (Iic 0),
        (∀ t, CompleteSpace (D.Space t)) → (∀ t, TopologicalSpace.SeparableSpace (D.Space t)) →
          D.times none = Q.times → ConvergesWithinOnCompacts P D ∅ → ∃ i, G (σ i) (k i)) :
    ∀ᶠ j in atTop, ∀ᶠ n in atTop, G j n := by
  apply eventually_rows_of_subsequence_thresholds
  intro σ hσ
  obtain ⟨K,hK⟩ := exists_tail_diagonal_physical_windows (fun i => X (σ i)) (V ∘ σ) Q
    (fun i => C (σ i)) (fun i => hc (σ i)) (fun T hT => (hlim T hT).comp hσ.tendsto_atTop)
  refine ⟨K,fun k hk => ?_⟩
  obtain ⟨D,hd,hs,ht,hh⟩ := hK k hk
  exact hseed σ hσ k D hd hs ht hh

end BryantBlueprint.SphericalEnd
