/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.Compactness.EventualCommonLimits
import RicciFlow.Analysis.Calculus.Compactness.UniformFullJetLimit
import RicciFlow.Analysis.Calculus.FullJetLipschitz
import DifferentialGeometry.Analysis.Calculus.Compactness.SmoothMap

/-! # A common smooth subsequence on closed convex observation sets -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology ContDiff NNReal
namespace RicciFlow.Analysis.Calculus.Compactness
variable {ι E : Type*} [Countable ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Eventual bounds for all actual full jets yield one common subsequence for
all compact convex observation sets and all orders. The derivative domain is
fixed separately for each set and every finite prefix may depend on that set
and order. -/
theorem exists_common_full_jet_limits
    (S Q : ι → Set E) (hS : ∀ i, UniqueDiffOn ℝ (S i))
    (hQ : ∀ i, Convex ℝ (Q i)) (hcompact : ∀ i, IsCompact (Q i))
    (hQS : ∀ i, Q i ⊆ S i) (f : ι → ℕ → E → ℝ)
    (hf : ∀ i, ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f i n) (S i))
    (hbound : ∀ i k, ∃ C : ℝ≥0, ∀ᶠ n in atTop,
      ∀ x ∈ Q i, ‖iteratedFDerivWithin ℝ k (f i n) (S i) x‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (g : ∀ p : ι × ℕ, E → E [×p.2]→L[ℝ] ℝ), StrictMono φ ∧
      ∀ p, ContinuousOn (g p) (Q p.1) ∧
        TendstoUniformlyOn (fun n => iteratedFDerivWithin ℝ p.2 (f p.1 (φ n)) (S p.1))
          (g p) atTop (Q p.1) := by
  let F (p : ι × ℕ) (n : ℕ) := iteratedFDerivWithin ℝ p.2 (f p.1 n) (S p.1)
  have hequi (p : ι × ℕ) : ∃ N : ℕ,
      Equicontinuous (fun n (x : Q p.1) => F p (N + n) x) := by
    obtain ⟨C, hC⟩ := hbound p.1 (p.2 + 1)
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((hf p.1).and hC)
    refine ⟨N, ?_⟩
    have hlip (n : ℕ) : LipschitzWith C (fun x : Q p.1 => F p (N + n) x) := by
      obtain ⟨hfn, hbn⟩ := hN (N + n) (Nat.le_add_right _ _)
      exact (lipschitzOnWith_iteratedFDerivWithin (hS p.1) (hQ p.1) (hQS p.1)
        hfn p.2 C hbn).to_restrict
    exact (LipschitzWith.uniformEquicontinuous _ _ hlip).equicontinuous
  have hb (p : ι × ℕ) : ∃ C : ℝ, ∀ᶠ n in atTop, ∀ x ∈ Q p.1, ‖F p n x‖ ≤ C := by
    obtain ⟨C, hC⟩ := hbound p.1 p.2
    exact ⟨C, hC⟩
  let (p : ι × ℕ) : FiniteDimensional ℝ (E [×p.2]→L[ℝ] ℝ) :=
    DifferentialGeometry.CheegerGromovCompactness.cmm_finiteDimensional p.2
  exact exists_common_uniform_limits_of_eventual_bounds (fun p : ι × ℕ => Q p.1)
    (fun p => hcompact p.1) F hequi hb

/-- One common subsequence converges smoothly on countably many compact convex
regular closed sets, including all faces and corners. The limit's actual jets
are taken within the observation set, and the approximant jets retain their
original larger derivative domains. -/
theorem exists_common_smooth_closed_set_limits
    (S Q : ι → Set E) (hS : ∀ i, UniqueDiffOn ℝ (S i))
    (hQ : ∀ i, Convex ℝ (Q i)) (hcompact : ∀ i, IsCompact (Q i))
    (hQD : ∀ i, UniqueDiffOn ℝ (Q i)) (hQS : ∀ i, Q i ⊆ S i)
    (hreg : ∀ i, closure (interior (Q i)) = Q i) (f : ι → ℕ → E → ℝ)
    (hf : ∀ i, ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f i n) (S i))
    (hbound : ∀ i k, ∃ C : ℝ≥0, ∀ᶠ n in atTop,
      ∀ x ∈ Q i, ‖iteratedFDerivWithin ℝ k (f i n) (S i) x‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (u : ι → E → ℝ), StrictMono φ ∧
      ∀ i, ContDiffOn ℝ ∞ (u i) (Q i) ∧
        TendstoUniformlyOn (fun n => f i (φ n)) (u i) atTop (Q i) ∧
        ∀ k, TendstoUniformlyOn
          (fun n => iteratedFDerivWithin ℝ k (f i (φ n)) (S i))
          (iteratedFDerivWithin ℝ k (u i) (Q i)) atTop (Q i) := by
  obtain ⟨φ, g, hφ, hg⟩ := exists_common_full_jet_limits S Q hS hQ hcompact hQS f hf hbound
  have hl (i : ι) := exists_smooth_limit_of_uniform_full_jet_limits
    (hS i) (hQ i) (hQD i) (hQS i) (hreg i) (hφ.tendsto_atTop.eventually (hf i))
    (fun k => g (i, k)) (fun k => (hg (i, k)).2)
  choose u hu using hl
  refine ⟨φ, u, hφ, ?_⟩
  intro i
  refine ⟨(hu i).1, (hu i).2.1, ?_⟩
  intro k
  exact ((hg (i, k)).2).congr_right (fun x hx => (hu i).2.2 k hx)

end RicciFlow.Analysis.Calculus.Compactness
