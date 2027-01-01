/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Metric.Convergence.Compactness.Diagonal
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.AncientGluing
import Mathlib.Topology.UniformSpace.UniformConvergence

/-! # One subsequence and one ancient Ricci flow on overlapping windows -/

noncomputable section
set_option autoImplicit false

namespace RicciFlow.AncientWindows

open Set Filter Topology TopologicalSpace DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

/-- If uniform convergence can be extracted on each window from every starting
subsequence, one subsequence converges uniformly on every window to one field.
The values outside the union of the windows play no role. -/
theorem exists_common_limit_on_windows {A V : Type*} [UniformSpace V] [T2Space V]
    (K : ℕ → Set A) (f : ℕ → A → V)
    (hrefine : ∀ n (ρ : ℕ → ℕ), StrictMono ρ → ∃ τ : ℕ → ℕ, StrictMono τ ∧
      ∃ g : A → V, TendstoUniformlyOn (fun i => f (ρ (τ i))) g atTop (K n)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ g : A → V,
      ∀ n, TendstoUniformlyOn (fun i => f (σ i)) g atTop (K n) := by
  classical
  let P (n : ℕ) (ρ : ℕ → ℕ) := ∃ g : A → V,
    TendstoUniformlyOn (fun i => f (ρ i)) g atTop (K n)
  obtain ⟨σ, hσ, hP⟩ := exists_diag_subseq P hrefine (by
    rintro n ρ τ hτ ⟨g, hg⟩
    exact ⟨g, fun u hu => hτ.tendsto_atTop.eventually (hg u hu)⟩) (by
    rintro n ρ m ⟨g, hg⟩
    refine ⟨g, fun u hu => ?_⟩
    obtain ⟨j, hj⟩ := eventually_atTop.mp (hg u hu)
    apply eventually_atTop.mpr
    refine ⟨j + m, fun i hi => ?_⟩
    simpa only [Nat.sub_add_cancel (show m ≤ i by omega)] using hj (i - m) (by omega))
  choose g hg using hP
  let G (x : A) := if hx : ∃ n, x ∈ K n then g hx.choose x else g 0 x
  refine ⟨σ, hσ, G, fun n => (hg n).congr_right ?_⟩
  intro x hx
  have he : ∃ j, x ∈ K j := ⟨n, hx⟩
  dsimp only [G]
  rw [dite_eq_left he]
  exact tendsto_nhds_unique ((hg n).tendsto_at hx) ((hg he.choose).tendsto_at he.choose_spec)
-- End of exists_common_limit_on_windows

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Local limit solutions on growing backward windows fit together if their
metric pairings at each covered spacetime point are limits of the same real
sequence. The global metric family is determined at every nonpositive time. -/
theorem unique_ancient_flow_from_window_limits
    (U : ℕ → Opens M) (hU : Monotone U) (hcover : ∀ x : M, ∃ n, x ∈ U n)
    (g : ∀ n, ℝ → SmoothRiemannianMetric I (U n))
    (hg : ∀ n, IsSolutionOn ({ base.metric := g n } : SolutionOn (I := I) (M := U n)
      (RealTimeInterval.closed (-((n + 1 : ℕ) : ℝ)) 0 (neg_nonpos.mpr (Nat.cast_nonneg _)))))
    (a : ℕ → ℝ → (x : M) → TangentSpace I x → TangentSpace I x → ℝ)
    (hlim : ∀ n t, t ∈ Icc (-((n + 1 : ℕ) : ℝ)) 0 →
      ∀ (x : U n) (v w : TangentSpace I x),
        Tendsto (fun i => a i t x.val v w) atTop (𝓝 ((g n t).inner x v w))) :
    ∃ G : ℝ → SmoothRiemannianMetric I M,
      IsSolutionOn ({ base.metric := G } : SolutionOn (I := I) (M := M)
        (RealTimeInterval.infiniteClosed 0 0 le_rfl)) ∧
      (∀ n t, t ∈ Icc (-((n + 1 : ℕ) : ℝ)) 0 → (G t).restrictOpen (U n) = g n t) ∧
      ∀ G' : ℝ → SmoothRiemannianMetric I M,
        (∀ n t, t ∈ Icc (-((n + 1 : ℕ) : ℝ)) 0 → (G' t).restrictOpen (U n) = g n t) →
        ∀ t ≤ 0, G' t = G t := by
  have hcompat : ∀ n m, ∀ t ∈ Icc (-((n + 1 : ℕ) : ℝ)) 0,
      t ∈ Icc (-((m + 1 : ℕ) : ℝ)) 0 →
      (g n t).restrictOpenOfSubset (inf_le_left : U n ⊓ U m ≤ U n) =
        (g m t).restrictOpenOfSubset (inf_le_right : U n ⊓ U m ≤ U m) := by
    intro n m t hn hm
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    exact tendsto_nhds_unique (hlim n t hn ⟨x.val, x.property.1⟩ v w)
      (hlim m t hm ⟨x.val, x.property.2⟩ v w)
  obtain ⟨G, hsol, hG⟩ := exists_ancient_solution_of_compatible_open_cover U hU hcover g hg hcompat
  refine ⟨G, hsol, hG, fun G' hG' t ht => ?_⟩
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  obtain ⟨m, hm⟩ := hcover x
  obtain ⟨k, hk⟩ := exists_nat_ge (-t)
  let n := max m k
  have hxn : x ∈ U n := hU (le_max_left m k) hm
  have hkn : (k : ℝ) ≤ n := Nat.cast_le.mpr (le_max_right m k)
  have htwin : t ∈ Icc (-((n + 1 : ℕ) : ℝ)) 0 := ⟨by push_cast; linarith, ht⟩
  have h := (hG' n t htwin).trans (hG n t htwin).symm
  exact congrArg (fun m' : SmoothRiemannianMetric I (U n) => m'.inner ⟨x, hxn⟩ v w) h
-- End of unique_ancient_flow_from_window_limits

end RicciFlow.AncientWindows
