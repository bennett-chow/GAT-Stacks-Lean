/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.ScaledLocalRicciCutoff

/-! Actual uniform cutoff families along sequences with vanishing Ricci error. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Vanishing Ricci error constructs one tail of genuine compact smooth
cutoffs with a common dimension-and-radius bound, on varying manifolds. -/
theorem exists_tail_uniform_smooth_cutoffs_of_ricci_error
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E) {ρ : ℝ} (hρ : 0 < ρ)
    (κ : ℕ → ℝ) (hκzero : Tendsto κ atTop (𝓝 0))
    (hRic : ∀ i, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) (2 * ρ)) (-κ i)) :
    ∃ N : ℕ, ∃ φ : ∀ i, M (i + N) → ℝ,
      (∀ i, ContMDiff I 𝓘(ℝ) ∞ (φ i)) ∧
      (∀ i, HasCompactSupport (φ i)) ∧
      (∀ i, tsupport (φ i) ⊆ riemannianClosedBallOf (g (i + N)) (o (i + N)) (3 / 2 * ρ)) ∧
      (∀ i x, φ i x ∈ Icc (0 : ℝ) 1) ∧
      (∀ i, EqOn (φ i) (fun _ => 1) (riemannianClosedBallOf (g (i + N)) (o (i + N)) ρ)) ∧
      (∀ i x, normGradSqFun (g (i + N)) (φ i) x ≤
        Analysis.localRicciCutoffBound (Module.finrank ℝ E) / ρ ^ 2) ∧
      (∀ i x, |laplacian (LeviCivita (g (i + N))) (g (i + N)) (φ i) x| ≤
        Analysis.localRicciCutoffBound (Module.finrank ℝ E) / ρ ^ 2) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  classical
  have hm : 0 < ((Module.finrank ℝ E - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < Module.finrank ℝ E - 1 by omega)
  have hthreshold : 0 < ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / ρ ^ 2 :=
    div_pos hm (sq_pos_of_pos hρ)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hκzero.eventually (gt_mem_nhds hthreshold))
  have hcut (i : ℕ) := exists_smooth_cutoff_of_local_ricci_at_radius
    (g (i + N)) (hg (i + N)) hn (o (i + N)) hρ (by
      intro x hx v
      have hcoef : -((Module.finrank ℝ E - 1 : ℕ) : ℝ) / ρ ^ 2 ≤ -κ (i + N) := by
        have hh := hN (i + N) (Nat.le_add_left N i)
        rw [neg_div]
        linarith
      exact (mul_le_mul_of_nonneg_right hcoef
        (metric_inner_self_nonneg (g (i + N)) x v)).trans (hRic (i + N) x hx v))
  choose φ hφ hφc hφK hφrange hφone hG hΔ using hcut
  exact ⟨N, φ, hφ, hφc, hφK, hφrange, hφone, hG, hΔ⟩
end DifferentialGeometry
