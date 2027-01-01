/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.ChartJetParameter
import RicciFlow.Analysis.Manifold.ChartJetSub
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Actual uniform convergence from finite chart observations

A covering family controls every original scalar value with constant one.
Convergence of actual observations therefore gives uniform convergence of the
original functions, with no fabricated field of compatible jets.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
namespace ChartedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
private local instance {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) :
    NormedAddCommGroup (FiniteChartJetSpace K m) := by
  dsimp only [FiniteChartJetSpace]
  infer_instance
private local instance {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) :
    NormedSpace ℝ (FiniteChartJetSpace K m) := by
  dsimp only [FiniteChartJetSpace]
  infer_instance

/-- The actual finite observation norm controls every original scalar value
with the same constant one throughout the manifold. -/
theorem norm_apply_le_finiteChartJetObservation {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore I M)
    (hcover : ∀ y : M, ∃ i, y ∈ (extChartAt I (K i).center).symm '' (K i).carrier)
    (m : ℕ) (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) m φ) (x : M) :
    ‖φ x‖ ≤ ‖finiteChartJetObservation K m φ hφ‖ := by
  obtain ⟨i, y, hy, rfl⟩ := hcover x
  have h := norm_iteratedFDeriv_le_finiteChartJetObservation K m φ hφ i y hy 0 (by omega)
  simpa only [norm_iteratedFDeriv_zero, Function.comp_apply] using h

/-- Convergence of actual observations gives genuine uniform convergence of
the underlying scalar functions along any filter eventually in their domain. -/
theorem tendstoUniformly_of_finiteChartJetFamily {ι P : Type*} [Finite ι]
    (K : ι → CompactPreferredChartCore I M)
    (hcover : ∀ y : M, ∃ i, y ∈ (extChartAt I (K i).center).symm '' (K i).carrier)
    (m : ℕ) (T : Set P) (f : P → M → ℝ)
    (hf : ∀ p ∈ T, ContMDiff I 𝓘(ℝ, ℝ) m (f p))
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) m φ)
    (l : Filter P) (hl : ∀ᶠ p in l, p ∈ T)
    (hlim : Tendsto (finiteChartJetFamily K m T f hf) l
      (𝓝 (finiteChartJetObservation K m φ hφ))) :
    TendstoUniformly f φ l := by
  let := Fintype.ofFinite ι
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [hl, (Metric.tendsto_nhds.mp hlim) ε hε] with p hp he
  intro x
  have h := norm_apply_le_finiteChartJetObservation K hcover m (φ - f p)
    (hφ.sub (hf p hp)) x
  rw [finiteChartJetObservation_sub K m φ (f p) hφ (hf p hp)] at h
  rw [finiteChartJetFamily_eq K m T f hf hp (hf p hp)] at he
  rw [dist_comm, dist_eq_norm] at he
  exact (show dist (φ x) (f p x) ≤
    ‖finiteChartJetObservation K m φ hφ - finiteChartJetObservation K m (f p) (hf p hp)‖ by
      simpa only [dist_eq_norm, Pi.sub_apply] using h).trans_lt he

end ChartedSpace
