/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.Compactness.StrongChart
import DifferentialGeometry.Analysis.Integration.Lp.Compact
import DifferentialGeometry.Analysis.Integration.LpNorm
import Mathlib.MeasureTheory.Function.L2Space

/-! # Strong L² limits of the partial derivatives on compact parameter sets -/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace DifferentialGeometry.HarmonicRadius
open Tensor.Coordinates

theorem dist_toLp_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    dist (hf.toLp f) (hg.toLp g) ^ 2 = ∫ x, (f x - g x) ^ 2 ∂μ := by
  rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp]
  exact (Analysis.Integration.integral_sq_eq_l2 (hf.sub hg)).symm

theorem exists_strong_partial_limit {n : ℕ} {S U : Set (Coordinates n)}
    (hS : IsCompact S) (hU : IsOpen U) (hSU : S ⊆ U) {u : ℕ → Coordinates n → ℝ}
    (hu : ∀ i, ContDiffOn ℝ ∞ (u i) U)
    (hc : ∀ ε > 0, ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
      (∫ x in S, ∑ k : ModelIndex n, (partialDeriv k (u i) x - partialDeriv k (u j) x) ^ 2) < ε)
    (k : ModelIndex n) :
    ∃ (hf : ∀ i, MemLp (partialDeriv k (u i)) 2 (volume.restrict S))
      (D : Lp ℝ 2 (volume.restrict S)),
      Tendsto (fun i => (hf i).toLp _) atTop (𝓝 D) := by
  have hcont (i l) := (contDiffOn_partialDeriv hU (hu i) l).continuousOn.mono hSU
  have hf (i l) : MemLp (partialDeriv l (u i)) 2 (volume.restrict S) :=
    MeasureTheory.ContinuousOn.memLp_restrict_compact hS (hcont i l) 2
  refine ⟨fun i => hf i k, cauchySeq_tendsto_of_complete ?_⟩
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := hc (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N, fun i hi j hj => ?_⟩
  have hsq (l) : IntegrableOn (fun x => (partialDeriv l (u i) x - partialDeriv l (u j) x) ^ 2) S :=
    ((hcont i l).sub (hcont j l)).pow 2 |>.integrableOn_compact hS
  have hle : (∫ x in S, (partialDeriv k (u i) x - partialDeriv k (u j) x) ^ 2) ≤
      ∫ x in S, ∑ l, (partialDeriv l (u i) x - partialDeriv l (u j) x) ^ 2 :=
    integral_mono (hsq k) (integrable_finsetSum _ fun l _ => hsq l)
      (fun x => Finset.single_le_sum
        (f := fun l => (partialDeriv l (u i) x - partialDeriv l (u j) x) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ k))
  have hdist := (dist_toLp_sq (hf i k) (hf j k)).trans_lt (hle.trans_lt (hN i hi j hj))
  exact (sq_lt_sq₀ dist_nonneg hε.le).mp hdist

end DifferentialGeometry.HarmonicRadius
