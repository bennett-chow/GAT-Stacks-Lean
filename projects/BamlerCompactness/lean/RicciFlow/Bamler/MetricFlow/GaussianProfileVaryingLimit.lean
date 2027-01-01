/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.GaussianQuantile
/-! # Gaussian profile limits with changing source metrics -/
open Set Filter
open scoped NNReal Topology
namespace Bamler
/-- Gaussian profiles on varying pseudometric source spaces have an exact Lipschitz
limit when the sampled pairwise distances and Lipschitz constants converge.
The sampling maps need not be continuous or Lipschitz; the filter is arbitrary
and nontrivial, and the limiting profile takes values in the open unit interval. -/
theorem exists_lipschitz_gaussianProfile_limit_of_distance_limit
    {ι Y : Type*} {X : ι → Type*} [∀ n, PseudoMetricSpace (X n)]
    [PseudoMetricSpace Y] {l : Filter ι} [l.NeBot]
    (p : ∀ n, Y → X n)
    (hd : ∀ x y, Tendsto (fun n => dist (p n x) (p n y)) l (𝓝 (dist x y)))
    {g : ∀ n, X n → ℝ} {L : ι → ℝ≥0} {L₀ : ℝ≥0}
    (hL : Tendsto L l (𝓝 L₀)) (hg : ∀ n, LipschitzWith (L n) (g n))
    {u : Y → ℝ} (hu : ∀ x, u x ∈ Ioo (0 : ℝ) 1)
    (hprof : ∀ x, Tendsto (fun n => gaussianProfile (g n (p n x))) l (𝓝 (u x))) :
    ∃ f : Y → ℝ, LipschitzWith L₀ f ∧ ∀ x, u x = gaussianProfile (f x) := by
  let f (x : Y) := gaussianQuantile ⟨u x, hu x⟩
  have hlim (x : Y) : Tendsto (fun n => g n (p n x)) l (𝓝 (f x)) := by
    have hh : Tendsto (fun n => (⟨gaussianProfile (g n (p n x)), gaussianProfile_mem_Ioo _⟩ :
        Ioo (0 : ℝ) 1)) l (𝓝 ⟨u x, hu x⟩) := tendsto_subtype_rng.mpr (hprof x)
    have hq := gaussianProfileOrderIso.symm.continuous.continuousAt.tendsto.comp hh
    change Tendsto (fun n => gaussianQuantile
      ⟨gaussianProfile (g n (p n x)), gaussianProfile_mem_Ioo _⟩) l (𝓝 (f x)) at hq
    simpa only [gaussianQuantile_gaussianProfile] using hq
  refine ⟨f, LipschitzWith.of_dist_le_mul (fun x y => ?_), fun x => ?_⟩
  · exact le_of_tendsto_of_tendsto ((hlim x).dist (hlim y))
      ((continuous_subtype_val.tendsto L₀ |>.comp hL).mul (hd x y))
      (Eventually.of_forall fun n => (hg n).dist_le_mul (p n x) (p n y))
  · exact (gaussianProfile_gaussianQuantile ⟨u x, hu x⟩).symm
end Bamler
