/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.GaussianQuantile
/-! # Interior limits of Gaussian profiles with converging Lipschitz constants -/
open Set Filter
open scoped NNReal Topology
namespace Bamler
/-- If profiles converge pointwise to interior values and the Lipschitz
constants converge, the limiting profile has an actual preimage with the
limiting Lipschitz constant. Arbitrary nontrivial filters are allowed. -/
theorem exists_lipschitz_gaussianProfile_limit
    {X ι : Type*} [PseudoMetricSpace X] {l : Filter ι} [l.NeBot]
    {g : ι → X → ℝ} {L : ι → ℝ≥0} {L₀ : ℝ≥0}
    (hL : Tendsto L l (𝓝 L₀)) (hg : ∀ n, LipschitzWith (L n) (g n))
    {u : X → ℝ} (hu : ∀ x, u x ∈ Ioo (0 : ℝ) 1)
    (hprof : ∀ x, Tendsto (fun n => gaussianProfile (g n x)) l (𝓝 (u x))) :
    ∃ f : X → ℝ, LipschitzWith L₀ f ∧ ∀ x, u x = gaussianProfile (f x) := by
  let f (x : X) := gaussianQuantile ⟨u x, hu x⟩
  have hlim (x : X) : Tendsto (fun n => g n x) l (𝓝 (f x)) := by
    have hh : Tendsto (fun n => (⟨gaussianProfile (g n x), gaussianProfile_mem_Ioo _⟩ :
        Ioo (0 : ℝ) 1)) l (𝓝 ⟨u x, hu x⟩) := tendsto_subtype_rng.mpr (hprof x)
    have hq := gaussianProfileOrderIso.symm.continuous.continuousAt.tendsto.comp hh
    change Tendsto (fun n => gaussianQuantile
      ⟨gaussianProfile (g n x), gaussianProfile_mem_Ioo _⟩) l (𝓝 (f x)) at hq
    simpa only [gaussianQuantile_gaussianProfile] using hq
  refine ⟨f, LipschitzWith.of_dist_le_mul (fun x y => ?_), fun x => ?_⟩
  · exact le_of_tendsto_of_tendsto ((hlim x).dist (hlim y))
      ((continuous_subtype_val.tendsto L₀ |>.comp hL).mul_const (dist x y))
      (Eventually.of_forall fun n => (hg n).dist_le_mul x y)
  · exact (gaussianProfile_gaussianQuantile ⟨u x, hu x⟩).symm
end Bamler
