/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.ApproximationLipschitzExtension

/-! Finite coordinate families extend through the same approximate isometry. -/
noncomputable section
open Set Metric
open scoped NNReal

/-- The finite product of scalar distortion extensions retains one common map,
a common supremum-metric Lipschitz bound and the uniform coordinate error. -/
theorem LipschitzWith.exists_pi_extension_of_distortion
    {X Z ι : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Z] [Nonempty X] [Fintype ι]
    {u : X → ι → ℝ} {K : ℝ≥0} (hu : LipschitzWith K u)
    (F : X → Z) {δ : ℝ}
    (hF : ∀ x y, |dist (F x) (F y) - dist x y| ≤ δ) :
    ∃ v : Z → ι → ℝ, LipschitzWith K v ∧ ∀ x, dist (v (F x)) (u x) ≤ K * δ := by
  have hc (j : ι) : LipschitzWith K (fun x => u x j) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact (dist_le_pi_dist _ _ j).trans (hu.dist_le_mul x y)
  choose V hV he using fun j => (hc j).exists_extension_of_distortion F hF
  have hδ : 0 ≤ δ := by
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    simpa only [dist_self, sub_self, abs_zero] using hF x x
  refine ⟨fun z j => V j z, ?_, ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    exact (dist_pi_le_iff (mul_nonneg K.coe_nonneg dist_nonneg)).2
      (fun j => (hV j).dist_le_mul x y)
  · intro x
    apply (dist_pi_le_iff (mul_nonneg K.coe_nonneg hδ)).2
    intro j
    simpa only [Real.dist_eq] using he j x
