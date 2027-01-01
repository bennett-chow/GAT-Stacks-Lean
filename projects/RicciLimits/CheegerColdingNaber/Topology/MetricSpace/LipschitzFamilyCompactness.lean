/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.LipschitzCompactness

/-! Simultaneous scalar compactness for any countable coordinate family. -/
noncomputable section
open Set Filter Metric
open scoped Topology NNReal BoundedContinuousFunction

/-- One subsequence converges uniformly at every fixed member of a countable
family of bounded Lipschitz approximation scales. -/
theorem exists_tendstoUniformly_subseq_of_lipschitz_family
    {X ι : Type*} [PseudoMetricSpace X] [CompactSpace X] [Countable ι]
    {K : ι → ℝ≥0} {B : ι → ℝ} {f : ℕ → ι → X → ℝ}
    (hf : ∀ i m, LipschitzWith (K m) (f i m)) (hB : ∀ i m x, |f i m x| ≤ B m) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ι → X → ℝ,
      (∀ m, LipschitzWith (K m) (g m)) ∧ (∀ m x, |g m x| ≤ B m) ∧
      ∀ m, TendstoUniformly (fun i => f (φ i) m) (g m) atTop := by
  let F : ℕ → ι → X →ᵇ ℝ := fun i m =>
    BoundedContinuousFunction.mkOfCompact ⟨f i m, (hf i m).continuous⟩
  have hc (m : ι) : IsCompact (closure (range (fun i => F i m))) := by
    have heq : Equicontinuous ((↑) : range (fun i => F i m) → X → ℝ) := by
      apply Metric.equicontinuous_of_continuity_modulus (fun r : ℝ => (K m : ℝ) * r)
        (by simpa only [Pi.mul_apply, mul_zero] using!
          (continuous_const.mul continuous_id :
            Continuous (fun r : ℝ => (K m : ℝ) * r)).tendsto 0)
      intro x y j
      obtain ⟨i, hi⟩ := j.property
      rw [← hi]
      exact (hf i m).dist_le_mul x y
    exact BoundedContinuousFunction.arzela_ascoli (Icc (-(B m)) (B m)) isCompact_Icc
      (range (fun i => F i m))
      (fun h x hh => by obtain ⟨i, rfl⟩ := hh; exact abs_le.mp (hB i m x)) heq
  obtain ⟨g, _, φ, hφ, ht⟩ := (isCompact_pi_infinite hc).tendsto_subseq
    (fun i m => subset_closure (mem_range_self i))
  have hu (m : ι) : TendstoUniformly (fun i => f (φ i) m) (g m) atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp ((tendsto_pi_nhds.mp ht) m)
  refine ⟨φ, hφ, (fun m => g m), ?_, ?_, hu⟩
  · intro m
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact le_of_tendsto (((hu m).tendsto_at x).dist ((hu m).tendsto_at y))
      (Filter.Eventually.of_forall fun i => (hf (φ i) m).dist_le_mul x y)
  · intro m x
    exact le_of_tendsto ((hu m).tendsto_at x).abs
      (Filter.Eventually.of_forall fun i => hB (φ i) m x)
