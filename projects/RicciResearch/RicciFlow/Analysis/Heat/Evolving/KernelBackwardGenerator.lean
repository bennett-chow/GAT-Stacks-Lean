/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelTaylorEstimate
/-!
# The elapsed-time generator of backward heat expectations

The actual uniform Taylor remainder gives the right derivative at zero.
For moving tests it is `Delta - partial_time`; for fixed spatial tests it
is the metric Laplacian with the normalization used in the manuscript.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open scoped Topology Manifold ContDiff
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

/-- The right generator in elapsed backward time, for smooth moving data,
is the negative actual parabolic residual. The terminal time may be the
right endpoint of the closed slab; its time derivative is taken within it. -/
theorem tendsto_kernelEvolution_backward_moving_generator
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hat : a < t) (htb : t ≤ b) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Icc a b ×ˢ univ)) (x : M) :
    Tendsto (fun h : ℝ => (kernelEvolution g K (t - h) (u (t - h)) t x - u t x) / h)
      (𝓝[>] 0) (𝓝 (-parabolicResidualWithin g (Icc a b) u t x)) := by
  obtain ⟨C, _, hb⟩ := exists_uniform_kernelEvolution_moving_second_order_bound
    hK hg (hat.trans_le htb) u hu
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (g := fun h : ℝ => C * h) (Eventually.of_forall (fun _ => norm_nonneg _))
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr hat))] with h hh hsmall
    have hpos : 0 < h := hh
    have has : a ≤ t - h := by linarith only [hsmall]
    have hst : t - h ≤ t := by linarith only [hpos]
    have he := hb (t - h) t has hst htb x
    rw [show t - (t - h) = h by ring] at he
    have halg : (kernelEvolution g K (t - h) (u (t - h)) t x - u t x) / h -
        (-parabolicResidualWithin g (Icc a b) u t x) =
        (kernelEvolution g K (t - h) (u (t - h)) t x - u t x -
          h * (-parabolicResidualWithin g (Icc a b) u t x)) / h := by
      field_simp
    rw [halg, norm_div, Real.norm_of_nonneg hpos.le]
    exact (div_le_iff₀ hpos).mpr (by
      simpa only [mul_neg, sub_neg_eq_add, pow_two, mul_assoc] using he)
  · simpa only [mul_zero, id_eq] using (tendsto_const_nhds (x := C)).mul
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0))

/-- For fixed smooth spatial data, the backward heat generator is the
terminal metric Laplacian, including a terminal time at the slab endpoint. -/
theorem tendsto_kernelEvolution_backward_generator
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hat : a < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (x : M) :
    Tendsto (fun h : ℝ => (kernelEvolution g K (t - h) φ t x - φ x) / h)
      (𝓝[>] 0) (𝓝 (sliceLaplacian g t φ x)) := by
  simpa only [parabolicResidualWithin, derivWithin_fun_const, Pi.zero_apply,
    zero_sub, neg_neg] using tendsto_kernelEvolution_backward_moving_generator
      hK hg hat htb (fun _ => φ) (hφ.comp contMDiff_snd).contMDiffOn x

end RicciFlow.Analysis.Heat.Evolving
