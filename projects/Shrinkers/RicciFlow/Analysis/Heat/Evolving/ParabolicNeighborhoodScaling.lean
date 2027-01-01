/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ParabolicBall
import RicciFlow.Analysis.Heat.Evolving.KernelProbabilityScaling
import RicciFlow.Analysis.Parabolic.SpacetimeRescaling

/-! # Exact rescaling of actual smooth-kernel P-star neighborhoods -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry
open RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff ENNReal NNReal

namespace RicciFlow.Analysis.Heat.Evolving

open Pseudolocality

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]

/-- The actual P-star neighborhood is the affine preimage of the
rescaled one. All physical time restrictions are transported, including
invalid-center empty sets and zero spatial or time radii. The rescaled
certificate concerns the literal density; KernelScaling supplies it in
the regular compact connected domain. No transport conclusion is assumed. -/
theorem preimage_kernelParabolicNeighborhood_rescaled
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (c : ℝ≥0) (hc : 0 < (c : ℝ)) (t₀ : ℝ)
    (hK' : IsEvolvingHeatKernel (rescaledMetricFamily g c hc t₀)
      (c * (a - t₀)) (c * (b - t₀)) (rescaledKernel (Module.finrank ℝ E) K c t₀))
    (x : M × ℝ) (A Tm Tp : ℝ≥0) :
    (parabolicSpacetimeEquiv (c : ℝ) hc t₀) ⁻¹'
      kernelParabolicNeighborhood hK' (parabolicSpacetimeEquiv (c : ℝ) hc t₀ x)
        (NNReal.sqrt c * A) (c * Tm) (c * Tp) =
      kernelParabolicNeighborhood hK x A Tm Tp := by
  have hbase : (c : ℝ) * (x.2 - t₀) - (c : ℝ) * Tm =
      (c : ℝ) * (x.2 - Tm - t₀) := by ring
  have hupper : (c : ℝ) * (x.2 - t₀) + (c : ℝ) * Tp =
      (c : ℝ) * (x.2 + Tp - t₀) := by ring
  ext y
  simp only [mem_preimage, kernelParabolicNeighborhood, parabolicSpacetimeEquiv_apply,
    NNReal.coe_mul, Real.coe_sqrt, hbase, hupper]
  constructor
  · rintro ⟨hb, hxb, hy, hyb, hu, hw⟩
    have hb₀ : a ≤ x.2 - Tm :=
      (sub_le_sub_iff_right t₀).mp ((mul_le_mul_iff_right₀ hc).mp hb)
    have hxb₀ : x.2 ≤ b :=
      (sub_le_sub_iff_right t₀).mp ((mul_le_mul_iff_right₀ hc).mp hxb)
    have hy₀ : x.2 - Tm ≤ y.2 :=
      (sub_le_sub_iff_right t₀).mp ((mul_le_mul_iff_right₀ hc).mp hy)
    have hyb₀ : y.2 ≤ b :=
      (sub_le_sub_iff_right t₀).mp ((mul_le_mul_iff_right₀ hc).mp hyb)
    have hu₀ : y.2 ≤ x.2 + Tp :=
      (sub_le_sub_iff_right t₀).mp ((mul_le_mul_iff_right₀ hc).mp hu)
    refine ⟨hb₀, hxb₀, hy₀, hyb₀, hu₀, ?_⟩
    have hW := congrArg ENNReal.toReal (conjugateKernel_wassersteinOne_rescaled
      hK hc t₀ hK' hb₀ (sub_le_self _ Tm.coe_nonneg) hxb₀ hy₀ hyb₀ x.1 y.1)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hW
    exact (mul_lt_mul_iff_right₀ (Real.sqrt_pos.mpr hc)).mp (hW ▸ hw)
  · rintro ⟨hb, hxb, hy, hyb, hu, hw⟩
    refine ⟨mul_le_mul_of_nonneg_left (sub_le_sub_right hb t₀) hc.le,
      mul_le_mul_of_nonneg_left (sub_le_sub_right hxb t₀) hc.le,
      mul_le_mul_of_nonneg_left (sub_le_sub_right hy t₀) hc.le,
      mul_le_mul_of_nonneg_left (sub_le_sub_right hyb t₀) hc.le,
      mul_le_mul_of_nonneg_left (sub_le_sub_right hu t₀) hc.le, ?_⟩
    have hW := congrArg ENNReal.toReal (conjugateKernel_wassersteinOne_rescaled
      hK hc t₀ hK' hb (sub_le_self _ Tm.coe_nonneg) hxb hy hyb x.1 y.1)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hW
    rw [hW]
    exact mul_lt_mul_of_pos_left hw (Real.sqrt_pos.mpr hc)

/-- Actual P-star balls transport with their radius multiplied by
sqrt(c), including their complete physical time-domain convention. -/
theorem preimage_kernelParabolicBall_rescaled
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (c : ℝ≥0) (hc : 0 < (c : ℝ)) (t₀ : ℝ)
    (hK' : IsEvolvingHeatKernel (rescaledMetricFamily g c hc t₀)
      (c * (a - t₀)) (c * (b - t₀)) (rescaledKernel (Module.finrank ℝ E) K c t₀))
    (x : M × ℝ) (r : ℝ≥0) :
    (parabolicSpacetimeEquiv (c : ℝ) hc t₀) ⁻¹'
      kernelParabolicBall hK' (parabolicSpacetimeEquiv (c : ℝ) hc t₀ x)
        (NNReal.sqrt c * r) = kernelParabolicBall hK x r := by
  simpa only [kernelParabolicBall, mul_pow, NNReal.sq_sqrt] using
    preimage_kernelParabolicNeighborhood_rescaled hK c hc t₀ hK' x r (r ^ 2) (r ^ 2)

end RicciFlow.Analysis.Heat.Evolving
