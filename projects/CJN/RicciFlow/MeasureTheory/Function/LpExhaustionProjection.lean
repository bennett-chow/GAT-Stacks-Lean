/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.MeasureTheory.Function.LpZeroExtensionAdjoint
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# L² projections along measurable exhaustions

Restriction followed by zero extension is multiplication by the actual indicator.
For an almost-everywhere covering family, these orthogonal projections converge
strongly to the identity. No finite total measure is required.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace MeasureTheory.Lp
variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}

/-- The zero-extension range projection is multiplication by the set indicator. -/
theorem coeFn_zeroExtend_adjoint_projection (hs : MeasurableSet s)
    (f : Lp ℝ 2 μ) :
    ((zeroExtendₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) hs)
      ((zeroExtendₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) hs).toContinuousLinearMap.adjoint f) :
      α → ℝ) =ᵐ[μ] s.indicator f := by
  have ha := coeFn_zeroExtend_adjoint hs f
  rw [EventuallyEq, ae_restrict_iff' hs] at ha
  filter_upwards [coeFn_zeroExtend hs
    ((zeroExtendₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) hs).toContinuousLinearMap.adjoint f), ha]
    with x hx ha
  change zeroExtend hs _ x = s.indicator f x
  rw [hx]
  by_cases hxs : x ∈ s
  · simp only [indicator_of_mem hxs, ha hxs]
  · simp only [indicator_of_notMem hxs]

/-- The projection pairing is the squared L² mass on the restricted set. -/
theorem zeroExtend_adjoint_projection_inner (hs : MeasurableSet s)
    (f : Lp ℝ 2 μ) :
    inner ℝ ((zeroExtendₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) hs)
      ((zeroExtendₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) hs).toContinuousLinearMap.adjoint f)) f =
      ∫ x in s, inner ℝ (f x) (f x) ∂μ := by
  rw [L2.inner_def, ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [coeFn_zeroExtend_adjoint_projection hs f] with x hx
  rw [hx]
  by_cases hxs : x ∈ s
  · simp only [indicator_of_mem hxs]
  · simp only [indicator_of_notMem hxs, inner_zero_left]

/-- An almost-everywhere covering family of L² range projections converges strongly to the
identity. -/
theorem tendsto_zeroExtend_adjoint_projection {l : Filter ι}
    [l.IsCountablyGenerated] {s : ι → Set α} (hs : AECover μ l s) (f : Lp ℝ 2 μ) :
    Tendsto (fun i => (zeroExtendₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) (hs.measurableSet i))
      ((zeroExtendₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2)
        (hs.measurableSet i)).toContinuousLinearMap.adjoint f))
      l (𝓝 f) := by
  let E := fun i => zeroExtendₗᵢ (μ := μ) (𝕜 := ℝ) (E := ℝ) (p := 2) (hs.measurableSet i)
  let P := fun i => E i ((E i).toContinuousLinearMap.adjoint f)
  have hnorm (i : ι) : ‖P i - f‖ ^ 2 = ‖f‖ ^ 2 - inner ℝ (P i) f := by
    have he : ‖P i‖ ^ 2 = inner ℝ (P i) f := by
      dsimp only [P]
      rw [(E i).norm_map, ← real_inner_self_eq_norm_sq]
      exact (E i).toContinuousLinearMap.adjoint_inner_right _ f
    rw [norm_sub_sq_real, he]
    ring
  have hinner : Tendsto (fun i => inner ℝ (P i) f) l (𝓝 (‖f‖ ^ 2)) := by
    convert hs.integral_tendsto_of_countably_generated (L2.integrable_inner (𝕜 := ℝ) f f) using 1
    · funext i
      exact zeroExtend_adjoint_projection_inner (hs.measurableSet i) f
    · rw [← L2.inner_def, real_inner_self_eq_norm_sq]
  have hsquare : Tendsto (fun i => ‖P i - f‖ ^ 2) l (𝓝 0) := by
    simpa only [hnorm, sub_self] using
      (tendsto_const_nhds : Tendsto (fun _ : ι => ‖f‖ ^ 2) l (𝓝 (‖f‖ ^ 2))).sub hinner
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsquare.sqrt
end MeasureTheory.Lp
