/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Parabolic.RegularExhaustionPointwiseOffDiagonal
import RicciFlow.Analysis.HeatKernel.RegularExhaustionKernelUpperBound

/-!
# Local L2 tails of the actual complete heat kernel

The proved separated-data pointwise bound applies to the actual indicator
restriction of the Riesz kernel row. Its pairing with the full row is the
restricted square norm, so cancellation gives a Gaussian L2 tail bound.
The estimate retains the unit-radius Ricci hypothesis and the explicit
mean-value factor. It does not assert a scale-correct pointwise Gaussian bound.
-/

noncomputable section
open Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Integral.Measure
open Geometry.Riemannian.VolumeComparison
variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric I M)
local notation "L2" => Lp ℝ 2 (riemannianVolumeMeasure I M g)

/-- The actual kernel row has Gaussian L2 decay on a measurable set separated
from the half-ball, with the explicit local parabolic mean-value factor. -/
theorem regularExhaustionHeatKernel_local_L2_tail
    (hg : RiemannianMetricComplete g) (hm : 1 ≤ m) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2) (-(m : ℝ)))
    (S : Set M) (hS : MeasurableSet S) {r : ℝ} (hr : 0 ≤ r)
    (hsep : ∀ y ∈ S, ∀ z ∈ riemannianBallOf g o (1 / 2),
      ENNReal.ofReal r ≤ riemannianEDistOf g y z)
    {a τ b t : ℝ} (ha : 0 < a) (haτ : a < τ) (hτb : τ ≤ b)
    (ht : t ∈ Ioo τ b) (x : M) (hx : x ∈ riemannianBallOf g o (1 / 4)) :
    (∫ y in S, regularExhaustionHeatKernel I g t (ha.trans (haτ.trans ht.1)) (x, y) ^ 2
      ∂riemannianVolumeMeasure I M g) ^ (1 / (2 : ℝ)) ≤
      Real.exp (-(r ^ 2) / (4 * b)) * localRicciNormedMoserBoundFactor g o a τ 2 *
        Real.sqrt (b - a) := by
  let μ := riemannianVolumeMeasure I M g
  let ht0 := ha.trans (haτ.trans ht.1)
  let U := regularExhaustionHeatRow I g t ht0 x
  have hmem : MemLp (S.indicator (U : M → ℝ)) 2 μ := (Lp.memLp U).indicator hS
  let G : L2 := hmem.toLp (S.indicator (U : M → ℝ))
  have hG : (G : M → ℝ) =ᵐ[μ] S.indicator (U : M → ℝ) := hmem.coeFn_toLp
  have hGs : ∀ᵐ y ∂μ, G y ≠ 0 → y ∈ S := by
    filter_upwards [hG] with y hy
    rw [hy]
    exact fun h => by by_contra hnot; exact h (indicator_of_notMem hnot _)
  have heq : inner ℝ U G = ‖G‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq G, L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hG] with y hy
    change inner ℝ (U y) (G y) = inner ℝ (G y) (G y)
    rw [hy]
    by_cases hyS : y ∈ S
    · rw [indicator_of_mem hyS]
    · rw [indicator_of_notMem hyS]; simp
  have H := regularExhaustionHeatFunction_pointwise_offDiagonal I g hg hm o hRic S hr hsep
    G hGs ha haτ hτb t ht x hx
  rw [regularExhaustionHeatFunction_pos I g t ht0,
    ← regularExhaustionHeatRow_inner I g t ht0 x G] at H
  change |inner ℝ U G| ≤ _ at H
  rw [heq, abs_of_nonneg (sq_nonneg _), ← Real.sqrt_eq_rpow,
    Real.sqrt_mul (sub_nonneg.mpr (haτ.le.trans hτb)), Real.sqrt_sq (norm_nonneg G)] at H
  let C := Real.exp (-(r ^ 2) / (4 * b)) * localRicciNormedMoserBoundFactor g o a τ 2 *
    Real.sqrt (b - a)
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    (Real.sqrt_nonneg _)
  have hnorm : ‖G‖ ≤ C := by
    rcases (norm_nonneg G).eq_or_lt with hG0 | hG0
    · rw [← hG0]; exact hC
    · apply (mul_le_mul_iff_right₀ hG0).mp
      simpa only [C, pow_two, mul_assoc, mul_comm, mul_left_comm] using H
  have hsq : (∫ y in S, regularExhaustionHeatKernel I g t ht0 (x, y) ^ 2 ∂μ) = ‖G‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq G, L2.inner_def, ← integral_indicator hS]
    apply integral_congr_ae
    filter_upwards [hG, regularExhaustionHeatKernel_ae_row I g t ht0 x] with y hy hrow
    change S.indicator (fun y => regularExhaustionHeatKernel I g t ht0 (x, y) ^ 2) y =
      inner ℝ (G y) (G y)
    rw [hy]
    by_cases hyS : y ∈ S
    · rw [indicator_of_mem hyS, indicator_of_mem hyS, hrow]
      simp only [RCLike.inner_apply, conj_trivial, pow_two, U]
    · rw [indicator_of_notMem hyS, indicator_of_notMem hyS]; simp
  rw [hsq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg G)]
  exact hnorm
end DifferentialGeometry.Analysis.Parabolic.Dirichlet
