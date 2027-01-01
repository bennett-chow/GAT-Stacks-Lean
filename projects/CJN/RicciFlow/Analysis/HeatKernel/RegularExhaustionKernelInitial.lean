/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Parabolic.RegularExhaustionPointwiseInitial
import RicciFlow.Analysis.HeatKernel.RegularExhaustionSmoothKernel
import RicciFlow.Topology.Manifold.SmoothCompactScalarApproximation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The initial-value property of the canonical kernel measure

The canonical exhaustion kernel converges against every continuous compactly
supported scalar test to evaluation at the source point. Positivity and a fixed
compact smooth cutoff control approximation errors. The final statement uses
the actual density-weighted Riemannian measure, without assuming mass conservation.
-/
noncomputable section
open Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Integral.Measure
variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric I M)

theorem regularExhaustionHeatDensity_integrable_compact
    (t : ℝ) (ht : 0 < t) (x : M) {f : M → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable (fun y => regularExhaustionHeatDensity I g t x y * f y)
      (riemannianVolumeMeasure I M g) := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hcont := (regularExhaustionHeatDensity_smooth I g t ht x).continuous.mul hf
  exact hcont.integrable_of_hasCompactSupport hc.mul_left

theorem regularExhaustionHeatDensity_smooth_initial
    (φ : C^∞⟮I, M; ℝ⟯) (hc : HasCompactSupport (φ : M → ℝ)) (x : M) :
    Tendsto (fun t => ∫ y, regularExhaustionHeatDensity I g t x y * φ y
      ∂riemannianVolumeMeasure I M g) (𝓝[>] 0) (𝓝 (φ x)) := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hφ : MemLp (φ : M → ℝ) 2 μ := φ.contMDiff.continuous.memLp_of_hasCompactSupport hc
  let U := hφ.toLp (φ : M → ℝ)
  have hlim := regularExhaustionHeat_smooth_pointwise_initial I g φ hc U hφ.coeFn_toLp x
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [regularExhaustionHeatFunction_pos I g t ht]
  rw [← regularExhaustionHeatKernel_integral I g t ht U x]
  apply integral_congr_ae
  filter_upwards [hφ.coeFn_toLp] with y hy
  rw [regularExhaustionHeatDensity_pos I g t ht, hy]

theorem regularExhaustionHeatDensity_continuous_initial
    {φ : M → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) (x : M) :
    Tendsto (fun t => ∫ y, regularExhaustionHeatDensity I g t x y * φ y
      ∂riemannianVolumeMeasure I M g) (𝓝[>] 0) (𝓝 (φ x)) := by
  let μ := riemannianVolumeMeasure I M g
  let J : ℝ → (M → ℝ) → ℝ := fun t f => ∫ y, regularExhaustionHeatDensity I g t x y * f y ∂μ
  obtain ⟨χ, hχc, hχrange, hχone⟩ :=
    DifferentialGeometry.Topology.exists_smooth_compact_cutoff I hφc
  have hχlim : Tendsto (fun t => J t χ) (𝓝[>] 0) (𝓝 (χ x)) :=
    regularExhaustionHeatDensity_smooth_initial I g χ hχc x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / 5
  have hδ : 0 < δ := div_pos hε (by norm_num)
  obtain ⟨ψ, hψc, hψerr⟩ :=
    DifferentialGeometry.Topology.exists_weighted_smooth_compact_approx
      I hφ χ hχc (fun y => (hχrange y).1) hχone δ hδ
  have hψlim : Tendsto (fun t => J t ψ) (𝓝[>] 0) (𝓝 (ψ x)) :=
    regularExhaustionHeatDensity_smooth_initial I g ψ hψc x
  have hχnear : ∀ᶠ t in 𝓝[>] 0, J t χ < 2 :=
    hχlim.eventually (gt_mem_nhds ((hχrange x).2.trans_lt (by norm_num)))
  have hψnear : ∀ᶠ t in 𝓝[>] 0, |J t ψ - ψ x| < δ := by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp hψlim) δ hδ
  filter_upwards [self_mem_nhdsWithin, hχnear, hψnear] with t ht htχ htψ
  have hKt (y : M) : 0 ≤ regularExhaustionHeatDensity I g t x y := by
    rw [regularExhaustionHeatDensity_pos I g t ht]
    exact regularExhaustionHeatKernel_nonneg I g t ht x y
  have hIφ := regularExhaustionHeatDensity_integrable_compact I g t ht x hφ hφc
  have hIψ := regularExhaustionHeatDensity_integrable_compact I g t ht x ψ.contMDiff.continuous hψc
  have hIχ := regularExhaustionHeatDensity_integrable_compact I g t ht x χ.contMDiff.continuous hχc
  have herror : |J t φ - J t ψ| ≤ δ * J t χ := by
    have hnorm := norm_integral_le_of_norm_le (hIχ.const_mul δ)
      (show ∀ᵐ y ∂μ, ‖regularExhaustionHeatDensity I g t x y * (φ y - ψ y)‖ ≤
        δ * (regularExhaustionHeatDensity I g t x y * χ y) from Eventually.of_forall (fun y => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hKt y)]
          calc
            _ ≤ regularExhaustionHeatDensity I g t x y * (δ * χ y) :=
              mul_le_mul_of_nonneg_left (hψerr y) (hKt y)
            _ = _ := by ring))
    simpa only [Real.norm_eq_abs, mul_sub, integral_sub hIφ hIψ, integral_const_mul] using hnorm
  have hpoint : |ψ x - φ x| ≤ δ := by
    rw [abs_sub_comm]
    exact (hψerr x).trans (by nlinarith [(hχrange x).2])
  have htri := abs_sub_le (J t φ) (J t ψ) (φ x)
  have htri' := abs_sub_le (J t ψ) (ψ x) (φ x)
  have hsmall : δ * J t χ < 2 * δ := by nlinarith
  change dist (J t φ) (φ x) < ε
  rw [Real.dist_eq]
  dsimp [δ] at *
  linarith
end DifferentialGeometry.Analysis.Parabolic.Dirichlet

noncomputable section
open Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Integral.Measure
variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric I M)

theorem regularExhaustionHeatDensity_integral_withDensity
    (t : ℝ) (ht : 0 < t) (x : M) (f : M → ℝ) :
    (∫ y, f y ∂(riemannianVolumeMeasure I M g).withDensity
      (fun y => ENNReal.ofReal (regularExhaustionHeatDensity I g t x y))) =
      ∫ y, regularExhaustionHeatDensity I g t x y * f y ∂riemannianVolumeMeasure I M g := by
  rw [integral_withDensity_eq_integral_toReal_smul
    (regularExhaustionHeatDensity_smooth I g t ht x).continuous.measurable.ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  have hn : 0 ≤ regularExhaustionHeatDensity I g t x y := by
    rw [regularExhaustionHeatDensity_pos I g t ht]
    exact regularExhaustionHeatKernel_nonneg I g t ht x y
  change (ENNReal.ofReal (regularExhaustionHeatDensity I g t x y)).toReal * f y =
    regularExhaustionHeatDensity I g t x y * f y
  rw [ENNReal.toReal_ofReal hn]

theorem regularExhaustionHeatDensity_measure_initial
    {φ : M → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) (x : M) :
    Tendsto (fun t => ∫ y, φ y ∂(riemannianVolumeMeasure I M g).withDensity
      (fun y => ENNReal.ofReal (regularExhaustionHeatDensity I g t x y)))
      (𝓝[>] 0) (𝓝 (φ x)) := by
  apply (regularExhaustionHeatDensity_continuous_initial I g hφ hφc x).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (regularExhaustionHeatDensity_integral_withDensity I g t ht x φ).symm
end DifferentialGeometry.Analysis.Parabolic.Dirichlet
