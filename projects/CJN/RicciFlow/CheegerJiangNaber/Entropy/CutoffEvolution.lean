/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Entropy.JointRegularity
import RicciFlow.CheegerJiangNaber.Heat.KernelIntegration
import RicciFlow.Analysis.Integration.CompactHeatSource

/-! Exact differentiation of entropy against a fixed compact smooth cutoff.
The boundary contribution is retained as an integral against the cutoff
Laplacian. No Gaussian error estimate or entropy monotonicity is asserted. -/

noncomputable section
open Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection Integral.Measure
open RicciFlow.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]
  {g : SmoothRiemannianMetric I M}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem entropyProduct_source_equation (K : PositiveHeatKernel g)
    {t : ℝ} (ht : 0 < t) (x y : M) :
    let n := Module.finrank ℝ E
    let F := fun s z => pointedEntropyDensity g n K.density s x z * K.density s x z
    HasDerivAt (fun s => F s y)
      (laplacian (LeviCivita g) g (F t) y +
        (-2 * t * entropyDissipation g n K.density t x y * K.density t x y)) t := by
  apply (K.entropyProduct_hasDerivAt ht x y).congr_deriv
  dsimp only
  ring

/-- At positive times the genuine entropy dissipation is continuous. The proof
uses the already established smooth product equation and positive density. -/
theorem PositiveHeatKernel.entropyDissipation_continuous (K : PositiveHeatKernel g)
    {t : ℝ} (ht : 0 < t) (x : M) :
    Continuous (entropyDissipation g (Module.finrank ℝ E) K.density t x) := by
  let n := Module.finrank ℝ E
  let F := fun s z => pointedEntropyDensity g n K.density s x z * K.density s x z
  let S := fun s z => -2 * s * entropyDissipation g n K.density s x z * K.density s x z
  have hS := heatSource_continuous g (F := F) (S := S)
    (K.entropyProduct_joint_smooth n x) (fun s hs y => entropyProduct_source_equation K hs x y) ht
  have he : entropyDissipation g n K.density t x =
      fun y => S t y / (-2 * t * K.density t x y) := by
    funext y
    dsimp only [S]
    field_simp [ht.ne', K.density_ne_zero ht x y]
  rw [he]
  exact hS.div (continuous_const.mul (K.spatial_smooth t ht x).continuous)
    (fun y => by have hρ := K.density_ne_zero ht x y; exact mul_ne_zero (by positivity) hρ)

/-- Compactly supported dissipation is a genuine integrable function for the
heat distribution, not merely a totalized real integral. -/
theorem PositiveHeatKernel.integrable_cutoffEntropyDissipation (K : PositiveHeatKernel g)
    {φ : M → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    {t : ℝ} (ht : 0 < t) (x : M) :
    Integrable (fun y => entropyDissipation g (Module.finrank ℝ E) K.density t x y * φ y)
      (kernelMeasure g K.density t x) := by
  let : IsProbabilityMeasure (kernelMeasure g K.density t x) := K.isProbabilityMeasure ht x
  exact ((K.entropyDissipation_continuous ht x).mul hφ).integrable_of_hasCompactSupport hc.mul_left

/-- The exact compact-cutoff entropy derivative. The boundary term has not been
bounded, and the Ricci contribution inside dissipation retains its sign. -/
theorem PositiveHeatKernel.cutoffEntropy_hasDerivAt (K : PositiveHeatKernel g)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hc : HasCompactSupport φ)
    {t : ℝ} (ht : 0 < t) (x : M) :
    let n := Module.finrank ℝ E
    HasDerivAt (fun s => ∫ y, pointedEntropyDensity g n K.density s x y * φ y
        ∂kernelMeasure g K.density s x)
      ((∫ y, pointedEntropyDensity g n K.density t x y * laplacian (LeviCivita g) g φ y
          ∂kernelMeasure g K.density t x) -
        2 * t * ∫ y, entropyDissipation g n K.density t x y * φ y
          ∂kernelMeasure g K.density t x) t := by
  let n := Module.finrank ℝ E
  let F := fun s z => pointedEntropyDensity g n K.density s x z * K.density s x z
  let S := fun s z => -2 * s * entropyDissipation g n K.density s x z * K.density s x z
  let μ := riemannianVolumeMeasure I M g
  have hd := hasDerivAt_integral_cutoff_of_heat_source g (F := F) (S := S)
    (K.entropyProduct_joint_smooth n x) (fun s hs y => entropyProduct_source_equation K hs x y)
    hφ hc ht
  have hd' : HasDerivAt (fun s => ∫ y, pointedEntropyDensity g n K.density s x y * φ y
      ∂kernelMeasure g K.density s x) _ t := hd.congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [K.integral_kernelMeasure hs x]
    apply integral_congr_ae
    exact Eventually.of_forall (fun y => by dsimp only [F]; ring))
  apply hd'.congr_deriv
  rw [K.integral_kernelMeasure ht x, K.integral_kernelMeasure ht x]
  have hb : (∫ y, F t y * laplacian (LeviCivita g) g φ y ∂μ) =
      ∫ y, (pointedEntropyDensity g n K.density t x y * laplacian (LeviCivita g) g φ y) *
        K.density t x y ∂μ := by
    apply integral_congr_ae
    exact Eventually.of_forall (fun y => by dsimp only [F]; ring)
  have he : (fun y => φ y * S t y) =
      fun y => (-2 * t) * ((entropyDissipation g n K.density t x y * φ y) * K.density t x y) := by
    funext y
    dsimp only [S]
    ring
  rw [hb, he, integral_const_mul]
  ring

end CheegerJiangNaber
