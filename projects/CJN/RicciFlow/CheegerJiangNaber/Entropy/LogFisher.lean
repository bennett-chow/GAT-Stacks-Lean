/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Entropy.GradientCorrection
import RicciFlow.Analysis.Integration.CompactHeatSource

/-! The exact compact-cutoff logarithmic entropy/Fisher-information identity.
This is the analytic input for controlling the singular endpoint at time zero. -/

noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection Integral.Measure
open RicciFlow.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I M}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Logarithmic entropy with a fixed spatial cutoff. -/
def cutoffLogEntropy (g : SmoothRiemannianMetric I M) (ρ : ℝ → M → M → ℝ)
    (φ : M → ℝ) (t : ℝ) (x : M) : ℝ :=
  ∫ y, Real.log (ρ t x y) * φ y ∂kernelMeasure g ρ t x

/-- The actual scalar product ρ log ρ solves its heat equation with negative
Fisher source. No spatial integration is used in this identity. -/
theorem PositiveHeatKernel.logProduct_hasDerivAt (K : PositiveHeatKernel g)
    {t : ℝ} (ht : 0 < t) (x y : M) :
    HasDerivAt (fun s => Real.log (K.density s x y) * K.density s x y)
      (laplacian (LeviCivita g) g
        (fun z => Real.log (K.density t x z) * K.density t x z) y -
          normGradSqFun g (fun z => Real.log (K.density t x z)) y * K.density t x y) t := by
  have hρ := K.spatial_smooth t ht x
  have hl := K.log_smooth ht x
  have hdt := (K.heat_equation t ht x y).log (K.density_ne_zero ht x y)
  have hlD : HasDerivAt (fun s => Real.log (K.density s x y))
      (laplacian (LeviCivita g) g (fun z => Real.log (K.density t x z)) y +
        normGradSqFun g (fun z => Real.log (K.density t x z)) y) t :=
    hdt.congr_deriv (hdt.deriv.symm.trans (K.log_evolution ht x y))
  apply (hlD.mul (K.heat_equation t ht x y)).congr_deriv
  have hLap := laplacian_mul_at (LeviCivita g) g
    (Eventually.of_forall (hl.mdifferentiable (by simp)))
    (Eventually.of_forall (hρ.mdifferentiable (by simp)))
    (gradientFun_mdiffAt g hl y) (gradientFun_mdiffAt g hρ y)
  rw [hLap]
  simp only [normGradSqFun_def, ← gradient_eq_gradFun,
    gradientFun_log g (hρ.mdifferentiable (by simp) y) (K.positive t ht x y),
    map_smul, smul_apply, smul_eq_mul]
  field_simp [K.density_ne_zero ht x y]
  ring

omit [I.Boundaryless] in
/-- Normalizing the logarithm changes its sign and spatial constant, hence
leaves the actual Fisher energy unchanged in every nominal dimension. -/
theorem PositiveHeatKernel.localizedGradientEnergy_eq_log (K : PositiveHeatKernel g)
    (n : ℕ) (φ : M → ℝ) {t : ℝ} (ht : 0 < t) (x : M) :
    localizedGradientEnergy g n K.density φ t x =
      ∫ y, normGradSqFun g (fun z => Real.log (K.density t x z)) y * φ y
        ∂kernelMeasure g K.density t x := by
  apply integral_congr_ae
  exact Eventually.of_forall (fun y => by
    dsimp only
    rw [K.grad_heatLogDensity n ht x y]
    simp only [map_neg, neg_apply, neg_neg, normGradSqFun_def])

/-- Exact compact-cutoff logarithmic entropy dissipation. The boundary term is
retained, and differentiation/integration by parts are justified. -/
theorem PositiveHeatKernel.cutoffLogEntropy_hasDerivAt (K : PositiveHeatKernel g)
    (n : ℕ) {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hc : HasCompactSupport φ)
    {t : ℝ} (ht : 0 < t) (x : M) :
    HasDerivAt (fun s => cutoffLogEntropy g K.density φ s x)
      (cutoffLogEntropy g K.density (laplacian (LeviCivita g) g φ) t x -
        localizedGradientEnergy g n K.density φ t x) t := by
  let F := fun s y => Real.log (K.density s x y) * K.density s x y
  let S := fun s y => -normGradSqFun g (fun z => Real.log (K.density s x z)) y * K.density s x y
  have hj := (K.log_joint_smooth x).mul (K.joint_smooth x)
  have hp (s : ℝ) (hs : 0 < s) (y : M) : HasDerivAt (fun r => F r y)
      (laplacian (LeviCivita g) g (F s) y + S s y) s := by
    convert K.logProduct_hasDerivAt hs x y using 1
    dsimp only [F, S]
    ring
  have hd := hasDerivAt_integral_cutoff_of_heat_source g hj hp hφ hc ht
  have hd' : HasDerivAt (fun s => cutoffLogEntropy g K.density φ s x) _ t :=
    hd.congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      unfold cutoffLogEntropy
      rw [K.integral_kernelMeasure hs x]
      apply integral_congr_ae
      exact Eventually.of_forall (fun y => by dsimp only [F]; ring))
  apply hd'.congr_deriv
  rw [K.localizedGradientEnergy_eq_log n φ ht x]
  unfold cutoffLogEntropy
  rw [K.integral_kernelMeasure ht x, K.integral_kernelMeasure ht x]
  have hb : (fun y => F t y * laplacian (LeviCivita g) g φ y) =
      fun y => (Real.log (K.density t x y) * laplacian (LeviCivita g) g φ y) *
        K.density t x y := by funext y; dsimp only [F]; ring
  have he : (fun y => φ y * S t y) = fun y =>
      -(normGradSqFun g (fun z => Real.log (K.density t x z)) y * φ y * K.density t x y) := by
    funext y
    dsimp only [S]
    ring
  rw [hb, he, integral_neg]
  ring

end CheegerJiangNaber
