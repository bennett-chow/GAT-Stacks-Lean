/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Entropy.CutoffEvolution
import RicciFlow.CheegerJiangNaber.Entropy.SpatialIntegrability

/-! The nonnegative Hessian-defect energy and the signed Ricci lower-bound
estimate for the integrated dissipation. -/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection Geometry.Curvature
  Tensor0SBundle Geometry.Riemannian.BonnetMyers
open RicciFlow.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I M}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The cutoff integral of the actual squared Hessian defect. -/
def localizedHessianDefectEnergy (g : SmoothRiemannianMetric I M) (n : ℕ)
    (ρ : ℝ → M → M → ℝ) (φ : M → ℝ) (t : ℝ) (x : M) : ℝ :=
  ∫ y, normSq0S g y 2 (entropyHessianDefect g n ρ t x y) * φ y ∂kernelMeasure g ρ t x

omit [I.Boundaryless] in
/-- A nonnegative cutoff gives nonnegative Hessian-defect energy. -/
theorem localizedHessianDefectEnergy_nonneg (g : SmoothRiemannianMetric I M) (n : ℕ)
    (ρ : ℝ → M → M → ℝ) {φ : M → ℝ} (hφ : ∀ y, 0 ≤ φ y) (t : ℝ) (x : M) :
    0 ≤ localizedHessianDefectEnergy g n ρ φ t x :=
  integral_nonneg (fun y => mul_nonneg (normSq0S_nonneg g y 2 _) (hφ y))

/-- The actual squared Hessian defect is continuous at every positive time. -/
theorem PositiveHeatKernel.hessianDefectEnergy_continuous (K : PositiveHeatKernel g)
    (n : ℕ) {t : ℝ} (ht : 0 < t) (x : M) :
    Continuous (fun y => normSq0S g y 2 (entropyHessianDefect g n K.density t x y)) := by
  let Hf := hessianSec (metricCov g) (metricCov_smooth g) (heatLogDensity n K.density t x)
    (K.heatLogDensity_smooth n ht x)
  let T : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (∞ : WithTop ℕ∞) 2 :=
    Hf - (1 / (2 * t)) • metricTensorField g
  refine (normSq0S_cont g T).congr (fun y => ?_)
  have hm : metricTensorField g y = metricTensor0S g y := by
    apply tensor0SSpace_ext
    intro v
    rw [metricTensorField_apply, metricTensor0S_apply]
  change normSq0S g y 2 (Hf y - (1 / (2 * t)) • metricTensorField g y) = _
  rw [hm]
  unfold entropyHessianDefect
  rw [hessTensorAt_eq_hessianSec g (K.heatLogDensity_smooth n ht x)]

/-- Compactly supported Hessian-defect energy is integrable for the heat measure. -/
theorem PositiveHeatKernel.integrable_cutoffHessianDefectEnergy (K : PositiveHeatKernel g)
    (n : ℕ) {φ : M → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    {t : ℝ} (ht : 0 < t) (x : M) :
    Integrable (fun y => normSq0S g y 2 (entropyHessianDefect g n K.density t x y) * φ y)
      (kernelMeasure g K.density t x) := by
  let : IsProbabilityMeasure (kernelMeasure g K.density t x) := K.isProbabilityMeasure ht x
  exact ((K.hessianDefectEnergy_continuous n ht x).mul hφ)
    |>.integrable_of_hasCompactSupport hc.mul_left

/-- The integral of dissipation controls the true Hessian energy with the
precise signed correction dictated by the lower Ricci bound. -/
theorem PositiveHeatKernel.integral_dissipation_lower_bound [NeZero (Module.finrank ℝ E)]
    (K : PositiveHeatKernel g) {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (hc : HasCompactSupport φ) (hφ0 : ∀ y, 0 ≤ φ y)
    {κ t : ℝ} (hRic : RicciBoundedBelow g κ) (ht : 0 < t) (x : M) :
    localizedHessianDefectEnergy g (Module.finrank ℝ E) K.density φ t x +
      κ * localizedGradientEnergy g (Module.finrank ℝ E) K.density φ t x ≤
        ∫ y, entropyDissipation g (Module.finrank ℝ E) K.density t x y * φ y
          ∂kernelMeasure g K.density t x := by
  let n := Module.finrank ℝ E
  let ν := kernelMeasure g K.density t x
  let : IsProbabilityMeasure ν := K.isProbabilityMeasure ht x
  have hH := K.integrable_cutoffHessianDefectEnergy n hφ.continuous hc ht x
  have hG : Integrable (fun y => normGradSqFun g (heatLogDensity n K.density t x) y * φ y) ν :=
    ((normGradSqFun_contMDiff g (K.heatLogDensity_smooth n ht x)).continuous.mul hφ.continuous)
      |>.integrable_of_hasCompactSupport hc.mul_left
  have hD := K.integrable_cutoffEntropyDissipation hφ.continuous hc ht x
  have hi := integral_mono (hH.add (hG.const_mul κ)) hD (fun y => by
    have h := mul_le_mul_of_nonneg_right (entropyDissipation_lower_bound g n K.density t x y hRic)
      (hφ0 y)
    convert h using 1
    dsimp only [Pi.add_apply]
    ring)
  dsimp only [Pi.add_apply] at hi
  rw [integral_add hH (hG.const_mul κ), integral_const_mul] at hi
  exact hi

end CheegerJiangNaber
