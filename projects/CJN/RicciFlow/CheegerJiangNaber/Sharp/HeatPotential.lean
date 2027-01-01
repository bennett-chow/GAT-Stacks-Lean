/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Sharp.Energies
import RicciFlow.CheegerJiangNaber.Entropy.CorrectedDissipation
import RicciFlow.Geometry.Operator.LocalAffineJets

/-! The exact full energy of the heat potential 4sf in the sharp Poisson proof.
The tensor defect and signed Ricci correction scale together by 16s². -/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
open RicciFlow.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I M}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The potential used before the Poisson correction. It is not itself asserted
to solve Δh=2n. -/
def heatPotential (n : ℕ) (ρ : ℝ → M → M → ℝ) (s : ℝ) (x y : M) : ℝ :=
  4 * s * heatLogDensity n ρ s x y

/-- Exact pointwise scaling of every term in the corrected energy. -/
theorem PositiveHeatKernel.sharpPoissonEnergy_heatPotential (K : PositiveHeatKernel g)
    (n : ℕ) (δ : ℝ) {s : ℝ} (hs : 0 < s) (x y : M) :
    sharpPoissonEnergy g n δ (heatPotential n K.density s x) y =
      16 * s ^ 2 * (entropyDissipation g n K.density s x y +
        2 * ((n : ℝ) - 1) * δ ^ 2 * normGradSqFun g (heatLogDensity n K.density s x) y) := by
  let f := heatLogDensity n K.density s x
  have hf := K.heatLogDensity_smooth n hs x
  have hH : hessTensorAt g (heatPotential n K.density s x) y =
      (4 * s) • hessTensorAt g f y := by
    unfold heatPotential
    simpa only [zero_mul, add_zero, zero_smul, f] using
      hessTensorAt_affine_two g (4 * s) 0 0 hf hf y
  have hG : gradFun g (heatPotential n K.density s x) y = (4 * s) • gradFun g f y := by
    unfold heatPotential
    simpa only [zero_mul, add_zero, zero_smul, f] using
      gradFun_affine_two g (4 * s) 0 0 (hf.mdifferentiable (by simp) y)
        (hf.mdifferentiable (by simp) y)
  have hdef : (4 * s) • hessTensorAt g f y - (2 : ℝ) • metricTensor0S g y =
      (4 * s) • entropyHessianDefect g n K.density s x y := by
    unfold entropyHessianDefect
    rw [smul_sub, smul_smul, show (4 * s) * (1 / (2 * s)) = 2 by field_simp; ring]
  unfold sharpPoissonEnergy
  rw [hH, hG, hdef, correctedJetEnergy_smul]
  unfold correctedJetEnergy correctedRicciQuadratic entropyDissipation
  dsimp only [normGradSqFun_def, f]
  ring

/-- The cutoff heat-weighted integral has the same exact scaling. This is an
identity; time-slice existence and integrability are established separately. -/
theorem PositiveHeatKernel.integral_sharpPoissonEnergy_heatPotential
    (K : PositiveHeatKernel g) (n : ℕ) (δ : ℝ) (φ : M → ℝ)
    {s : ℝ} (hs : 0 < s) (x : M) :
    (∫ y, sharpPoissonEnergy g n δ (heatPotential n K.density s x) y * φ y
      ∂kernelMeasure g K.density s x) =
        16 * s ^ 2 * localizedCorrectedDissipation g n K.density φ δ s x := by
  unfold localizedCorrectedDissipation
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall (fun y => by
    dsimp only
    rw [K.sharpPoissonEnergy_heatPotential n δ hs x y]
    ring)

end CheegerJiangNaber
