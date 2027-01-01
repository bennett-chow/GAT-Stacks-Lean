/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.Nash.Closed.SupportEnergy
import RicciFlow.Analysis.Sobolev.RelativeEnergyLipschitz

/-! # Local diagonal heat bounds control locally Lipschitz relative energy -/
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian DifferentialGeometry.Analysis.HeatEquation
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Sobolev
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The same relative support-energy coefficient applies to locally Lipschitz
tests compactly supported in the open region of diagonal heat control. -/
theorem closed_lipschitz_energy_of_local_diagonal_bound (g : SmoothRiemannianMetric I M)
    {U : Set M} (hU : IsOpen U) {f : M → ℝ}
    (hf : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target (f ∘ (extChartAt I α).symm))
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ U)
    {C p T : ℝ} (hC : 0 ≤ C) (hp : 0 < p) (hT : 0 < T)
    (hdiag : ∀ t : ℝ, 0 < t → t ≤ T → ∀ x ∈ U,
      heatKernel g t x x ≤ C * t ^ (-p)) :
    (∫ x, f x ^ 2 ∂riemannianVolumeMeasure I M g) ≤
      (2 ^ (p + 1) * C * (riemannianVolumeMeasure I M g).real U) ^ p⁻¹ *
        ((∫ x, normGradSqFun g f x ∂riemannianVolumeMeasure I M g) +
        (∫ x, f x ^ 2 ∂riemannianVolumeMeasure I M g) / T) := by
  have h := relative_energy_of_smooth_tests g hU
    (R := T⁻¹)
    (S := (2 ^ (p + 1) * C * (riemannianVolumeMeasure I M g).real U) ^ p⁻¹)
    (fun v hv _ hvs => by
      have hsupp : Function.support v ⊆ U := (subset_tsupport v).trans hvs
      have he := closed_support_energy_of_local_diagonal_bound g (⟨v, hv⟩ : SmoothScalar g)
        hU.measurableSet hsupp hC hp hT (fun t ht htT x hx => hdiag t ht htT x (hsupp hx))
      change (∫ x, v x ^ 2 ∂riemannianVolumeMeasure I M g) ≤
        _ * ((∫ x, g.inner x (gradientFun g v x) (gradientFun g v x)
          ∂riemannianVolumeMeasure I M g) +
          (∫ x, v x ^ 2 ∂riemannianVolumeMeasure I M g) / T) at he
      simpa only [div_eq_mul_inv, mul_comm] using he) hf hc hs
  change (∫ x, f x ^ 2 ∂riemannianVolumeMeasure I M g) ≤
    _ * ((∫ x, g.inner x (gradientFun g f x) (gradientFun g f x)
      ∂riemannianVolumeMeasure I M g) +
      (∫ x, f x ^ 2 ∂riemannianVolumeMeasure I M g) / T)
  simpa only [div_eq_mul_inv, mul_comm] using h

end RicciFlow.Analysis.Sobolev
