/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelRegularity
import RicciFlow.Analysis.Integration.DivergenceTheorem.FiniteRegularity
import DifferentialGeometry.Geometry.Metric.Evaluation
/-! # Weighted Green cancellation for one supplied evolving kernel

The actual logarithmic-density drift cancels the Laplacian integral against
that same kernel probability. Genuine integrability is proved. No curvature
sign, heat-kernel existence construction or entropy law is assumed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open MeasureTheory DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving
open DifferentialGeometry.Integral.Measure
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Metric
variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
  (hK : IsEvolvingHeatKernel g a b K) (htb : t ≤ b)
include hK htb
/-- Weighted Green cancellation against the actual same-kernel probability. -/
theorem IsEvolvingHeatKernel.conjugate_drift_integral (has : a ≤ s) (hst : s < t)
    (x : M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    Integrable (fun y => laplacian (LeviCivita (g s)) (g s) f y +
      (g s).inner y (gradientFun (g s) (fun z => Real.log (K x t z s)) y)
        (gradientFun (g s) f y)) (conjugateKernelMeasure g K t x s) ∧
    (∫ y, laplacian (LeviCivita (g s)) (g s) f y +
      (g s).inner y (gradientFun (g s) (fun z => Real.log (K x t z s)) y)
        (gradientFun (g s) f y) ∂conjugateKernelMeasure g K t x s) = 0 := by
  let := hK.isProbabilityMeasure_conjugate has hst.le htb x
  let := riemannianVolumeMeasure_isLocallyFiniteMeasure (I := I) (M := M) (g s)
  have hu : ContMDiff I 𝓘(ℝ) ∞ (fun z => K x t z s) :=
    (hK.smooth.contMDiff_spatial has hst htb).comp (contMDiff_const.prodMk contMDiff_id)
  have hlog : ContMDiff I 𝓘(ℝ) ∞ (fun z => Real.log (K x t z s)) := by
    intro z
    exact (Real.contDiffAt_log.mpr (hK.positive s t has hst htb x z).ne').comp_contMDiffAt
      (f := fun z => K x t z s) (hu z)
  have hl := laplacian_continuous_of_contMDiff_two (g s) (hf.of_le (by simp))
  have hgrad := contMDiff_metric_inner (g s)
    ⟨_,gradientFun_smooth (g s) hlog⟩ ⟨_,gradientFun_smooth (g s) hf⟩
  refine ⟨(hl.add hgrad.continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _), ?_⟩
  have hG := green_first_of_contMDiff_one_two (g s) (hu.of_le (by simp)) (hf.of_le (by simp))
  have hUL : Integrable (fun y => K x t y s * laplacian (LeviCivita (g s)) (g s) f y)
      (riemannianVolumeMeasure (I := I) (M := M) (g s)) :=
    (hu.continuous.mul hl).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← hK.kernelEvolution_eq_integral has hst.le htb, kernelEvolution, ite_eq_right hst.ne']
  have he (y : M) : K x t y s *
      (laplacian (LeviCivita (g s)) (g s) f y +
      (g s).inner y (gradientFun (g s) (fun z => Real.log (K x t z s)) y)
        (gradientFun (g s) f y)) =
      K x t y s * laplacian (LeviCivita (g s)) (g s) f y +
        (g s).inner y (gradientFun (g s) (fun z => K x t z s) y)
          (gradientFun (g s) f y) := by
    rw [gradientFun_log (g s) (hu.mdifferentiable (by simp) y)
      (hK.positive s t has hst htb x y)]
    simp only [map_smul, smul_apply, smul_eq_mul]
    field_simp [(hK.positive s t has hst htb x y).ne']
  simp_rw [he]
  change (∫ y, K x t y s * laplacian (LeviCivita (g s)) (g s) f y +
    (g s).inner y (gradientFun (g s) (fun z => K x t z s) y)
      (gradientFun (g s) f y) ∂riemannianVolumeMeasure (I := I) (M := M) (g s)) = 0
  rw [integral_add hUL hG.1, hG.2]
  ring

end RicciFlow.Analysis.Heat.Evolving
