/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HodgeTargetForm
import RicciFlow.Analysis.Heat.Evolving.HodgePropagatorEstimates
import RicciFlow.Bamler.Score.Calculus

/-! The constructed smooth target covectors represent the actual source
variation of the scalar heat measure on every smooth scalar test. -/

noncomputable section
open Set Bundle MeasureTheory DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Sobolev
open DifferentialGeometry.Integral.Measure DifferentialGeometry.TensorMetric
open DifferentialGeometry.Geometry.Operator RicciFlow.Bamler.Score
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

variable (g : ℝ → SmoothRiemannianMetric I M) {s t : ℝ} (hst : s < t)
  (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
    (univ ×ˢ Icc s t))
  (hflow : ∀ r ∈ Icc s t, ∀ x (v w : TangentSpace I x),
    HasDerivWithinAt (fun a => (g a).inner x v w)
      (-2 * ricciTensor (g r) x v w) (Icc s t) r)

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable {K : KernelFunction M} (hK : IsEvolvingHeatKernel g s t K)

/-- Pairing the smooth target form against an exact one-form gives the
actual source derivative of scalar heat evolution. -/
theorem oneFormHeatTargetForm_pairing_differential (x : M) (v : TangentSpace I x)
    (h : C^∞⟮I, M; ℝ⟯) :
    (∫ y, inner0S (g s) y 1 (oneFormHeatTargetForm g hst hg hflow hK x v y)
      (duSec h h.contMDiff y) ∂conjugateKernelMeasure g K t x s) =
        mfderiv I 𝓘(ℝ, ℝ) (kernelEvolution g K s h t) x v := by
  rw [oneFormHeatTargetForm_pairing, oneFormHeatMap_differential g hst hg hflow hK,
    differential1FormFun_apply_eq_mvfderiv]
  rfl

/-- The same pairing is precisely the scalar heat-kernel score pairing.
All target derivatives and norms use the original earlier metric. -/
theorem oneFormHeatTargetForm_pairing_eq_score (x : M) (v : TangentSpace I x)
    (h : C^∞⟮I, M; ℝ⟯) :
    (∫ y, inner0S (g s) y 1 (oneFormHeatTargetForm g hst hg hflow hK x v y)
      (duSec h h.contMDiff y) ∂conjugateKernelMeasure g K t x s) =
        ∫ y, h y * kernelScore K t s x v y ∂conjugateKernelMeasure g K t x s := by
  rw [oneFormHeatTargetForm_pairing_differential]
  exact kernelEvolution_directional_eq_score hK le_rfl hst le_rfl h h.contMDiff.continuous x v

end RicciFlow.Analysis.Heat.Evolving
