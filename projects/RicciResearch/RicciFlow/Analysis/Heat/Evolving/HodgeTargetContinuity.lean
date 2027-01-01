/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HodgeTargetScore
import RicciFlow.Geometry.Metric.CovectorSharp
import RicciFlow.Geometry.Operator.DivergenceWeak

/-! The actual smooth target velocity satisfies the pointwise continuity
equation for the source variation of the scalar heat measure. -/

noncomputable section
open Set Bundle MeasureTheory DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Sobolev
open DifferentialGeometry.Integral.Measure DifferentialGeometry.TensorMetric
open DifferentialGeometry.Geometry.Operator RicciFlow.Bamler.Score
open DifferentialGeometry.Integral.DivergenceTheorem RicciFlow.Geometry.Metric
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

/-- The smooth velocity obtained by raising the constructed target
covector with the actual earlier metric. -/
def oneFormHeatTargetVelocity (x : M) :
    TangentSpace I x →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  (covectorSharp (g s)).comp (oneFormHeatTargetForm g hst hg hflow hK x)

/-- The smooth density flux is the raised unweighted row. Its pointwise
identification below gives precisely K times the target velocity. -/
def oneFormHeatTargetFlux (x : M) (v : TangentSpace I x) :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  covectorSharp (g s) (oneFormHeatSmoothRow g hst hg hflow x v)

/-- The constructed density flux is exactly K times the target velocity,
with no exceptional set. -/
theorem oneFormHeatTargetFlux_apply (x : M) (v : TangentSpace I x) (y : M) :
    oneFormHeatTargetFlux g hst hg hflow x v y =
      K x t y s • oneFormHeatTargetVelocity g hst hg hflow hK x v y := by
  change cotangentSharp (g s) y (oneFormHeatSmoothRow g hst hg hflow x v y) =
    K x t y s • cotangentSharp (g s) y (oneFormHeatTargetForm g hst hg hflow hK x v y)
  rw [← kernel_smul_oneFormHeatTargetForm g hst hg hflow hK x v y]
  exact (cotangentSharpLinear (g s) y).map_smul _ _

include hK in
/-- The density flux satisfies the actual pointwise continuity equation
for moving the source in direction v, with the target metric and volume
held fixed. -/
theorem neg_divergence_oneFormHeatTargetFlux (x : M) (v : TangentSpace I x) (y : M) :
    -divergenceG (g s) (oneFormHeatTargetFlux g hst hg hflow x v) y =
      K x t y s * kernelScore K t s x v y := by
  have hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun z => K x t z s) :=
    (hK.smooth.contMDiff_spatial le_rfl hst le_rfl).comp
      (contMDiff_const.prodMk contMDiff_id (I := I))
  let Q : C^∞⟮I, M; ℝ⟯ :=
    ⟨fun z => K x t z s * kernelScore K t s x v z,
      hρ.mul (kernelScore_contMDiff hK le_rfl hst le_rfl x v)⟩
  apply neg_divergence_eq_of_integral_tangentSectionAction_eq (g s)
    (oneFormHeatTargetFlux g hst hg hflow x v) Q _ y
  intro h
  have hm : (∫ z, h z * kernelScore K t s x v z
      ∂conjugateKernelMeasure g K t x s) =
        ∫ z, h z * Q z ∂sliceVolume g s := by
    rw [← hK.kernelEvolution_eq_integral le_rfl hst.le le_rfl]
    simp only [kernelEvolution, hst.ne', ↓reduceIte]
    apply integral_congr_ae
    filter_upwards [] with z
    change K x t z s * (h z * kernelScore K t s x v z) =
      h z * (K x t z s * kernelScore K t s x v z)
    ring
  simp only [oneFormHeatTargetFlux, tangentSectionAction_covectorSharp]
  rw [oneFormHeatSmoothRow_pairing, oneFormHeatMap_differential g hst hg hflow hK,
    differential1FormFun_apply_eq_mvfderiv]
  exact (kernelEvolution_directional_eq_score hK le_rfl hst le_rfl
    h h.contMDiff.continuous x v).trans hm

end RicciFlow.Analysis.Heat.Evolving
