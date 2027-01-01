/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HodgeSmoothRowRepresentation
import RicciFlow.Analysis.Heat.Evolving.KernelWeightedCovectorL2

/-! Actual smooth target covectors obtained by dividing the smooth Hodge
row by the positive scalar kernel. Their weighted realization is exactly
the previously constructed normalized L² row. -/

noncomputable section
open Set Bundle MeasureTheory DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Sobolev
open DifferentialGeometry.Integral.Measure DifferentialGeometry.TensorMetric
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

private def targetForm (x : M) (v : TangentSpace I x) :
    Tensor0SField (I := I) (M := M) ∞ 1 :=
  ⟨fun y => kernelInvSqrtDensity hK le_rfl hst le_rfl x y ^ 2 •
    oneFormHeatSmoothRow g hst hg hflow x v y,
    ((kernelInvSqrtDensity hK le_rfl hst le_rfl x).contMDiff.pow 2).smul_section
      (oneFormHeatSmoothRow g hst hg hflow x v).contMDiff⟩

private theorem targetForm_weighted (x : M) (v : TangentSpace I x) :
    kernelWeightedCovectorToL2 hK le_rfl hst le_rfl x (targetForm g hst hg hflow hK x v) =
      oneFormHeatNormalizedL2Row g hst hg hflow hK x v := by
  change SmoothCcTensor.toL2 (smoothTensorScalarMul (g s) 0 1
      (kernelSqrtDensity hK le_rfl hst le_rfl x)
      (compactCovariantTensor (g s) (targetForm g hst hg hflow hK x v))) =
    tensorL2ScalarMul (g s) 0 1 (kernelInvSqrtDensity hK le_rfl hst le_rfl x)
      (oneFormHeatL2Row g hst hg hflow x v)
  rw [← oneFormHeatSmoothRow_toL2 g hst hg hflow x v, tensorL2ScalarMul_toL2]
  congr 1
  apply smoothCcTensor_ext_of_unitModel (g s)
  intro y
  change Tensor0SSpace.toModel
      (kernelSqrtDensity hK le_rfl hst le_rfl x y •
        compactTensorToCovariant (g s)
          (compactCovariantTensor (g s) (targetForm g hst hg hflow hK x v)) y) =
    Tensor0SSpace.toModel (kernelInvSqrtDensity hK le_rfl hst le_rfl x y •
      compactTensorToCovariant (g s)
        (compactCovariantTensor (g s) (oneFormHeatSmoothRow g hst hg hflow x v)) y)
  rw [compactTensorToCovariant_compactCovariantTensor,
    compactTensorToCovariant_compactCovariantTensor]
  change Tensor0SSpace.toModel (kernelSqrtDensity hK le_rfl hst le_rfl x y •
      (kernelInvSqrtDensity hK le_rfl hst le_rfl x y ^ 2 •
        oneFormHeatSmoothRow g hst hg hflow x v y)) = _
  rw [smul_smul, pow_two, ← mul_assoc, kernelSqrtDensity_mul_inv, one_mul]

/-- The actual smooth target covectors depend linearly on the source
vector. Division by the positive scalar heat density is pointwise. -/
def oneFormHeatTargetForm (x : M) :
    TangentSpace I x →ₗ[ℝ] Tensor0SField (I := I) (M := M) ∞ 1 where
  toFun := targetForm g hst hg hflow hK x
  map_add' v w := by
    apply kernelWeightedCovectorToL2_injective hK le_rfl hst le_rfl x
    simp only [map_add, targetForm_weighted]
  map_smul' c v := by
    apply kernelWeightedCovectorToL2_injective hK le_rfl hst le_rfl x
    simp only [map_smul, targetForm_weighted, RingHom.id_apply]

/-- Its weighted L² representative is the actual normalized propagator row. -/
theorem oneFormHeatTargetForm_weighted (x : M) (v : TangentSpace I x) :
    kernelWeightedCovectorToL2 hK le_rfl hst le_rfl x
      (oneFormHeatTargetForm g hst hg hflow hK x v) =
        oneFormHeatNormalizedL2Row g hst hg hflow hK x v :=
  targetForm_weighted g hst hg hflow hK x v

/-- Multiplying the target form by the scalar heat density recovers the
unweighted smooth Hodge row, at every point. -/
theorem kernel_smul_oneFormHeatTargetForm (x : M) (v : TangentSpace I x) (y : M) :
    K x t y s • oneFormHeatTargetForm g hst hg hflow hK x v y =
      oneFormHeatSmoothRow g hst hg hflow x v y := by
  change K x t y s • (kernelInvSqrtDensity hK le_rfl hst le_rfl x y ^ 2 •
    oneFormHeatSmoothRow g hst hg hflow x v y) = _
  rw [smul_smul, kernel_mul_invSqrtDensity_sq, one_smul]

/-- The smooth target form represents the directional propagator pairing
with precisely the conjugate heat measure and earlier covector metric. -/
theorem oneFormHeatTargetForm_pairing (x : M) (v : TangentSpace I x)
    (η : Tensor0SField (I := I) (M := M) ∞ 1) :
    (∫ y, inner0S (g s) y 1 (oneFormHeatTargetForm g hst hg hflow hK x v y) (η y)
      ∂conjugateKernelMeasure g K t x s) =
        oneFormHeatMap g hst hg hflow η x (fun _ => v) := by
  rw [← kernelWeightedCovectorToL2_inner hK le_rfl hst le_rfl x,
    oneFormHeatTargetForm_weighted, kernelWeightedCovectorToL2_apply,
    oneFormHeatNormalizedL2Row_weighted_pairing, compactTensorToCovariant_compactCovariantTensor]

end RicciFlow.Analysis.Heat.Evolving
