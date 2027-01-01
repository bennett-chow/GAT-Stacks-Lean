/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HodgeKernelSpatialRegularity
import RicciFlow.Analysis.Heat.Evolving.HodgeNormalizedKernel

/-! Joint spatial bundle regularity of the normalized kernel and its
target forms, derived from the actual kernels and strict scalar positivity. -/

noncomputable section
open Set Bundle MeasureTheory DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Sobolev
open DifferentialGeometry.Geometry.Operator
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

/-- The constructed target form is pointwise the unweighted row divided
by the strictly positive scalar kernel. -/
theorem oneFormHeatTargetForm_eq_inv_smul_row (x y : M) (v : TangentSpace I x) :
    oneFormHeatTargetForm g hst hg hflow hK x v y =
      (K x t y s)⁻¹ • oneFormHeatSmoothRow g hst hg hflow x v y := by
  rw [← kernel_smul_oneFormHeatTargetForm g hst hg hflow hK x v y, smul_smul,
    inv_mul_cancel₀ (hK.positive s t le_rfl hst le_rfl x y).ne', one_smul]

/-- For a smooth source vector field, the target form is jointly smooth
in both endpoints as a covector in the target bundle. -/
theorem oneFormHeatTargetForm_joint_bundle_contMDiff
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) :
    ContMDiff (I.prod I) (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E)) ∞
      (fun z : M × M => (⟨z.2, oneFormHeatTargetForm g hst hg hflow hK z.1 (X z.1) z.2⟩ :
        TotalSpace (Tensor0SModel 1 ℝ E) (fun y => Tensor0SSpace 1 I y))) := by
  have hi := (hK.smooth.contMDiff_spatial le_rfl hst le_rfl).inv₀
    (fun z => (hK.positive s t le_rfl hst le_rfl z.1 z.2).ne')
  have h := hi.smul_bundle (oneFormHeatSmoothRow_joint_bundle_contMDiff g hst hg hflow X)
  apply h.congr
  intro z
  exact congrArg (fun a : Tensor0SSpace 1 I z.2 =>
    (⟨z.2, a⟩ : TotalSpace (Tensor0SModel 1 ℝ E) (fun y => Tensor0SSpace 1 I y)))
      (oneFormHeatTargetForm_eq_inv_smul_row g hst hg hflow hK z.1 z.2 (X z.1))

include hK in
/-- The normalized kernel applied to smooth initial data is jointly
smooth as an actual terminal covector field over the endpoint product. -/
theorem oneFormHeatNormalizedKernel_joint_bundle_apply_contMDiff
    (η : Tensor0SField (I := I) (M := M) ∞ 1) :
    ContMDiff (I.prod I) (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E)) ∞
      (fun z : M × M => (⟨z.1,
        oneFormHeatNormalizedKernel g hst hg hflow K z.1 z.2 (η z.2)⟩ :
          TotalSpace (Tensor0SModel 1 ℝ E) (fun x => Tensor0SSpace 1 I x))) := by
  have hi := (hK.smooth.contMDiff_spatial le_rfl hst le_rfl).inv₀
    (fun z => (hK.positive s t le_rfl hst le_rfl z.1 z.2).ne')
  exact hi.smul_bundle (oneFormHeatKernel_joint_bundle_apply_contMDiff g hst hg hflow η)

include hK in
/-- Dividing by the positive scalar heat density preserves full joint
spatial smoothness of the actual kernel in local operator coordinates. -/
theorem oneFormHeatNormalizedKernel_coordinates_contMDiffAt (x y : M) :
    ContMDiffAt (I.prod I)
      𝓘(ℝ, Tensor0SModel 1 ℝ E →L[ℝ] Tensor0SModel 1 ℝ E) ∞
      (fun z : M × M => ContinuousLinearMap.inCoordinates
        (Tensor0SModel 1 ℝ E) (fun p : M => Tensor0SSpace 1 I p)
        (Tensor0SModel 1 ℝ E) (fun p : M => Tensor0SSpace 1 I p)
        y z.2 x z.1 (oneFormHeatNormalizedKernel g hst hg hflow K z.1 z.2)) (x, y) := by
  exact RicciFlow.Geometry.Bundle.contMDiffAt_kernelCoordinates_of_apply
    (I := I) (J := I.prod I)
    (F₁ := Tensor0SModel 1 ℝ E) (V₁ := fun p : M => Tensor0SSpace 1 I p)
    (F₂ := Tensor0SModel 1 ℝ E) (V₂ := fun p : M => Tensor0SSpace 1 I p)
    (Prod.snd : M × M → M) (Prod.fst : M × M → M) contMDiff_snd contMDiff_fst
    (fun z => oneFormHeatNormalizedKernel g hst hg hflow K z.1 z.2)
    (fun η => oneFormHeatNormalizedKernel_joint_bundle_apply_contMDiff g hst hg hflow hK η)
    (x, y)

end RicciFlow.Analysis.Heat.Evolving
