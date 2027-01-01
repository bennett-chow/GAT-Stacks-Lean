/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HodgeKernel
import RicciFlow.Geometry.Bundle.CovectorAlongMap

/-! Joint spatial bundle regularity of the actual Hodge kernel. The
operator-coordinate statement includes all mixed endpoint derivatives. -/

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

/-- The actual smooth row, evaluated on a smooth source vector field,
is jointly smooth as a covector in the varying target fiber. -/
theorem oneFormHeatSmoothRow_joint_bundle_contMDiff
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) :
    ContMDiff (I.prod I) (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E)) ∞
      (fun z : M × M => (⟨z.2, oneFormHeatSmoothRow g hst hg hflow z.1 (X z.1) z.2⟩ :
        TotalSpace (Tensor0SModel 1 ℝ E) (fun y => Tensor0SSpace 1 I y))) := by
  apply RicciFlow.Geometry.Bundle.contMDiff_covectorAlongMap_of_apply
    (Prod.snd : M × M → M) contMDiff_snd
  intro Y
  exact oneFormHeatSmoothRow_joint_contMDiff g hst hg hflow X Y

/-- Applying the actual kernel to smooth initial covector data produces
a jointly smooth covector in the terminal fiber as both endpoints vary. -/
theorem oneFormHeatKernel_joint_bundle_apply_contMDiff
    (η : Tensor0SField (I := I) (M := M) ∞ 1) :
    ContMDiff (I.prod I) (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E)) ∞
      (fun z : M × M => (⟨z.1, oneFormHeatKernel g hst hg hflow z.1 z.2 (η z.2)⟩ :
        TotalSpace (Tensor0SModel 1 ℝ E) (fun x => Tensor0SSpace 1 I x))) := by
  apply RicciFlow.Geometry.Bundle.contMDiff_covectorAlongMap_of_apply
    (Prod.fst : M × M → M) contMDiff_fst
  intro X
  exact oneFormHeatKernel_joint_pairing_contMDiff g hst hg hflow X η

/-- The actual two-point heat kernel is jointly smooth in local operator
coordinates around every pair of endpoints. This is full spatial bundle
regularity, rather than separate smoothness or only scalar test identities. -/
theorem oneFormHeatKernel_coordinates_contMDiffAt (x y : M) :
    ContMDiffAt (I.prod I)
      𝓘(ℝ, Tensor0SModel 1 ℝ E →L[ℝ] Tensor0SModel 1 ℝ E) ∞
      (fun z : M × M => ContinuousLinearMap.inCoordinates
        (Tensor0SModel 1 ℝ E) (fun p : M => Tensor0SSpace 1 I p)
        (Tensor0SModel 1 ℝ E) (fun p : M => Tensor0SSpace 1 I p)
        y z.2 x z.1 (oneFormHeatKernel g hst hg hflow z.1 z.2)) (x, y) := by
  exact RicciFlow.Geometry.Bundle.contMDiffAt_kernelCoordinates_of_apply
    (I := I) (J := I.prod I)
    (F₁ := Tensor0SModel 1 ℝ E) (V₁ := fun p : M => Tensor0SSpace 1 I p)
    (F₂ := Tensor0SModel 1 ℝ E) (V₂ := fun p : M => Tensor0SSpace 1 I p)
    (Prod.snd : M × M → M) (Prod.fst : M × M → M) contMDiff_snd contMDiff_fst
    (fun z => oneFormHeatKernel g hst hg hflow z.1 z.2)
    (fun η => oneFormHeatKernel_joint_bundle_apply_contMDiff g hst hg hflow η) (x, y)

end RicciFlow.Analysis.Heat.Evolving
