/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HodgeFixedBundleKernel
import RicciFlow.Analysis.Heat.Evolving.HodgeNormalizedKernelSpatialRegularity
import RicciFlow.Geometry.Flow.RicciFlow.CotangentGaugeRegularity
import RicciFlow.Geometry.Metric.CovectorSharp

/-! Joint spatial regularity of the actual fixed-bundle kernels and
adjoints. These are the constructed kernels, not independently supplied
smooth maps or a choice of global frame. -/

noncomputable section
open Set Bundle MeasureTheory DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Flow RicciFlow.Geometry.Metric
open scoped Manifold ContDiff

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

local notation "ι" => ricciFlowCovectorGauge g hst.le
  (hg.comp (contMDiffOn_snd.prodMk contMDiffOn_fst) (fun _ hp => And.symm hp)) hflow

/-- The fixed-bundle kernel applied to any smooth initial covector field
is jointly smooth over the two spatial endpoints. -/
theorem oneFormHeatFixedBundleKernel_joint_bundle_apply_contMDiff
    (η : Tensor0SField (I := I) (M := M) ∞ 1) :
    ContMDiff (I.prod I) (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E)) ∞
      (fun z : M × M => (⟨z.1,
        oneFormHeatFixedBundleKernel g hst hg hflow z.1 z.2 (η z.2)⟩ :
          TotalSpace (Tensor0SModel 1 ℝ E) (fun x => Tensor0SSpace 1 I x))) := by
  let ζ : Tensor0SField (I := I) (M := M) ∞ 1 := ⟨fun y => ι s y (η y),
    ricciFlowCovectorGauge_apply_contMDiff g hst.le
      (hg.comp (contMDiffOn_snd.prodMk contMDiffOn_fst) (fun _ hp => And.symm hp))
      hflow s ⟨le_rfl, hst.le⟩ id contMDiff_id η η.contMDiff⟩
  exact oneFormHeatKernel_joint_bundle_apply_contMDiff g hst hg hflow ζ

/-- All mixed spatial derivatives of the actual kernel exist in local
operator coordinates, with both endpoint fibers allowed to vary. -/
theorem oneFormHeatFixedBundleKernel_coordinates_contMDiffAt (x y : M) :
    ContMDiffAt (I.prod I)
      𝓘(ℝ, Tensor0SModel 1 ℝ E →L[ℝ] Tensor0SModel 1 ℝ E) ∞
      (fun z : M × M => ContinuousLinearMap.inCoordinates
        (Tensor0SModel 1 ℝ E) (fun p : M => Tensor0SSpace 1 I p)
        (Tensor0SModel 1 ℝ E) (fun p : M => Tensor0SSpace 1 I p)
        y z.2 x z.1 (oneFormHeatFixedBundleKernel g hst hg hflow z.1 z.2)) (x, y) := by
  exact RicciFlow.Geometry.Bundle.contMDiffAt_kernelCoordinates_of_apply
    (I := I) (J := I.prod I)
    (F₁ := Tensor0SModel 1 ℝ E) (V₁ := fun p : M => Tensor0SSpace 1 I p)
    (F₂ := Tensor0SModel 1 ℝ E) (V₂ := fun p : M => Tensor0SSpace 1 I p)
    (Prod.snd : M × M → M) (Prod.fst : M × M → M)
    contMDiff_snd contMDiff_fst
    (fun z => oneFormHeatFixedBundleKernel g hst hg hflow z.1 z.2)
    (fun η => oneFormHeatFixedBundleKernel_joint_bundle_apply_contMDiff g hst hg hflow η) (x, y)

variable {K : KernelFunction M} (hK : IsEvolvingHeatKernel g s t K)

/-- The actual metric adjoint is jointly smooth as a bundle map; the
source metric raises its input to the source direction of the target form. -/
theorem oneFormHeatNormalizedKernelAdjoint_joint_bundle_apply_contMDiff
    (η : Tensor0SField (I := I) (M := M) ∞ 1) :
    ContMDiff (I.prod I) (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E)) ∞
      (fun z : M × M => (⟨z.2,
        oneFormHeatNormalizedKernelAdjoint g hst hg hflow hK z.1 z.2 (η z.1)⟩ :
          TotalSpace (Tensor0SModel 1 ℝ E) (fun y => Tensor0SSpace 1 I y))) :=
  oneFormHeatTargetForm_joint_bundle_contMDiff g hst hg hflow hK (covectorSharp (g t) η)

/-- All mixed spatial derivatives of the actual kernel exist in local
operator coordinates, with both endpoint fibers allowed to vary. -/
theorem oneFormHeatNormalizedKernelAdjoint_coordinates_contMDiffAt (x y : M) :
    ContMDiffAt (I.prod I)
      𝓘(ℝ, Tensor0SModel 1 ℝ E →L[ℝ] Tensor0SModel 1 ℝ E) ∞
      (fun z : M × M => ContinuousLinearMap.inCoordinates
        (Tensor0SModel 1 ℝ E) (fun p : M => Tensor0SSpace 1 I p)
        (Tensor0SModel 1 ℝ E) (fun p : M => Tensor0SSpace 1 I p)
        x z.1 y z.2 (oneFormHeatNormalizedKernelAdjoint g hst hg hflow hK z.1 z.2))
      (x, y) := by
  exact RicciFlow.Geometry.Bundle.contMDiffAt_kernelCoordinates_of_apply
    (I := I) (J := I.prod I)
    (F₁ := Tensor0SModel 1 ℝ E) (V₁ := fun p : M => Tensor0SSpace 1 I p)
    (F₂ := Tensor0SModel 1 ℝ E) (V₂ := fun p : M => Tensor0SSpace 1 I p)
    (Prod.fst : M × M → M) (Prod.snd : M × M → M)
    contMDiff_fst contMDiff_snd
    (fun z => oneFormHeatNormalizedKernelAdjoint g hst hg hflow hK z.1 z.2)
    (fun η => oneFormHeatNormalizedKernelAdjoint_joint_bundle_apply_contMDiff
      g hst hg hflow hK η) (x, y)

include hK in
/-- The normalized fixed-bundle kernel is jointly smooth when applied
to any smooth section of the fixed cotangent bundle. -/
theorem oneFormHeatFixedBundleNormalizedKernel_joint_bundle_apply_contMDiff
    (η : Tensor0SField (I := I) (M := M) ∞ 1) :
    ContMDiff (I.prod I) (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E)) ∞
      (fun z : M × M => (⟨z.1,
        oneFormHeatFixedBundleNormalizedKernel g hst hg hflow K z.1 z.2 (η z.2)⟩ :
          TotalSpace (Tensor0SModel 1 ℝ E) (fun x => Tensor0SSpace 1 I x))) := by
  let ζ : Tensor0SField (I := I) (M := M) ∞ 1 := ⟨fun y => ι s y (η y),
    ricciFlowCovectorGauge_apply_contMDiff g hst.le
      (hg.comp (contMDiffOn_snd.prodMk contMDiffOn_fst) (fun _ hp => And.symm hp))
      hflow s ⟨le_rfl, hst.le⟩ id contMDiff_id η η.contMDiff⟩
  exact oneFormHeatNormalizedKernel_joint_bundle_apply_contMDiff g hst hg hflow hK ζ

include hK in
/-- All mixed spatial derivatives of the actual kernel exist in local
operator coordinates, with both endpoint fibers allowed to vary. -/
theorem oneFormHeatFixedBundleNormalizedKernel_coordinates_contMDiffAt (x y : M) :
    ContMDiffAt (I.prod I)
      𝓘(ℝ, Tensor0SModel 1 ℝ E →L[ℝ] Tensor0SModel 1 ℝ E) ∞
      (fun z : M × M => ContinuousLinearMap.inCoordinates
        (Tensor0SModel 1 ℝ E) (fun p : M => Tensor0SSpace 1 I p)
        (Tensor0SModel 1 ℝ E) (fun p : M => Tensor0SSpace 1 I p)
        y z.2 x z.1 (oneFormHeatFixedBundleNormalizedKernel g hst hg hflow K z.1 z.2)) (x, y) := by
  exact RicciFlow.Geometry.Bundle.contMDiffAt_kernelCoordinates_of_apply
    (I := I) (J := I.prod I)
    (F₁ := Tensor0SModel 1 ℝ E) (V₁ := fun p : M => Tensor0SSpace 1 I p)
    (F₂ := Tensor0SModel 1 ℝ E) (V₂ := fun p : M => Tensor0SSpace 1 I p)
    (Prod.snd : M × M → M) (Prod.fst : M × M → M)
    contMDiff_snd contMDiff_fst
    (fun z => oneFormHeatFixedBundleNormalizedKernel g hst hg hflow K z.1 z.2)
    (fun η => oneFormHeatFixedBundleNormalizedKernel_joint_bundle_apply_contMDiff
      g hst hg hflow hK η) (x, y)

/-- The fixed-metric adjoint is jointly smooth after transport by the
same constructed inverse gauge at the initial endpoint. -/
theorem oneFormHeatFixedBundleNormalizedKernelAdjoint_joint_bundle_apply_contMDiff
    (η : Tensor0SField (I := I) (M := M) ∞ 1) :
    ContMDiff (I.prod I) (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E)) ∞
      (fun z : M × M => (⟨z.2,
        oneFormHeatFixedBundleNormalizedKernelAdjoint g hst hg hflow hK z.1 z.2 (η z.1)⟩ :
          TotalSpace (Tensor0SModel 1 ℝ E) (fun y => Tensor0SSpace 1 I y))) := by
  exact ricciFlowCovectorGauge_symm_apply_contMDiff g hst.le
    (hg.comp (contMDiffOn_snd.prodMk contMDiffOn_fst) (fun _ hp => And.symm hp))
    hflow s ⟨le_rfl, hst.le⟩ (Prod.snd : M × M → M) contMDiff_snd
    (fun z => oneFormHeatNormalizedKernelAdjoint g hst hg hflow hK z.1 z.2 (η z.1))
    (oneFormHeatNormalizedKernelAdjoint_joint_bundle_apply_contMDiff g hst hg hflow hK η)

/-- All mixed spatial derivatives of the actual kernel exist in local
operator coordinates, with both endpoint fibers allowed to vary. -/
theorem oneFormHeatFixedBundleNormalizedKernelAdjoint_coordinates_contMDiffAt (x y : M) :
    ContMDiffAt (I.prod I)
      𝓘(ℝ, Tensor0SModel 1 ℝ E →L[ℝ] Tensor0SModel 1 ℝ E) ∞
      (fun z : M × M => ContinuousLinearMap.inCoordinates
        (Tensor0SModel 1 ℝ E) (fun p : M => Tensor0SSpace 1 I p)
        (Tensor0SModel 1 ℝ E) (fun p : M => Tensor0SSpace 1 I p)
        x z.1 y z.2 (oneFormHeatFixedBundleNormalizedKernelAdjoint g hst hg hflow hK z.1 z.2))
      (x, y) := by
  exact RicciFlow.Geometry.Bundle.contMDiffAt_kernelCoordinates_of_apply
    (I := I) (J := I.prod I)
    (F₁ := Tensor0SModel 1 ℝ E) (V₁ := fun p : M => Tensor0SSpace 1 I p)
    (F₂ := Tensor0SModel 1 ℝ E) (V₂ := fun p : M => Tensor0SSpace 1 I p)
    (Prod.fst : M × M → M) (Prod.snd : M × M → M)
    contMDiff_fst contMDiff_snd
    (fun z => oneFormHeatFixedBundleNormalizedKernelAdjoint g hst hg hflow hK z.1 z.2)
    (fun η => oneFormHeatFixedBundleNormalizedKernelAdjoint_joint_bundle_apply_contMDiff
      g hst hg hflow hK η) (x, y)

end RicciFlow.Analysis.Heat.Evolving
