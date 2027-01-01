/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSmoothSpinorBundle
public import Smoothability.Topology.TangentSpinorSplitting
public import Smoothability.Topology.SmoothRepresentedSectionMap
public import Smoothability.LinearAlgebra.QuaternionicRealLinear

/-! # Smoothness of the original quaternionic and chiral splitting maps

All maps are the previously constructed continuous maps on the original total
spaces. Their exact principal-evaluation equations supply constant coordinates
in the constructed section atlases. Quaternionic symmetry is real-linear.
-/

public section
noncomputable section
open Bundle TopologicalSpace
open scoped Bundle Manifold ContDiff

namespace Smoothability.TangentSpinLift

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ
local notation "E(" r ")" => Module.End.eigenspace (Matrix.toLin' chirality) r

/-- The original full quaternionic symmetry is smooth over the real scalar field. -/
theorem contMDiff_spinorQuaternionic (s : TangentSpinLift I M) :
    let _ : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
    ContMDiff (I.prod 𝓘(ℝ, S)) (I.prod 𝓘(ℝ, S)) ∞ s.spinorQuaternionic :=
  contMDiff_cechRepresentationSectionMap s.cover s.spinTransitions s.spinCocycle s.isCover
    spinLinearRepresentation spinLinearRepresentation s.smoothFrameLiftCover.cover
    s.smoothFrameLiftCover.mem_cover s.smoothFrameLiftCover.localSection
    s.smoothFrameLiftCover.localSection_proj
    s.smoothFrameLiftCover.contMDiff_spinorTransition
    s.smoothFrameLiftCover.contMDiff_spinorTransition
    s.spinorQuaternionic s.spinorQuaternionic_proj
    quaternionicRealContinuousLinearMap
    (fun i x v =>
      s.spinorQuaternionic_evaluation (s.smoothFrameLiftCover.localSection i x) v)

/-- The original positive chiral quaternionic map is smooth on its actual eigenspace bundle. -/
theorem contMDiff_positiveSpinorQuaternionic (s : TangentSpinLift I M) :
    let _ : FiberBundle E(1) (s.chiralSpinorCore 1).Fiber := s.chiralSpinorSmoothAtlas 1
    ContMDiff (I.prod 𝓘(ℝ, E(1))) (I.prod 𝓘(ℝ, E(1))) ∞ s.positiveSpinorQuaternionic :=
  contMDiff_cechRepresentationSectionMap s.cover s.spinTransitions s.spinCocycle s.isCover
    (spinEigenspaceRepresentation 1) (spinEigenspaceRepresentation 1) s.smoothFrameLiftCover.cover
    s.smoothFrameLiftCover.mem_cover s.smoothFrameLiftCover.localSection
    s.smoothFrameLiftCover.localSection_proj
    s.smoothFrameLiftCover.contMDiff_positiveSpinorTransition
    s.smoothFrameLiftCover.contMDiff_positiveSpinorTransition
    s.positiveSpinorQuaternionic s.positiveSpinorQuaternionic_proj
    positiveChiralQuaternionicRealContinuousLinearMap
    (fun i x v =>
      s.positiveSpinorQuaternionic_evaluation (s.smoothFrameLiftCover.localSection i x) v)

/-- The original negative chiral quaternionic map is smooth on its actual eigenspace bundle. -/
theorem contMDiff_negativeSpinorQuaternionic (s : TangentSpinLift I M) :
    let _ : FiberBundle E(-1) (s.chiralSpinorCore (-1)).Fiber :=
      s.chiralSpinorSmoothAtlas (-1)
    ContMDiff (I.prod 𝓘(ℝ, E(-1))) (I.prod 𝓘(ℝ, E(-1))) ∞ s.negativeSpinorQuaternionic :=
  contMDiff_cechRepresentationSectionMap s.cover s.spinTransitions s.spinCocycle s.isCover
    (spinEigenspaceRepresentation (-1)) (spinEigenspaceRepresentation (-1))
    s.smoothFrameLiftCover.cover
    s.smoothFrameLiftCover.mem_cover s.smoothFrameLiftCover.localSection
    s.smoothFrameLiftCover.localSection_proj
    s.smoothFrameLiftCover.contMDiff_negativeSpinorTransition
    s.smoothFrameLiftCover.contMDiff_negativeSpinorTransition
    s.negativeSpinorQuaternionic s.negativeSpinorQuaternionic_proj
    negativeChiralQuaternionicRealContinuousLinearMap
    (fun i x v =>
      s.negativeSpinorQuaternionic_evaluation (s.smoothFrameLiftCover.localSection i x) v)

/-- The original positive chiral inclusion is smooth between the constructed atlases. -/
theorem contMDiff_positiveSpinorInclusion (s : TangentSpinLift I M) :
    let _ : FiberBundle E(1) (s.chiralSpinorCore 1).Fiber := s.chiralSpinorSmoothAtlas 1
    let _ : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
    ContMDiff (I.prod 𝓘(ℝ, E(1))) (I.prod 𝓘(ℝ, S)) ∞ (s.chiralSpinorInclusion 1) :=
  contMDiff_cechRepresentationSectionMap s.cover s.spinTransitions s.spinCocycle s.isCover
    (spinEigenspaceRepresentation 1) spinLinearRepresentation s.smoothFrameLiftCover.cover
    s.smoothFrameLiftCover.mem_cover s.smoothFrameLiftCover.localSection
    s.smoothFrameLiftCover.localSection_proj
    s.smoothFrameLiftCover.contMDiff_positiveSpinorTransition
    s.smoothFrameLiftCover.contMDiff_spinorTransition
    (s.chiralSpinorInclusion 1) (s.chiralSpinorInclusion_proj 1)
    ((E(1)).subtypeL.restrictScalars ℝ)
    (fun i x v =>
      s.chiralSpinorInclusion_evaluation 1 (s.smoothFrameLiftCover.localSection i x) v)

/-- The original negative chiral inclusion is smooth between the constructed atlases. -/
theorem contMDiff_negativeSpinorInclusion (s : TangentSpinLift I M) :
    let _ : FiberBundle E(-1) (s.chiralSpinorCore (-1)).Fiber :=
      s.chiralSpinorSmoothAtlas (-1)
    let _ : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
    ContMDiff (I.prod 𝓘(ℝ, E(-1))) (I.prod 𝓘(ℝ, S)) ∞ (s.chiralSpinorInclusion (-1)) :=
  contMDiff_cechRepresentationSectionMap s.cover s.spinTransitions s.spinCocycle s.isCover
    (spinEigenspaceRepresentation (-1)) spinLinearRepresentation s.smoothFrameLiftCover.cover
    s.smoothFrameLiftCover.mem_cover s.smoothFrameLiftCover.localSection
    s.smoothFrameLiftCover.localSection_proj
    s.smoothFrameLiftCover.contMDiff_negativeSpinorTransition
    s.smoothFrameLiftCover.contMDiff_spinorTransition
    (s.chiralSpinorInclusion (-1)) (s.chiralSpinorInclusion_proj (-1))
    ((E(-1)).subtypeL.restrictScalars ℝ)
    (fun i x v =>
      s.chiralSpinorInclusion_evaluation (-1) (s.smoothFrameLiftCover.localSection i x) v)

/-- The original positive chiral projection is smooth with unchanged fibre equations. -/
theorem contMDiff_positiveSpinorProjection (s : TangentSpinLift I M) :
    let _ : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
    let _ : FiberBundle E(1) (s.chiralSpinorCore 1).Fiber := s.chiralSpinorSmoothAtlas 1
    ContMDiff (I.prod 𝓘(ℝ, S)) (I.prod 𝓘(ℝ, E(1))) ∞ s.positiveSpinorProjection :=
  contMDiff_cechRepresentationSectionMap s.cover s.spinTransitions s.spinCocycle s.isCover
    spinLinearRepresentation (spinEigenspaceRepresentation 1) s.smoothFrameLiftCover.cover
    s.smoothFrameLiftCover.mem_cover s.smoothFrameLiftCover.localSection
    s.smoothFrameLiftCover.localSection_proj
    s.smoothFrameLiftCover.contMDiff_spinorTransition
    s.smoothFrameLiftCover.contMDiff_positiveSpinorTransition
    s.positiveSpinorProjection s.positiveSpinorProjection_proj
    (positiveChiralProjection.toContinuousLinearMap.restrictScalars ℝ)
    (fun i x v =>
      s.positiveSpinorProjection_evaluation (s.smoothFrameLiftCover.localSection i x) v)

/-- The original negative chiral projection is smooth with unchanged fibre equations. -/
theorem contMDiff_negativeSpinorProjection (s : TangentSpinLift I M) :
    let _ : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
    let _ : FiberBundle E(-1) (s.chiralSpinorCore (-1)).Fiber :=
      s.chiralSpinorSmoothAtlas (-1)
    ContMDiff (I.prod 𝓘(ℝ, S)) (I.prod 𝓘(ℝ, E(-1))) ∞ s.negativeSpinorProjection :=
  contMDiff_cechRepresentationSectionMap s.cover s.spinTransitions s.spinCocycle s.isCover
    spinLinearRepresentation (spinEigenspaceRepresentation (-1)) s.smoothFrameLiftCover.cover
    s.smoothFrameLiftCover.mem_cover s.smoothFrameLiftCover.localSection
    s.smoothFrameLiftCover.localSection_proj
    s.smoothFrameLiftCover.contMDiff_spinorTransition
    s.smoothFrameLiftCover.contMDiff_negativeSpinorTransition
    s.negativeSpinorProjection s.negativeSpinorProjection_proj
    (negativeChiralProjection.toContinuousLinearMap.restrictScalars ℝ)
    (fun i x v =>
      s.negativeSpinorProjection_evaluation (s.smoothFrameLiftCover.localSection i x) v)

end Smoothability.TangentSpinLift
