/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSmoothFrameCover
public import Smoothability.Topology.TangentChiralSpinorBundle

/-! # Smooth atlases on the original full and chiral spinor bundles

Every atlas is constructed from the original tangent Spin lift alone. The
fibres, projections, total-space topology and original representations stay
unchanged. Complex linearity and real smoothness are stated separately.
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

/-- The full spinor atlas consists of actual section charts on the original total space. -/
@[expose, instance_reducible] def spinorSmoothAtlas (s : TangentSpinLift I M) :
    FiberBundle S s.spinorCore.Fiber :=
  cechRepresentationSectionFiberBundle s.cover s.spinTransitions s.spinCocycle s.isCover
    spinLinearRepresentation s.smoothFrameLiftCover.cover s.smoothFrameLiftCover.mem_cover
    s.smoothFrameLiftCover.localSection s.smoothFrameLiftCover.localSection_proj

/-- The selected full spinor charts are complex-linear in the original fibres. -/
theorem spinorSmoothAtlas_vectorBundle (s : TangentSpinLift I M) :
    let _ : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
    VectorBundle ℂ S s.spinorCore.Fiber :=
  cechRepresentationSectionVectorBundle s.cover s.spinTransitions s.spinCocycle s.isCover
    spinLinearRepresentation s.smoothFrameLiftCover.cover s.smoothFrameLiftCover.mem_cover
    s.smoothFrameLiftCover.localSection s.smoothFrameLiftCover.localSection_proj

/-- The same full atlas is real-linear with the inherited original scalar action. -/
theorem spinorSmoothAtlas_realVectorBundle (s : TangentSpinLift I M) :
    let _ : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
    VectorBundle ℝ S s.spinorCore.Fiber :=
  cechRepresentationSectionRealVectorBundle s.cover s.spinTransitions s.spinCocycle s.isCover
    spinLinearRepresentation s.smoothFrameLiftCover.cover s.smoothFrameLiftCover.mem_cover
    s.smoothFrameLiftCover.localSection s.smoothFrameLiftCover.localSection_proj

/-- The original full spinor bundle admits its constructed smooth real atlas,
with no extra regularity assumption on the original tangent Spin lift. -/
theorem spinorSmoothAtlas_contMDiffVectorBundle (s : TangentSpinLift I M) :
    let _ : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
    let _ : VectorBundle ℝ S s.spinorCore.Fiber := s.spinorSmoothAtlas_realVectorBundle
    ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  cechRepresentationSectionContMDiffVectorBundle s.cover s.spinTransitions s.spinCocycle
    s.isCover spinLinearRepresentation s.smoothFrameLiftCover.cover
    s.smoothFrameLiftCover.mem_cover s.smoothFrameLiftCover.localSection
    s.smoothFrameLiftCover.localSection_proj s.smoothFrameLiftCover.contMDiff_spinorTransition

/-- The actual chiral eigenspace carries section charts in its original total-space topology. -/
@[expose, instance_reducible] def chiralSpinorSmoothAtlas (s : TangentSpinLift I M) (r : ℂ) :
    FiberBundle E(r) (s.chiralSpinorCore r).Fiber :=
  cechRepresentationSectionFiberBundle s.cover s.spinTransitions s.spinCocycle s.isCover
    (spinEigenspaceRepresentation r) s.smoothFrameLiftCover.cover s.smoothFrameLiftCover.mem_cover
    s.smoothFrameLiftCover.localSection s.smoothFrameLiftCover.localSection_proj

/-- Every actual chiral section chart preserves the original complex scalar action. -/
theorem chiralSpinorSmoothAtlas_vectorBundle (s : TangentSpinLift I M) (r : ℂ) :
    let _ : FiberBundle E(r) (s.chiralSpinorCore r).Fiber := s.chiralSpinorSmoothAtlas r
    VectorBundle ℂ E(r) (s.chiralSpinorCore r).Fiber :=
  cechRepresentationSectionVectorBundle s.cover s.spinTransitions s.spinCocycle s.isCover
    (spinEigenspaceRepresentation r) s.smoothFrameLiftCover.cover s.smoothFrameLiftCover.mem_cover
    s.smoothFrameLiftCover.localSection s.smoothFrameLiftCover.localSection_proj

/-- The actual chiral section charts also preserve the inherited real scalar action. -/
theorem chiralSpinorSmoothAtlas_realVectorBundle (s : TangentSpinLift I M) (r : ℂ) :
    let _ : FiberBundle E(r) (s.chiralSpinorCore r).Fiber := s.chiralSpinorSmoothAtlas r
    VectorBundle ℝ E(r) (s.chiralSpinorCore r).Fiber :=
  cechRepresentationSectionRealVectorBundle s.cover s.spinTransitions s.spinCocycle s.isCover
    (spinEigenspaceRepresentation r) s.smoothFrameLiftCover.cover s.smoothFrameLiftCover.mem_cover
    s.smoothFrameLiftCover.localSection s.smoothFrameLiftCover.localSection_proj

/-- Positive chirality has a smooth atlas on its original rank-two complex fibres. -/
theorem positiveSpinorSmoothAtlas_contMDiffVectorBundle (s : TangentSpinLift I M) :
    let _ : FiberBundle E(1) (s.chiralSpinorCore 1).Fiber := s.chiralSpinorSmoothAtlas 1
    let _ : VectorBundle ℝ E(1) (s.chiralSpinorCore 1).Fiber :=
      s.chiralSpinorSmoothAtlas_realVectorBundle 1
    ContMDiffVectorBundle ∞ E(1) (s.chiralSpinorCore 1).Fiber I :=
  cechRepresentationSectionContMDiffVectorBundle s.cover s.spinTransitions s.spinCocycle
    s.isCover (spinEigenspaceRepresentation 1) s.smoothFrameLiftCover.cover
    s.smoothFrameLiftCover.mem_cover s.smoothFrameLiftCover.localSection
    s.smoothFrameLiftCover.localSection_proj
    s.smoothFrameLiftCover.contMDiff_positiveSpinorTransition

/-- Negative chirality has a smooth atlas on its original rank-two complex fibres. -/
theorem negativeSpinorSmoothAtlas_contMDiffVectorBundle (s : TangentSpinLift I M) :
    let _ : FiberBundle E(-1) (s.chiralSpinorCore (-1)).Fiber := s.chiralSpinorSmoothAtlas (-1)
    let _ : VectorBundle ℝ E(-1) (s.chiralSpinorCore (-1)).Fiber :=
      s.chiralSpinorSmoothAtlas_realVectorBundle (-1)
    ContMDiffVectorBundle ∞ E(-1) (s.chiralSpinorCore (-1)).Fiber I :=
  cechRepresentationSectionContMDiffVectorBundle s.cover s.spinTransitions s.spinCocycle
    s.isCover (spinEigenspaceRepresentation (-1)) s.smoothFrameLiftCover.cover
    s.smoothFrameLiftCover.mem_cover s.smoothFrameLiftCover.localSection
    s.smoothFrameLiftCover.localSection_proj
    s.smoothFrameLiftCover.contMDiff_negativeSpinorTransition

end Smoothability.TangentSpinLift
