/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSmoothFrameLift
public import Smoothability.Topology.IntrinsicFrameTransition
public import Smoothability.Topology.RepresentedSectionAtlas
public import Smoothability.LinearAlgebra.PositiveSpinSmoothAction

/-! # A smooth frame-section cover of the original tangent Spin lift

The cover is constructed from the original Spin lift. Its actual represented
principal divisions are smooth; no smoothness of the old stored cocycle is used.
-/

public section
noncomputable section
open Bundle TopologicalSpace TauCeti
open scoped Bundle Manifold ContDiff

namespace Smoothability.TangentSpinLift

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Actual sections in the original cover with smooth original projected frame columns. -/
structure SmoothFrameLiftCover (s : TangentSpinLift I M) where
  cover : M → Opens M
  mem_cover : ∀ x, x ∈ cover x
  localSection : ∀ x, C(cover x, s.TotalSpace)
  localSection_proj : ∀ x (y : cover x), (localSection x y).proj = y.val
  frame_smooth : ∀ x (i : Fin 4), ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
    (fun y : cover x => (s.frameProjection (localSection x y)).evaluation.2 (Pi.single i 1))

/-- The new frame-section cover is constructed from the supplied original Spin lift alone. -/
@[expose] def smoothFrameLiftCover (s : TangentSpinLift I M) : s.SmoothFrameLiftCover :=
  Classical.choice (by
    obtain ⟨U, hU, σ, hσ, hs⟩ := s.exists_smooth_frameLift_cover
    exact ⟨⟨U, hU, σ, hσ, hs⟩⟩)

namespace SmoothFrameLiftCover

local notation "Q₄" => realCliffordForm 4 0
local notation "SpinRange" => MonoidHom.range (spinGroup.toUnits (Q := Q₄))
local notation "SpinModel" => LieSubalgebra.toSubmodule
  (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, CliffordAlgebra Q₄)) SpinRange)
local notation "η" => TauCeti.CliffordAlgebra.realCliffordSpinContinuousMulEquivUnitsRange 4

variable {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

/-- A real-smooth representation of the canonical Spin range gives smooth actual
represented divisions of these original sections. The representation is unchanged. -/
theorem contMDiff_representedTransition
    {K E : Type*} [NontriviallyNormedField K] [NormedAlgebra ℝ K]
    [NormedAddCommGroup E] [NormedSpace K E] [NormedSpace ℝ E]
    [IsScalarTower ℝ K E] (ρ : spinGroup Q₄ →ₜ* (E →L[K] E))
    (hρ : ContMDiff 𝓘(ℝ, SpinModel) 𝓘(ℝ, E →L[K] E) ∞
      (fun a : SpinRange => ρ ((η).symm a))) (i j : M) :
    ContMDiff I 𝓘(ℝ, E →L[K] E) ∞
      (cechRepresentationSectionTransition s.cover s.spinTransitions s.spinCocycle
        s.isCover ρ
        c.cover c.localSection c.localSection_proj i j) := by
  let p : C(↥(c.cover i ⊓ c.cover j), s.TotalSpace) :=
    (c.localSection i).comp ⟨fun x => ⟨x.val, x.property.1⟩,
      continuous_subtype_val.subtype_mk _⟩
  let q : C(↥(c.cover i ⊓ c.cover j), s.TotalSpace) :=
    (c.localSection j).comp ⟨fun x => ⟨x.val, x.property.2⟩,
      continuous_subtype_val.subtype_mk _⟩
  have hp (x : ↥(c.cover i ⊓ c.cover j)) : (p x).proj = x.val := c.localSection_proj i _
  have hq (x : ↥(c.cover i ⊓ c.cover j)) : (q x).proj = x.val := c.localSection_proj j _
  have hps (a : Fin 4) : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun x => (s.frameProjection (p x)).evaluation.2 (Pi.single a 1)) :=
    (c.frame_smooth i a).comp (contMDiff_inclusion (I := I) inf_le_left)
  have hqs (a : Fin 4) : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun x => (s.frameProjection (q x)).evaluation.2 (Pi.single a 1)) :=
    (c.frame_smooth j a).comp (contMDiff_inclusion (I := I) inf_le_right)
  have ht := s.contMDiff_sectionTransition_range p q Subtype.val hp hq hps hqs
  apply (hρ.comp ht).congr
  intro x
  change ρ (s.sectionTransition p q (fun a => (hp a).trans (hq a).symm) x) =
    ρ ((η).symm (η (s.sectionTransition p q (fun a => (hp a).trans (hq a).symm) x)))
  rw [(η).symm_apply_apply]

open PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ
local notation "E(" r ")" => Module.End.eigenspace (Matrix.toLin' chirality) r

/-- The original full spinor represented transition is smooth on every new overlap. -/
theorem contMDiff_spinorTransition (i j : M) :
    ContMDiff I 𝓘(ℝ, S →L[ℂ] S) ∞
      (cechRepresentationSectionTransition s.cover s.spinTransitions s.spinCocycle
        s.isCover spinLinearRepresentation
        c.cover c.localSection c.localSection_proj i j) :=
  c.contMDiff_representedTransition spinLinearRepresentation
    contMDiff_spinLinearRepresentation_range i j

/-- Positive chirality retains the actual eigenspace and original represented transition. -/
theorem contMDiff_positiveSpinorTransition (i j : M) :
    ContMDiff I 𝓘(ℝ, E(1) →L[ℂ] E(1)) ∞
      (cechRepresentationSectionTransition s.cover s.spinTransitions s.spinCocycle
        s.isCover (spinEigenspaceRepresentation 1)
        c.cover c.localSection c.localSection_proj i j) :=
  c.contMDiff_representedTransition (spinEigenspaceRepresentation 1)
    contMDiff_positiveSpinRepresentation_range i j

/-- Negative chirality uses its original eigenspace with the same exact principal division. -/
theorem contMDiff_negativeSpinorTransition (i j : M) :
    ContMDiff I 𝓘(ℝ, E(-1) →L[ℂ] E(-1)) ∞
      (cechRepresentationSectionTransition s.cover s.spinTransitions s.spinCocycle
        s.isCover (spinEigenspaceRepresentation (-1))
        c.cover c.localSection c.localSection_proj i j) :=
  c.contMDiff_representedTransition (spinEigenspaceRepresentation (-1))
    contMDiff_negativeSpinRepresentation_range i j

end SmoothFrameLiftCover
end Smoothability.TangentSpinLift
