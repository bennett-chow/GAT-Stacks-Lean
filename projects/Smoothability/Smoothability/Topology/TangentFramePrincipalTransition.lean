/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentFrameGauge

/-! # Exact original principal transitions of the smooth frame cover -/

public section
noncomputable section
open Bundle TopologicalSpace TauCeti
open scoped Manifold ContDiff Matrix

namespace Smoothability.TangentSpinLift.SmoothFrameLiftCover

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

local notation "Q₄" => realCliffordForm 4 0
local notation "SpinRange" => MonoidHom.range (spinGroup.toUnits (Q := Q₄))
local notation "SpinModel" => LieSubalgebra.toSubmodule
  (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, CliffordAlgebra Q₄)) SpinRange)
local notation "η" => TauCeti.CliffordAlgebra.realCliffordSpinContinuousMulEquivUnitsRange 4

/-- The actual right principal division on the original overlap, from a to b. -/
@[expose] def frameSpinTransition (a b : M) :
    C(↥(c.cover a ⊓ c.cover b), spinGroup Q₄) :=
  s.sectionTransition
    ((c.localSection a).comp ⟨fun x => ⟨x.val, x.property.1⟩,
      continuous_subtype_val.subtype_mk _⟩)
    ((c.localSection b).comp ⟨fun x => ⟨x.val, x.property.2⟩,
      continuous_subtype_val.subtype_mk _⟩)
    (fun x => (c.localSection_proj a ⟨x.val, x.property.1⟩).trans
      (c.localSection_proj b ⟨x.val, x.property.2⟩).symm)

/-- Its original right action sends the b-section to the a-section. -/
theorem frameSpinTransition_action (a b : M) (x : ↥(c.cover a ⊓ c.cover b)) :
    s.rightTranslation (c.frameSpinTransition a b x)
        (c.localSection b ⟨x.val, x.property.2⟩) =
      c.localSection a ⟨x.val, x.property.1⟩ := by
  unfold frameSpinTransition
  exact s.sectionTransition_action _ _ _ x

private theorem projectedFrameAt_rightTranslation (p : s.TotalSpace) (r : spinGroup Q₄)
    (x : M) (hp : p.proj = x) (v : Fin 4 → ℝ) :
    s.projectedFrameAt (s.rightTranslation r p) x hp v =
      s.projectedFrameAt p x hp (r • v) := by
  subst x
  exact s.frameProjection_rightTranslation p r v

/-- The cross-frame metric matrix is exactly the projection of the actual Spin
transition, with its original order, frame and topology. -/
theorem frameChangeMatrix_eq_principalProjection (a b : M)
    (x : ↥(c.cover a ⊓ c.cover b)) :
    c.frameChangeMatrix a b x.val =
      (QuadraticMap.specialOrthogonalToGeneralLinear Q₄
        ((CliffordAlgebra.realCliffordSpinDoubleCoverZero 4).rightHom
          (c.frameSpinTransition a b x)) : Matrix (Fin 4) (Fin 4) ℝ) := by
  let p := c.localSection a ⟨x.val, x.property.1⟩
  let q := c.localSection b ⟨x.val, x.property.2⟩
  let r := c.frameSpinTransition a b x
  have hp : p.proj = x.val := c.localSection_proj a _
  have hq : q.proj = x.val := c.localSection_proj b _
  have hact : s.rightTranslation r q = p := c.frameSpinTransition_action a b x
  ext i j
  have hframe : s.projectedFrameAt p x.val hp (Pi.single j 1) =
      s.projectedFrameAt q x.val hq (r • Pi.single j 1) := by
    simpa only [hact] using projectedFrameAt_rightTranslation q r x.val hq (Pi.single j 1)
  have hc := bilin_positiveCliffordFrame_coordinate
    (s.metric.inner x.val).toBilinForm (s.metric.symm x.val)
    (s.projectedFrameAt q x.val hq) i (r • Pi.single j 1)
  rw [← hframe] at hc
  simp only [frameChangeMatrix, c.frameColumn_on a j x.val x.property.1,
    c.frameColumn_on b i x.val x.property.2,
    QuadraticMap.specialOrthogonalToGeneralLinear_apply]
  rw [CliffordAlgebra.realCliffordSpinDoubleCoverZero_rightHom,
    CliffordAlgebra.coe_spinToSpecialOrthogonal_apply]
  simpa only [r, p, q, ContinuousLinearMap.toBilinForm_apply,
    CliffordAlgebra.spinGroup_smul_apply] using hc

/-- The same original transition is smooth in the unchanged canonical Spin range atlas. -/
theorem contMDiff_frameSpinTransition_range (a b : M) :
    ContMDiff I 𝓘(ℝ, SpinModel) ∞
      (fun x : ↥(c.cover a ⊓ c.cover b) => η (c.frameSpinTransition a b x)) := by
  let p : C(↥(c.cover a ⊓ c.cover b), s.TotalSpace) :=
    (c.localSection a).comp ⟨fun x => ⟨x.val, x.property.1⟩,
      continuous_subtype_val.subtype_mk _⟩
  let q : C(↥(c.cover a ⊓ c.cover b), s.TotalSpace) :=
    (c.localSection b).comp ⟨fun x => ⟨x.val, x.property.2⟩,
      continuous_subtype_val.subtype_mk _⟩
  have hp (x : ↥(c.cover a ⊓ c.cover b)) : (p x).proj = x.val := c.localSection_proj a _
  have hq (x : ↥(c.cover a ⊓ c.cover b)) : (q x).proj = x.val := c.localSection_proj b _
  exact s.contMDiff_sectionTransition_range p q Subtype.val hp hq
    (fun i => (c.frame_smooth a i).comp (contMDiff_inclusion (I := I) inf_le_left))
    (fun i => (c.frame_smooth b i).comp (contMDiff_inclusion (I := I) inf_le_right))

end Smoothability.TangentSpinLift.SmoothFrameLiftCover
