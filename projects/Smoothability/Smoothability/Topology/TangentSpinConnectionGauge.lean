/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinConnectionLocal
public import Smoothability.Topology.TangentFramePrincipalTransition
public import Smoothability.Topology.SpinRepresentationGauge

/-! # The original represented principal gauge equation on actual overlaps -/

public section
noncomputable section
open Bundle TauCeti TauCeti.CliffordAlgebra
open scoped Manifold ContDiff Matrix Matrix.Norms.Operator
namespace Smoothability.TangentSpinLift.SmoothFrameLiftCover
open PositiveCliffordQuaternionic
attribute [local instance] Matrix.linftyOpTopologicalSpace
attribute [local instance] LieGroup.minSmoothnessThree
attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

local notation "Q₄" => realCliffordForm 4 0
local notation "S" => Fin 4 → ℂ
local notation "Mat" => Matrix (Fin 4) (Fin 4) ℝ
local notation "SpinRange" => MonoidHom.range (spinGroup.toUnits (Q := Q₄))
local notation "SORange" => MonoidHom.range
  (QuadraticMap.specialOrthogonalToGeneralLinear (Q₄ : QuadraticForm ℝ (Fin 4 → ℝ)))
local notation "SpinModel" => LieSubalgebra.toSubmodule
  (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, CliffordAlgebra Q₄)) SpinRange)
local notation "SpinI" => 𝓘(ℝ, SpinModel)
local notation "η" => realCliffordSpinContinuousMulEquivUnitsRange 4
local notation "ρ" => (fun g : SpinRange => spinLinearRepresentation
  (ContinuousMulEquiv.symm (realCliffordSpinContinuousMulEquivUnitsRange 4) g))

/-- The same original transition has exactly the existing cross-frame matrix. -/
theorem spinProjectionMatrix_frameSpinTransition (a b : M)
    (z : ↥(c.cover a ⊓ c.cover b)) :
    spinProjectionMatrix (η (c.frameSpinTransition a b z)) = c.frameChangeMatrix a b z.val := by
  have h := congrArg (fun q : SORange => (q.val : Mat))
    (spinProjection_originalDoubleCover 4 (c.frameSpinTransition a b z))
  exact h.trans (c.frameChangeMatrix_eq_principalProjection a b z).symm

private theorem mdifferentiableAt_frameChangeMatrix_entry (a b : M)
    (z : ↥(c.cover a ⊓ c.cover b)) (i j : Fin 4) :
    MDifferentiableAt I 𝓘(ℝ) (fun x => c.frameChangeMatrix a b x i j) z.val := by
  have hb := (c.contMDiffOn_frameColumn b i).contMDiffAt
    ((c.cover b).isOpen.mem_nhds z.property.2)
  have ha := (c.contMDiffOn_frameColumn a j).contMDiffAt
    ((c.cover a).isOpen.mem_nhds z.property.1)
  have h := (s.metric.contMDiff z.val).clm_bundle_apply₂ hb ha
  exact (contMDiffAt_totalSpace.mp h).2.mdifferentiableAt (by simp)

private theorem projected_transition_derivative_entry (a b : M)
    (z : ↥(c.cover a ⊓ c.cover b)) (u : TangentSpace I z) (i j : Fin 4) :
    (mvfderiv SpinI spinProjectionMatrix (η (c.frameSpinTransition a b z))
      (mfderiv I SpinI (fun w : ↥(c.cover a ⊓ c.cover b) =>
        η (c.frameSpinTransition a b w)) z u)) i j =
      mvfderiv I (fun x => c.frameChangeMatrix a b x i j) z.val
        (mfderiv I I (Subtype.val : ↥(c.cover a ⊓ c.cover b) → M) z u) := by
  let r : ↥(c.cover a ⊓ c.cover b) → SpinRange :=
    fun w => η (c.frameSpinTransition a b w)
  let E : Mat →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((LinearMap.proj j : (Fin 4 → ℝ) →ₗ[ℝ] ℝ).comp
      (LinearMap.proj i : Mat →ₗ[ℝ] (Fin 4 → ℝ)))
  let f : M → ℝ := fun x => c.frameChangeMatrix a b x i j
  have hr : MDifferentiableAt I SpinI r z :=
    (c.contMDiff_frameSpinTransition_range a b).mdifferentiableAt (by simp)
  have hp : MDifferentiableAt SpinI 𝓘(ℝ, Mat) spinProjectionMatrix (r z) :=
    contMDiff_spinProjectionMatrix.mdifferentiableAt (by simp)
  have he := (E.hasMFDerivAt.comp (r z) hp.hasMFDerivAt).mfderiv
  have he' := congrArg
    (fun L : TangentSpace SpinI (r z) →L[ℝ] ℝ => L (mfderiv I SpinI r z u)) he
  have hEr : MDifferentiableAt SpinI 𝓘(ℝ) (E ∘ spinProjectionMatrix) (r z) :=
    E.mdifferentiableAt.comp (r z) hp
  have hc := mvfderiv_comp_apply z hEr hr u
  have hf : ((E ∘ spinProjectionMatrix) ∘ r) =
      f ∘ (Subtype.val : ↥(c.cover a ⊓ c.cover b) → M) := by
    funext w
    exact congrArg (fun A : Mat => A i j) (c.spinProjectionMatrix_frameSpinTransition a b w)
  have hh := congrArg (fun k : ↥(c.cover a ⊓ c.cover b) → ℝ => mvfderiv I k z u) hf
  have hb := mvfderiv_comp_apply z (c.mdifferentiableAt_frameChangeMatrix_entry a b z i j)
    ((contMDiff_subtype_val (I := I) (n := ∞)).mdifferentiableAt (by simp)) u
  exact he'.symm.trans (hc.symm.trans (hh.trans hb))

private theorem projected_transition_gauge (a b : M)
    (z : ↥(c.cover a ⊓ c.cover b)) (u : TangentSpace I z) :
    let r := fun w : ↥(c.cover a ⊓ c.cover b) => η (c.frameSpinTransition a b w)
    let v := mfderiv I I (Subtype.val : ↥(c.cover a ⊓ c.cover b) → M) z u
    mvfderiv SpinI spinProjectionMatrix (r z) (mfderiv I SpinI r z u) +
        (c.frameConnectionSkew b z.val z.property.2 v : Mat) * spinProjectionMatrix (r z) =
      spinProjectionMatrix (r z) * (c.frameConnectionSkew a z.val z.property.1 v : Mat) := by
  dsimp only
  apply Matrix.ext
  intro i j
  have h := c.frameConnectionMatrix_gauge a b z.val z.property.1 z.property.2
    (mfderiv I I (Subtype.val : ↥(c.cover a ⊓ c.cover b) → M) z u) i j
  have hd := c.projected_transition_derivative_entry a b z u i j
  have hp := c.spinProjectionMatrix_frameSpinTransition a b z
  have hb := congrArg (fun R : Mat =>
    (c.frameConnectionMatrix b z.val
      (mfderiv I I (Subtype.val : ↥(c.cover a ⊓ c.cover b) → M) z u) * R) i j) hp
  have ha := congrArg (fun R : Mat =>
    (R * c.frameConnectionMatrix a z.val
      (mfderiv I I (Subtype.val : ↥(c.cover a ⊓ c.cover b) → M) z u)) i j) hp
  exact (congrArg₂ (fun x y : ℝ => x + y) hd hb).trans (h.trans ha.symm)

private theorem represented_transition_eq (a b : M)
    (z : ↥(c.cover a ⊓ c.cover b)) :
    spinLinearRepresentation (c.frameSpinTransition a b z) =
      ρ (η (c.frameSpinTransition a b z)) :=
  (congrArg spinLinearRepresentation
    ((η).symm_apply_apply (c.frameSpinTransition a b z))).symm

private theorem represented_transition_derivative (a b : M)
    (z : ↥(c.cover a ⊓ c.cover b)) (u : TangentSpace I z) :
    mvfderiv I (fun w : ↥(c.cover a ⊓ c.cover b) =>
      spinLinearRepresentation (c.frameSpinTransition a b w)) z u =
    mvfderiv SpinI ρ (η (c.frameSpinTransition a b z))
      (mfderiv I SpinI (fun w : ↥(c.cover a ⊓ c.cover b) =>
        η (c.frameSpinTransition a b w)) z u) := by
  let r : ↥(c.cover a ⊓ c.cover b) → SpinRange :=
    fun w => η (c.frameSpinTransition a b w)
  have hr : MDifferentiableAt I SpinI r z :=
    (c.contMDiff_frameSpinTransition_range a b).mdifferentiableAt (by simp)
  have hc := mvfderiv_comp_apply z
    (contMDiff_spinLinearRepresentation_range.mdifferentiableAt (by simp)) hr u
  have hT : (fun w : ↥(c.cover a ⊓ c.cover b) =>
      spinLinearRepresentation (c.frameSpinTransition a b w)) = ρ ∘ r :=
    funext (c.represented_transition_eq a b)
  exact (congrArg (fun k : ↥(c.cover a ⊓ c.cover b) → (S →L[ℂ] S) =>
    mvfderiv I k z u) hT).trans hc

/-- Actual local spinor coefficients obey the original principal overlap gauge
law. The direction on the base is the actual differential of the open inclusion. -/
theorem spinConnectionLocal_gauge (a b : M) (z : ↥(c.cover a ⊓ c.cover b))
    (u : TangentSpace I z) :
    let v := mfderiv I I (Subtype.val : ↥(c.cover a ⊓ c.cover b) → M) z u
    let T := fun w : ↥(c.cover a ⊓ c.cover b) =>
      spinLinearRepresentation (c.frameSpinTransition a b w)
    mvfderiv I T z u + (c.spinConnectionLocal b z.val z.property.2 v).comp (T z) =
      (T z).comp (c.spinConnectionLocal a z.val z.property.1 v) := by
  let r : ↥(c.cover a ⊓ c.cover b) → SpinRange :=
    fun w => η (c.frameSpinTransition a b w)
  let v := mfderiv I I (Subtype.val : ↥(c.cover a ⊓ c.cover b) → M) z u
  let X := mfderiv I SpinI r z u
  let A := c.frameConnectionSkew a z.val z.property.1 v
  let B := c.frameConnectionSkew b z.val z.property.2 v
  have hg := spinRepresentation_gauge_of_projection (r z) X A B
    (c.projected_transition_gauge a b z u)
  have hd := c.represented_transition_derivative a b z u
  have hT := c.represented_transition_eq a b z
  have hb := congrArg (fun T : S →L[ℂ] S =>
    (c.spinConnectionLocal b z.val z.property.2 v).comp T) hT
  have ha := congrArg (fun T : S →L[ℂ] S =>
    T.comp (c.spinConnectionLocal a z.val z.property.1 v)) hT
  exact (congrArg₂ (fun U V : S →L[ℂ] S => U + V) hd hb).trans (hg.trans ha.symm)

end Smoothability.TangentSpinLift.SmoothFrameLiftCover
