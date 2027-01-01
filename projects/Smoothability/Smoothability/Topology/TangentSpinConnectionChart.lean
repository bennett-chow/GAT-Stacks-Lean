/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinConnectionGauge
public import Smoothability.Topology.TangentSmoothSpinorBundle
public import Smoothability.Topology.FrameConnectionCoordinate
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Local covariant derivatives in the original spinor section charts -/

public section
noncomputable section
open Bundle TauCeti.Manifold
open scoped Manifold ContDiff
namespace Smoothability.TangentSpinLift
open PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

local instance (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance : VectorBundle ℝ S s.spinorCore.Fiber := s.spinorSmoothAtlas_realVectorBundle
local instance : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

/-- The original selected chart, based at the actual smooth principal section. -/
@[expose] def spinorConnectionChart (a : M) :
    Trivialization S (Bundle.TotalSpace.proj : Bundle.TotalSpace S s.spinorCore.Fiber → M) :=
  trivializationAt S s.spinorCore.Fiber a

local instance (a : M) : MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold spinorConnectionChart
  infer_instance

/-- Its domain is exactly the constructed original principal section domain. -/
theorem spinorConnectionChart_baseSet (a : M) :
    (s.spinorConnectionChart a).baseSet = (s.smoothFrameLiftCover.cover a : Set M) := rfl

/-- The original local coefficient, extended by zero only for total definitions. -/
@[expose] def spinConnectionCoefficient (a x : M) :
    TangentSpace I x →L[ℝ] (S →L[ℂ] S) := by
  classical
  exact if hx : x ∈ s.smoothFrameLiftCover.cover a then
    s.smoothFrameLiftCover.spinConnectionLocal a x hx else 0

/-- The total coefficient agrees with the original one on its actual domain. -/
theorem spinConnectionCoefficient_on (a x : M)
    (hx : x ∈ s.smoothFrameLiftCover.cover a) :
    s.spinConnectionCoefficient a x = s.smoothFrameLiftCover.spinConnectionLocal a x hx := by
  simp only [spinConnectionCoefficient, dite_eq_left hx]

/-- Transport the original coefficient through the same actual fibre chart.
The finite-dimensional continuity argument does not install a new fibre norm. -/
@[expose] def spinConnectionOneForm (a x : M) :
    s.spinorCore.Fiber x →L[ℝ] TangentSpace I x →L[ℝ] s.spinorCore.Fiber x := by
  let e := s.spinorConnectionChart a
  let Γ : TangentSpace I x →L[ℝ] (S →L[ℝ] S) :=
    (ContinuousLinearMap.restrictScalarsL ℂ S S ℝ ℝ).comp (s.spinConnectionCoefficient a x)
  let A : S →ₗ[ℝ] (TangentSpace I x →L[ℝ] s.spinorCore.Fiber x) :=
    { toFun := fun w => (e.symmL ℝ x).comp ((ContinuousLinearMap.apply ℝ S w).comp Γ)
      map_add' := by intro w z; ext v; simp
      map_smul' := by intro r w; ext v; simp }
  exact (LinearMap.toContinuousLinearMap A).comp (e.continuousLinearMapAt ℝ x)

/-- The added one-form has the literal original coordinate expression. -/
theorem spinConnectionOneForm_apply (a x : M) (w : s.spinorCore.Fiber x)
    (v : TangentSpace I x) :
    s.spinConnectionOneForm a x w v = (s.spinorConnectionChart a).symmL ℝ x
      (s.spinConnectionCoefficient a x v
        ((s.spinorConnectionChart a).continuousLinearMapAt ℝ x w)) := rfl

/-- The local derivative uses the same section chart and its original lifted coefficient. -/
@[expose] def spinConnectionInChart (a : M) (ψ : ∀ x, s.spinorCore.Fiber x) (x : M) :
    TangentSpace I x →L[ℝ] s.spinorCore.Fiber x :=
  frameCovariantDerivative I (Module.finBasis ℝ S) (s.spinorConnectionChart a) ψ x +
    s.spinConnectionOneForm a x (ψ x)

/-- The actual local operator satisfies the covariant-derivative axioms on its chart. -/
theorem isCovariantDerivativeOn_spinConnectionInChart (a : M) :
    IsCovariantDerivativeOn S (s.spinConnectionInChart a)
      (s.smoothFrameLiftCover.cover a) :=
  (isCovariantDerivativeOn_frameCovariantDerivative (I := I)
    (Module.finBasis ℝ S) (e := s.spinorConnectionChart a)).add_one_form
      (s.spinConnectionOneForm a)

/-- Differentiating the original chart coordinates and adding the original
coefficient gives the exact local derivative on a differentiable section. -/
theorem spinConnectionInChart_apply (a x : M)
    (hx : x ∈ s.smoothFrameLiftCover.cover a) (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, S))
      (fun y => Bundle.TotalSpace.mk' S y (ψ y)) x) (v : TangentSpace I x) :
    s.spinConnectionInChart a ψ x v = (s.spinorConnectionChart a).symmL ℝ x
      (mvfderiv I (fun y => (s.spinorConnectionChart a).continuousLinearMapAt ℝ y (ψ y)) x v +
        s.smoothFrameLiftCover.spinConnectionLocal a x hx v
          ((s.spinorConnectionChart a).continuousLinearMapAt ℝ x (ψ x))) := by
  rw [spinConnectionInChart, add_apply,
    frameCovariantDerivative_eq_symmL_comp_mvfderiv (Module.finBasis ℝ S)
      (s.spinorConnectionChart a) hx hψ,
    ContinuousLinearMap.comp_apply, s.spinConnectionOneForm_apply,
    s.spinConnectionCoefficient_on a x hx, map_add]

/-- The selected actual chart change is the original principal representation,
restricted only in its scalar field. -/
theorem spinorConnectionChart_coordChangeL (a b : M)
    (z : ↥(s.smoothFrameLiftCover.cover a ⊓ s.smoothFrameLiftCover.cover b)) :
    ((s.spinorConnectionChart a).coordChangeL ℝ (s.spinorConnectionChart b) z.val :
      S →L[ℝ] S) =
    (spinLinearRepresentation
      (s.smoothFrameLiftCover.frameSpinTransition a b z)).restrictScalars ℝ :=
  cechRepresentationSectionTransition_eq_coordChangeL_real s.cover s.spinTransitions
    s.spinCocycle s.isCover spinLinearRepresentation s.smoothFrameLiftCover.cover
    s.smoothFrameLiftCover.localSection s.smoothFrameLiftCover.localSection_proj a b z

/-- Every original fibre vector obeys the actual represented chart transition. -/
theorem spinorConnectionChart_transition (a b : M)
    (z : ↥(s.smoothFrameLiftCover.cover a ⊓ s.smoothFrameLiftCover.cover b))
    (w : s.spinorCore.Fiber z.val) :
    (s.spinorConnectionChart b).continuousLinearMapAt ℝ z.val w =
      spinLinearRepresentation (s.smoothFrameLiftCover.frameSpinTransition a b z)
        ((s.spinorConnectionChart a).continuousLinearMapAt ℝ z.val w) := by
  have h := congrArg (fun L : S →L[ℝ] S =>
    L ((s.spinorConnectionChart a).continuousLinearMapAt ℝ z.val w))
    (s.spinorConnectionChart_coordChangeL a b z)
  have hc : (s.spinorConnectionChart a).coordChangeL ℝ (s.spinorConnectionChart b) z.val
      ((s.spinorConnectionChart a).continuousLinearMapAt ℝ z.val w) =
      (s.spinorConnectionChart b).continuousLinearMapAt ℝ z.val w := by
    rw [Bundle.Trivialization.coordChangeL_apply _ _ ⟨z.property.1, z.property.2⟩,
      ← Bundle.Trivialization.symmL_apply (R := ℝ) _ z.property.1,
      Bundle.Trivialization.symmL_continuousLinearMapAt _ z.property.1,
      Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ)
        (s.spinorConnectionChart b) z.property.2]
  exact hc.symm.trans h

/-- The same represented transition respects the original inverse fibre coordinates. -/
theorem spinorConnectionChart_symm_transition (a b : M)
    (z : ↥(s.smoothFrameLiftCover.cover a ⊓ s.smoothFrameLiftCover.cover b)) (w : S) :
    (s.spinorConnectionChart b).symmL ℝ z.val
      (spinLinearRepresentation (s.smoothFrameLiftCover.frameSpinTransition a b z) w) =
    (s.spinorConnectionChart a).symmL ℝ z.val w := by
  have h := s.spinorConnectionChart_transition a b z ((s.spinorConnectionChart a).symmL ℝ z.val w)
  rw [Bundle.Trivialization.continuousLinearMapAt_symmL _ z.property.1] at h
  exact (congrArg ((s.spinorConnectionChart b).symmL ℝ z.val) h.symm).trans
    ((s.spinorConnectionChart b).symmL_continuousLinearMapAt z.property.2 _)

end Smoothability.TangentSpinLift
