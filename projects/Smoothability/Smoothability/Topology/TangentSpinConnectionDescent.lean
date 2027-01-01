/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinConnectionChart
public import Smoothability.Topology.SpinorOperatorDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent

/-! # Descent of the original local spinor connection -/

public section
noncomputable section
open Bundle TauCeti TauCeti.Manifold
open scoped Manifold ContDiff Topology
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
local instance (a : M) : MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold spinorConnectionChart
  infer_instance

private theorem mdifferentiableAt_spinorConnectionCoordinates (a x : M)
    (hx : x ∈ s.smoothFrameLiftCover.cover a) (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, S))
      (fun y => Bundle.TotalSpace.mk' S y (ψ y)) x) :
    MDifferentiableAt I 𝓘(ℝ, S)
      (fun y => (s.spinorConnectionChart a).continuousLinearMapAt ℝ y (ψ y)) x := by
  let e := s.spinorConnectionChart a
  apply ((e.mdifferentiableAt_section_iff I ψ hx).mp hψ).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  exact Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e hy (ψ y)

private theorem spinor_coordinates_transition_derivative (a b : M)
    (z : ↥(s.smoothFrameLiftCover.cover a ⊓ s.smoothFrameLiftCover.cover b))
    (u : TangentSpace I z) (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, S))
      (fun y => Bundle.TotalSpace.mk' S y (ψ y)) z.val) :
    let v := mfderiv I I
      (Subtype.val : ↥(s.smoothFrameLiftCover.cover a ⊓ s.smoothFrameLiftCover.cover b) → M) z u
    let T := fun w : ↥(s.smoothFrameLiftCover.cover a ⊓ s.smoothFrameLiftCover.cover b) =>
      spinLinearRepresentation (s.smoothFrameLiftCover.frameSpinTransition a b w)
    let qa := fun y => (s.spinorConnectionChart a).continuousLinearMapAt ℝ y (ψ y)
    let qb := fun y => (s.spinorConnectionChart b).continuousLinearMapAt ℝ y (ψ y)
    mvfderiv I qb z.val v = (mvfderiv I T z u) (qa z.val) +
      T z (mvfderiv I qa z.val v) := by
  let W := s.smoothFrameLiftCover.cover a ⊓ s.smoothFrameLiftCover.cover b
  let T := fun w : W => spinLinearRepresentation
    (s.smoothFrameLiftCover.frameSpinTransition a b w)
  let qa := fun y => (s.spinorConnectionChart a).continuousLinearMapAt ℝ y (ψ y)
  let qb := fun y => (s.spinorConnectionChart b).continuousLinearMapAt ℝ y (ψ y)
  have hsub : MDifferentiableAt I I (Subtype.val : W → M) z :=
    (contMDiff_subtype_val (I := I) (n := ∞)).mdifferentiableAt (by simp)
  have ha := s.mdifferentiableAt_spinorConnectionCoordinates a z.val z.property.1 ψ hψ
  have hb := s.mdifferentiableAt_spinorConnectionCoordinates b z.val z.property.2 ψ hψ
  have hT : MDifferentiableAt I 𝓘(ℝ, S →L[ℂ] S) T z :=
    (s.smoothFrameLiftCover.contMDiff_spinorTransition a b).mdifferentiableAt (by simp)
  have heq : (qb ∘ (Subtype.val : W → M)) = (fun w : W => T w (qa w.val)) :=
    funext fun w => s.spinorConnectionChart_transition a b w (ψ w.val)
  have hd := congrArg (fun f : W → S => mvfderiv I f z u) heq
  have hp := mvfderiv_spinor_operator_apply hT (ha.comp z hsub) u
  have hda := mvfderiv_comp_apply z ha hsub u
  have hdb := mvfderiv_comp_apply z hb hsub u
  exact (hdb.symm.trans (hd.trans hp)).trans
    (congrArg (fun w : S => (mvfderiv I T z u) (qa z.val) + T z w) hda)

private theorem spinConnectionInChart_overlap_apply (a b : M)
    (z : ↥(s.smoothFrameLiftCover.cover a ⊓ s.smoothFrameLiftCover.cover b))
    (u : TangentSpace I z) (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, S))
      (fun y => Bundle.TotalSpace.mk' S y (ψ y)) z.val) :
    let v := mfderiv I I
      (Subtype.val : ↥(s.smoothFrameLiftCover.cover a ⊓ s.smoothFrameLiftCover.cover b) → M) z u
    s.spinConnectionInChart b ψ z.val v = s.spinConnectionInChart a ψ z.val v := by
  let W := s.smoothFrameLiftCover.cover a ⊓ s.smoothFrameLiftCover.cover b
  let v := mfderiv I I (Subtype.val : W → M) z u
  let T := fun w : W => spinLinearRepresentation
    (s.smoothFrameLiftCover.frameSpinTransition a b w)
  let qa := fun y => (s.spinorConnectionChart a).continuousLinearMapAt ℝ y (ψ y)
  let qb := fun y => (s.spinorConnectionChart b).continuousLinearMapAt ℝ y (ψ y)
  let Γa := s.smoothFrameLiftCover.spinConnectionLocal a z.val z.property.1 v
  let Γb := s.smoothFrameLiftCover.spinConnectionLocal b z.val z.property.2 v
  have hd := s.spinor_coordinates_transition_derivative a b z u ψ hψ
  have hq := s.spinorConnectionChart_transition a b z (ψ z.val)
  change qb z.val = T z (qa z.val) at hq
  change mvfderiv I qb z.val v = (mvfderiv I T z u) (qa z.val) +
    T z (mvfderiv I qa z.val v) at hd
  have hg := congrArg (fun L : S →L[ℂ] S => L (qa z.val))
    (s.smoothFrameLiftCover.spinConnectionLocal_gauge a b z u)
  change (mvfderiv I T z u) (qa z.val) + Γb (T z (qa z.val)) =
    T z (Γa (qa z.val)) at hg
  have hsum : mvfderiv I qb z.val v + Γb (qb z.val) =
      T z (mvfderiv I qa z.val v + Γa (qa z.val)) := by
    rw [hd, hq, map_add]
    calc
      ((mvfderiv I T z u) (qa z.val) + T z (mvfderiv I qa z.val v)) +
          Γb (T z (qa z.val)) =
        T z (mvfderiv I qa z.val v) +
          ((mvfderiv I T z u) (qa z.val) + Γb (T z (qa z.val))) := by abel
      _ = T z (mvfderiv I qa z.val v) + T z (Γa (qa z.val)) :=
        congrArg (fun w : S => T z (mvfderiv I qa z.val v) + w) hg
  exact (s.spinConnectionInChart_apply b z.val z.property.2 ψ hψ v).trans
    ((congrArg ((s.spinorConnectionChart b).symmL ℝ z.val) hsum).trans
      ((s.spinorConnectionChart_symm_transition a b z _).trans
        (s.spinConnectionInChart_apply a z.val z.property.1 ψ hψ v).symm))

/-- The actual local operators agree on differentiable original sections.
The comparison is in the original fibre and every original base tangent direction. -/
theorem spinConnectionInChart_eq_on_overlap (a b x : M)
    (ha : x ∈ s.smoothFrameLiftCover.cover a) (hb : x ∈ s.smoothFrameLiftCover.cover b)
    (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, S))
      (fun y => Bundle.TotalSpace.mk' S y (ψ y)) x) :
    s.spinConnectionInChart a ψ x = s.spinConnectionInChart b ψ x := by
  ext v
  let W := s.smoothFrameLiftCover.cover a ⊓ s.smoothFrameLiftCover.cover b
  let z : W := ⟨x, ha, hb⟩
  let u := (tangentSpaceOpenEquiv (I := I) z).symm v
  have hv : mfderiv I I (Subtype.val : W → M) z u = v := by
    rw [mfderiv_subtype_val]
    exact (tangentSpaceOpenEquiv (I := I) z).apply_symm_apply v
  have h := s.spinConnectionInChart_overlap_apply a b z u ψ hψ
  change s.spinConnectionInChart b ψ x (mfderiv I I (Subtype.val : W → M) z u) =
    s.spinConnectionInChart a ψ x (mfderiv I I (Subtype.val : W → M) z u) at h
  rw [hv] at h
  exact h.symm

/-- The original local spinor derivatives define a covariant derivative on the
original bundle. Fixed-chart compatibility is proved separately below. -/
@[expose] def spinConnection : CovariantDerivative I S s.spinorCore.Fiber where
  toFun ψ x := s.spinConnectionInChart x ψ x
  isCovariantDerivativeOnUniv :=
    { add := by
        intro ψ φ x hψ hφ _
        exact (s.isCovariantDerivativeOn_spinConnectionInChart x).add hψ hφ
          (s.smoothFrameLiftCover.mem_cover x)
      leibniz := by
        intro ψ g x hψ hg _
        exact (s.isCovariantDerivativeOn_spinConnectionInChart x).leibniz hψ hg
          (s.smoothFrameLiftCover.mem_cover x) }

/-- On each actual chart the global operator is the original local derivative,
for every section differentiable at the point in its original total-space topology. -/
theorem spinConnection_eq_inChart (a x : M)
    (hx : x ∈ s.smoothFrameLiftCover.cover a) (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, S))
      (fun y => Bundle.TotalSpace.mk' S y (ψ y)) x) :
    s.spinConnection ψ x = s.spinConnectionInChart a ψ x :=
  s.spinConnectionInChart_eq_on_overlap x a x (s.smoothFrameLiftCover.mem_cover x) hx ψ hψ

end Smoothability.TangentSpinLift
