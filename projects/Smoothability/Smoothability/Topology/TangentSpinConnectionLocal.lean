/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentFrameConnectionSmooth
public import Smoothability.Topology.SpinConnectionTangentLift
public import Smoothability.LinearAlgebra.SpinDifferentialChirality
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Local spinor coefficients of the original metric connection

The literal composite uses the original skew coefficient, the inverse actual
Spin projection differential, and the actual original representation differential.
A global connection still requires the represented overlap gauge identity.
-/

public section
noncomputable section
open scoped Manifold ContDiff Matrix.Norms.Operator
open TauCeti TauCeti.CliffordAlgebra

namespace Smoothability.TangentSpinLift.SmoothFrameLiftCover

open PositiveCliffordQuaternionic
attribute [local instance] Matrix.linftyOpTopologicalSpace
attribute [local instance] LieGroup.minSmoothnessThree
attribute [local instance 100] LieRing.ofAssociativeRing

local notation "S" => Fin 4 → ℂ

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

/-- The actual lifted local coefficient, real-linear in the original tangent
and complex-linear on the original spinor model. -/
@[expose] def spinConnectionLocal (a x : M) (hx : x ∈ c.cover a) :
    TangentSpace I x →L[ℝ] (S →L[ℂ] S) :=
  spinLinearRepresentationDifferential.comp
    (spinConnectionTangentLift.comp (c.frameConnectionSkew a x hx))

/-- No rescaling or replacement enters the original coefficient formula. -/
theorem spinConnectionLocal_apply (a x : M) (hx : x ∈ c.cover a)
    (v : TangentSpace I x) :
    c.spinConnectionLocal a x hx v =
      spinLinearRepresentationDifferential
        (spinConnectionTangentLift (c.frameConnectionSkew a x hx v)) := rfl

/-- Every original local coefficient commutes with the original quaternionic map. -/
theorem spinConnectionLocal_quaternionic (a x : M) (hx : x ∈ c.cover a)
    (v : TangentSpace I x) (ψ : S) :
    c.spinConnectionLocal a x hx v (quaternionic ψ) =
      quaternionic (c.spinConnectionLocal a x hx v ψ) :=
  spinLinearRepresentationDifferential_quaternionic _ ψ

/-- The original chiral subspaces are preserved by the actual local coefficient. -/
theorem spinConnectionLocal_mem_chirality_eigenspace (a x : M)
    (hx : x ∈ c.cover a) (v : TangentSpace I x) (r : ℂ) (ψ : S)
    (hψ : ψ ∈ Module.End.eigenspace (Matrix.toLin' chirality) r) :
    c.spinConnectionLocal a x hx v ψ ∈
      Module.End.eigenspace (Matrix.toLin' chirality) r :=
  spinLinearRepresentationDifferential_mem_chirality_eigenspace _ r ψ hψ

/-- In each actual original frame direction, these same local operators are
smooth on the original open domain. The finite-dimensional retraction used in
the proof is not part of the coefficient definition. -/
theorem contMDiff_spinConnectionLocal_frameColumn (a : M) (k : Fin 4) :
    ContMDiff I 𝓘(ℝ, S →L[ℂ] S) ∞ (fun x : c.cover a =>
      c.spinConnectionLocal a x.val x.property (c.frameColumn a k x.val)) := by
  let p := (LieAlgebra.Orthogonal.so (Fin 4) ℝ).toSubmodule
  let T := spinLinearRepresentationDifferential.comp spinConnectionTangentLift
  let E : (Fin 4 → Fin 4 → ℝ) →L[ℝ] (S →L[ℂ] S) :=
    LinearMap.toContinuousLinearMap (T.toLinearMap.comp p.subtype.leftInverse)
  have hm : ContMDiff I 𝓘(ℝ, Fin 4 → Fin 4 → ℝ) ∞ (fun x : c.cover a =>
      (fun i j => c.frameConnectionMatrix a x.val (c.frameColumn a k x.val) i j)) := by
    apply contMDiff_pi_module_iff.mpr
    intro i
    apply contMDiff_pi_module_iff.mpr
    intro j
    exact (c.contMDiffOn_frameConnectionMatrix_entry a k i j).comp_contMDiff
      contMDiff_subtype_val (fun x => x.property)
  apply (E.contMDiff.comp hm).congr
  intro x
  change T (c.frameConnectionSkew a x.val x.property (c.frameColumn a k x.val)) =
    T (p.subtype.leftInverse
      (p.subtype (c.frameConnectionSkew a x.val x.property (c.frameColumn a k x.val))))
  exact congrArg T (LinearMap.leftInverse_apply_of_inj p.ker_subtype _).symm

end Smoothability.TangentSpinLift.SmoothFrameLiftCover
