/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSymbolFiber
public import Smoothability.Topology.SmoothIntrinsicFrameCoordinates
public import Smoothability.Topology.RepresentedSectionTrivialization

/-! # The original tangent symbol in actual principal-section charts

Original principal evaluation reconstructs the spinor in the section chart.
The fibre evaluation law then gives the exact symbol in that same section's
intrinsic tangent frame. Base transport is explicit; no smoothness is claimed.
-/

public section
noncomputable section
open Bundle TauCeti TopologicalSpace
open scoped Bundle Manifold ContDiff Matrix

namespace Smoothability.TangentSpinLift

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ

/-- The original evaluation law transported only along the principal point's
proved base equality. The spinor model is literally constant across fibres. -/
theorem tangentSymbolFiber_evaluation_at (s : TangentSpinLift I M)
    (p : s.TotalSpace) (x : M) (hp : p.proj = x)
    (v : TangentSpace I x) (ψ : S) :
    (⟨x, s.tangentSymbolFiber x v
      (id (α := S) (s.spinorEvaluation (p, ψ)).2)⟩ : s.spinorCore.TotalSpace) =
      s.spinorEvaluation (p, symbol ((s.projectedFrameAt p x hp).symm v) *ᵥ ψ) := by
  subst x
  exact s.tangentSymbolFiber_evaluation p v ψ

/-- In any actual principal-section chart, the same original tangent symbol
acts by the model symbol of the vector's coordinates in that projected frame. -/
theorem tangentSymbolFiber_sectionChart (s : TangentSpinLift I M)
    (U : Opens M) (σ : C(U, s.TotalSpace)) (hσ : ∀ x : U, (σ x).proj = x.val)
    (x : U) (v : TangentSpace I x.val) (ψ : s.spinorCore.Fiber x.val) :
    let e := cechRepresentationTrivializationOfSection s.cover s.spinTransitions
      s.spinCocycle s.isCover spinLinearRepresentation U σ hσ
    e (⟨x.val, s.tangentSymbolFiber x.val v ψ⟩ : s.spinorCore.TotalSpace) =
      (x.val, symbol ((s.projectedFrameAt (σ x) x.val (hσ x)).symm v) *ᵥ
        (e (⟨x.val, ψ⟩ : s.spinorCore.TotalSpace)).2) := by
  let e := cechRepresentationTrivializationOfSection s.cover s.spinTransitions
    s.spinCocycle s.isCover spinLinearRepresentation U σ hσ
  change e (⟨x.val, s.tangentSymbolFiber x.val v ψ⟩ : s.spinorCore.TotalSpace) =
    (x.val, symbol ((s.projectedFrameAt (σ x) x.val (hσ x)).symm v) *ᵥ
      (e (⟨x.val, ψ⟩ : s.spinorCore.TotalSpace)).2)
  let ξ : S := (e (⟨x.val, ψ⟩ : s.spinorCore.TotalSpace)).2
  have hrep : s.spinorEvaluation (σ x, ξ) =
      (⟨x.val, ψ⟩ : s.spinorCore.TotalSpace) := by
    change cechRepresentationEvaluation s.cover s.spinTransitions s.spinCocycle
      s.isCover spinLinearRepresentation (σ x, ξ) = _
    rw [← cechRepresentationTrivializationOfSection_symm_apply s.cover
      s.spinTransitions s.spinCocycle s.isCover spinLinearRepresentation U σ hσ x ξ]
    change e.toOpenPartialHomeomorph.symm
      (x.val, (e (⟨x.val, ψ⟩ : s.spinorCore.TotalSpace)).2) = _
    rw [e.mk_proj_snd' (x := (⟨x.val, ψ⟩ : s.spinorCore.TotalSpace)) x.property]
    exact e.symm_apply_apply (e.mem_source.mpr x.property)
  have hξ : id (α := S) (s.spinorEvaluation (σ x, ξ)).2 = id (α := S) ψ :=
    congrArg (fun q : s.spinorCore.TotalSpace => id (α := S) q.2) hrep
  have hact : (⟨x.val, s.tangentSymbolFiber x.val v ψ⟩ : s.spinorCore.TotalSpace) =
      s.spinorEvaluation (σ x,
        symbol ((s.projectedFrameAt (σ x) x.val (hσ x)).symm v) *ᵥ ξ) := by
    exact (congrArg (fun φ : S =>
      (⟨x.val, s.tangentSymbolFiber x.val v φ⟩ : s.spinorCore.TotalSpace)) hξ).symm.trans
        (s.tangentSymbolFiber_evaluation_at (σ x) x.val (hσ x) v ξ)
  calc
    e (⟨x.val, s.tangentSymbolFiber x.val v ψ⟩ : s.spinorCore.TotalSpace) =
        e (s.spinorEvaluation (σ x,
          symbol ((s.projectedFrameAt (σ x) x.val (hσ x)).symm v) *ᵥ ξ)) :=
      congrArg e hact
    _ = (x.val, symbol ((s.projectedFrameAt (σ x) x.val (hσ x)).symm v) *ᵥ
        (e (⟨x.val, ψ⟩ : s.spinorCore.TotalSpace)).2) :=
      cechRepresentationTrivializationOfSection_evaluation s.cover s.spinTransitions
        s.spinCocycle s.isCover spinLinearRepresentation U σ hσ x _

end Smoothability.TangentSpinLift
