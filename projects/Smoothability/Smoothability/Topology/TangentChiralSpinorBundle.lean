/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorBundle
public import Smoothability.LinearAlgebra.PositiveSpinChiralAction

/-! # Actual continuous chiral tangent spinor bundles

The actual chirality eigenspaces carry the same original tangent Spin cocycle.
The two chiral quaternionic symmetries descend through its genuine transitions,
with exact chart, principal evaluation, and fibre-square equations.
-/

public section
noncomputable section
open Bundle TopologicalSpace
open scoped Bundle Manifold ContDiff Matrix
namespace Smoothability.TangentSpinLift

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H} {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open PositiveCliffordQuaternionic
local notation "E(" r ")" => Module.End.eigenspace (Matrix.toLin' chirality) r

/-- The original cocycle represented on the actual chirality eigenspace. -/
@[expose] def chiralSpinorCore (s : TangentSpinLift I M) (r : ℂ) :
    VectorBundleCore ℂ M E(r) s.Index :=
  cechRepresentationVectorBundleCore s.cover s.spinTransitions s.spinCocycle s.isCover
    (spinEigenspaceRepresentation r)

/-- The chiral core uses the same actual cover as the full original Spin lift. -/
theorem chiralSpinorCore_baseSet (s : TangentSpinLift I M) (r : ℂ) (i : s.Index) :
    (s.chiralSpinorCore r).baseSet i = s.cover i := rfl

/-- Chiral transitions are the literal restrictions of the original Spin action. -/
theorem chiralSpinorCore_coordChange (s : TangentSpinLift I M) (r : ℂ)
    (i j : s.Index) (x : M) (hi : x ∈ s.cover i) (hj : x ∈ s.cover j) (ψ : E(r)) :
    (s.chiralSpinorCore r).coordChange i j x ψ =
      spinEigenspaceRepresentation r
        (cechTransitionAt s.cover s.spinTransitions i j x hi hj) ψ := by
  rw [chiralSpinorCore, cechRepresentationVectorBundleCore_coordChange_apply]

/-- Each actual positive chiral fibre has complex rank two. -/
theorem positiveSpinorFiber_finrank (s : TangentSpinLift I M) (x : M) :
    Module.finrank ℂ ((s.chiralSpinorCore 1).Fiber x) = 2 := finrank_positive_chirality

/-- Each actual negative chiral fibre has complex rank two. -/
theorem negativeSpinorFiber_finrank (s : TangentSpinLift I M) (x : M) :
    Module.finrank ℂ ((s.chiralSpinorCore (-1)).Fiber x) = 2 := finrank_negative_chirality

/-- The actual positive quaternionic symmetry descends to the glued original bundle. -/
@[expose] def positiveSpinorQuaternionic (s : TangentSpinLift I M) :
    C((s.chiralSpinorCore 1).TotalSpace, (s.chiralSpinorCore 1).TotalSpace) :=
  fiberBundleCoreMap (s.chiralSpinorCore 1).toFiberBundleCore
    (s.chiralSpinorCore 1).toFiberBundleCore rfl rfl
    ⟨positiveChiralQuaternionic, continuous_positiveChiralQuaternionic⟩ (by
      intro i j x _ _ ψ
      exact (positiveChiralQuaternionic_spin
        (cechExtendedTransition s.cover s.spinTransitions i j x) ψ).symm)

/-- The actual negative quaternionic symmetry descends through the same original cocycle. -/
@[expose] def negativeSpinorQuaternionic (s : TangentSpinLift I M) :
    C((s.chiralSpinorCore (-1)).TotalSpace, (s.chiralSpinorCore (-1)).TotalSpace) :=
  fiberBundleCoreMap (s.chiralSpinorCore (-1)).toFiberBundleCore
    (s.chiralSpinorCore (-1)).toFiberBundleCore rfl rfl
    ⟨negativeChiralQuaternionic, continuous_negativeChiralQuaternionic⟩ (by
      intro i j x _ _ ψ
      exact (negativeChiralQuaternionic_spin
        (cechExtendedTransition s.cover s.spinTransitions i j x) ψ).symm)

/-- Positive quaternionic symmetry retains the original base point. -/
theorem positiveSpinorQuaternionic_proj (s : TangentSpinLift I M)
    (p : (s.chiralSpinorCore 1).TotalSpace) :
    (s.positiveSpinorQuaternionic p).proj = p.proj := rfl

/-- Negative quaternionic symmetry retains the same original base point. -/
theorem negativeSpinorQuaternionic_proj (s : TangentSpinLift I M)
    (p : (s.chiralSpinorCore (-1)).TotalSpace) :
    (s.negativeSpinorQuaternionic p).proj = p.proj := rfl

/-- Positive quaternionic symmetry is semilinear on every original chiral fibre. -/
@[expose] def positiveSpinorQuaternionicFiber (s : TangentSpinLift I M) (x : M) :
    (s.chiralSpinorCore 1).Fiber x →ₛₗ[starRingEnd ℂ] (s.chiralSpinorCore 1).Fiber x :=
  positiveChiralQuaternionic

/-- Negative quaternionic symmetry is semilinear on every original negative fibre. -/
@[expose] def negativeSpinorQuaternionicFiber (s : TangentSpinLift I M) (x : M) :
    (s.chiralSpinorCore (-1)).Fiber x →ₛₗ[starRingEnd ℂ] (s.chiralSpinorCore (-1)).Fiber x :=
  negativeChiralQuaternionic

/-- The actual positive fibre symmetry is the restriction of the total-space map. -/
theorem positiveSpinorQuaternionicFiber_totalSpace (s : TangentSpinLift I M) (x : M)
    (ψ : (s.chiralSpinorCore 1).Fiber x) :
    s.positiveSpinorQuaternionic ⟨x, ψ⟩ = ⟨x, s.positiveSpinorQuaternionicFiber x ψ⟩ := rfl

/-- The actual negative fibre symmetry is the restriction of the total-space map. -/
theorem negativeSpinorQuaternionicFiber_totalSpace (s : TangentSpinLift I M) (x : M)
    (ψ : (s.chiralSpinorCore (-1)).Fiber x) :
    s.negativeSpinorQuaternionic ⟨x, ψ⟩ = ⟨x, s.negativeSpinorQuaternionicFiber x ψ⟩ := rfl

/-- The positive fibre symmetry squares to minus the original identity. -/
theorem positiveSpinorQuaternionicFiber_sq (s : TangentSpinLift I M) (x : M)
    (ψ : (s.chiralSpinorCore 1).Fiber x) :
    s.positiveSpinorQuaternionicFiber x (s.positiveSpinorQuaternionicFiber x ψ) = -ψ :=
  positiveChiralQuaternionic_sq ψ

/-- The negative fibre symmetry squares to minus the original identity. -/
theorem negativeSpinorQuaternionicFiber_sq (s : TangentSpinLift I M) (x : M)
    (ψ : (s.chiralSpinorCore (-1)).Fiber x) :
    s.negativeSpinorQuaternionicFiber x (s.negativeSpinorQuaternionicFiber x ψ) = -ψ :=
  negativeChiralQuaternionic_sq ψ

/-- The positive square is fibrewise minus identity in the genuine glued topology. -/
theorem positiveSpinorQuaternionic_sq (s : TangentSpinLift I M)
    (p : (s.chiralSpinorCore 1).TotalSpace) :
    s.positiveSpinorQuaternionic (s.positiveSpinorQuaternionic p) = ⟨p.proj, -p.2⟩ := by
  exact congrArg (fun ψ : E(1) => (⟨p.proj, ψ⟩ : (s.chiralSpinorCore 1).TotalSpace))
    (positiveChiralQuaternionic_sq (id (α := E(1)) p.2))

/-- The negative square is fibrewise minus identity on the original negative bundle. -/
theorem negativeSpinorQuaternionic_sq (s : TangentSpinLift I M)
    (p : (s.chiralSpinorCore (-1)).TotalSpace) :
    s.negativeSpinorQuaternionic (s.negativeSpinorQuaternionic p) = ⟨p.proj, -p.2⟩ := by
  exact congrArg (fun ψ : E(-1) => (⟨p.proj, ψ⟩ : (s.chiralSpinorCore (-1)).TotalSpace))
    (negativeChiralQuaternionic_sq (id (α := E(-1)) p.2))

/-- The same positive quaternionic symmetry is visible in every actual local chart. -/
theorem positiveSpinorQuaternionic_localTriv (s : TangentSpinLift I M) (i : s.Index)
    (p : (s.chiralSpinorCore 1).TotalSpace) (hi : p.proj ∈ s.cover i) :
    (s.chiralSpinorCore 1).localTriv i (s.positiveSpinorQuaternionic p) =
      (p.proj, positiveChiralQuaternionic ((s.chiralSpinorCore 1).localTriv i p).2) :=
  fiberBundleCoreMap_localTriv _ _ rfl rfl _ _ i p hi

/-- The same negative quaternionic symmetry is visible in every original chart. -/
theorem negativeSpinorQuaternionic_localTriv (s : TangentSpinLift I M) (i : s.Index)
    (p : (s.chiralSpinorCore (-1)).TotalSpace) (hi : p.proj ∈ s.cover i) :
    (s.chiralSpinorCore (-1)).localTriv i (s.negativeSpinorQuaternionic p) =
      (p.proj, negativeChiralQuaternionic ((s.chiralSpinorCore (-1)).localTriv i p).2) :=
  fiberBundleCoreMap_localTriv _ _ rfl rfl _ _ i p hi

/-- Original principal evaluation on every actual chirality eigenspace. -/
@[expose] def chiralSpinorEvaluation (s : TangentSpinLift I M) (r : ℂ) :
    C(s.TotalSpace × E(r), (s.chiralSpinorCore r).TotalSpace) :=
  cechRepresentationEvaluation s.cover s.spinTransitions s.spinCocycle s.isCover
    (spinEigenspaceRepresentation r)

/-- Actual chiral association retains the original principal right action. -/
theorem chiralSpinorEvaluation_rightTranslation (s : TangentSpinLift I M) (r : ℂ)
    (a : spinGroup (TauCeti.realCliffordForm 4 0)) (p : s.TotalSpace) (ψ : E(r)) :
    s.chiralSpinorEvaluation r (s.rightTranslation a p, ψ) =
      s.chiralSpinorEvaluation r (p, spinEigenspaceRepresentation r a ψ) :=
  cechRepresentationEvaluation_rightTranslation s.cover s.spinTransitions s.spinCocycle
    s.isCover (spinEigenspaceRepresentation r) a p ψ

/-- Every original chart gives the actual represented principal coordinate. -/
theorem chiralSpinorEvaluation_localTriv (s : TangentSpinLift I M) (r : ℂ) (i : s.Index)
    (p : s.TotalSpace) (hi : p.proj ∈ s.cover i) (ψ : E(r)) :
    (s.chiralSpinorCore r).localTriv i (s.chiralSpinorEvaluation r (p, ψ)) =
      (p.proj, spinEigenspaceRepresentation r (s.bundleCore.localTriv i p).2 ψ) :=
  cechRepresentationEvaluation_localTriv s.cover s.spinTransitions s.spinCocycle s.isCover
    (spinEigenspaceRepresentation r) i p hi ψ

/-- Chiral principal evaluation preserves the original base point. -/
theorem chiralSpinorEvaluation_proj (s : TangentSpinLift I M) (r : ℂ)
    (p : s.TotalSpace) (ψ : E(r)) :
    (s.chiralSpinorEvaluation r (p, ψ)).proj = p.proj := rfl

/-- Positive quaternionic descent agrees with actual principal association. -/
theorem positiveSpinorQuaternionic_evaluation (s : TangentSpinLift I M)
    (p : s.TotalSpace) (ψ : E(1)) :
    s.positiveSpinorQuaternionic (s.chiralSpinorEvaluation 1 (p, ψ)) =
      s.chiralSpinorEvaluation 1 (p, positiveChiralQuaternionic ψ) := by
  exact congrArg (fun φ : E(1) => (⟨p.proj, φ⟩ : (s.chiralSpinorCore 1).TotalSpace))
    (positiveChiralQuaternionic_spin
      (id (α := spinGroup (TauCeti.realCliffordForm 4 0)) p.2) ψ)

/-- Negative quaternionic descent agrees with the same original principal association. -/
theorem negativeSpinorQuaternionic_evaluation (s : TangentSpinLift I M)
    (p : s.TotalSpace) (ψ : E(-1)) :
    s.negativeSpinorQuaternionic (s.chiralSpinorEvaluation (-1) (p, ψ)) =
      s.chiralSpinorEvaluation (-1) (p, negativeChiralQuaternionic ψ) := by
  exact congrArg (fun φ : E(-1) => (⟨p.proj, φ⟩ : (s.chiralSpinorCore (-1)).TotalSpace))
    (negativeChiralQuaternionic_spin
      (id (α := spinGroup (TauCeti.realCliffordForm 4 0)) p.2) ψ)

end Smoothability.TangentSpinLift
