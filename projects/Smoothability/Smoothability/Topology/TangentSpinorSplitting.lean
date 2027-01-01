/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentChiralSpinorBundle
public import Smoothability.LinearAlgebra.PositiveSpinChiralSplitting

/-! # Original global chiral inclusion and projection maps

The canonical projections and inclusions intertwine the original tangent Spin
transitions. They therefore give continuous maps on the genuine glued total
spaces, with the original local charts, principal evaluation and quaternionic
symmetries. The fibre splitting is a complex linear equivalence.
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
local notation "S" => Fin 4 → ℂ
local notation "E(" r ")" => Module.End.eigenspace (Matrix.toLin' chirality) r

/-- The original eigenspace inclusion descends through the actual tangent Spin cocycle. -/
@[expose] def chiralSpinorInclusion (s : TangentSpinLift I M) (r : ℂ) :
    C((s.chiralSpinorCore r).TotalSpace, s.spinorCore.TotalSpace) :=
  fiberBundleCoreMap (s.chiralSpinorCore r).toFiberBundleCore s.spinorCore.toFiberBundleCore
    rfl rfl ⟨Subtype.val, continuous_subtype_val⟩ (by intros; rfl)

/-- The actual positive projection is continuous for the glued bundle topologies. -/
@[expose] def positiveSpinorProjection (s : TangentSpinLift I M) :
    C(s.spinorCore.TotalSpace, (s.chiralSpinorCore 1).TotalSpace) :=
  fiberBundleCoreMap s.spinorCore.toFiberBundleCore (s.chiralSpinorCore 1).toFiberBundleCore
    rfl rfl ⟨positiveChiralProjection, continuous_positiveChiralProjection⟩ (by
      intro i j x _ _ ψ
      exact (positiveChiralProjection_spin
        (cechExtendedTransition s.cover s.spinTransitions i j x) ψ).symm)

/-- The actual negative projection is continuous for the same original glued topology. -/
@[expose] def negativeSpinorProjection (s : TangentSpinLift I M) :
    C(s.spinorCore.TotalSpace, (s.chiralSpinorCore (-1)).TotalSpace) :=
  fiberBundleCoreMap s.spinorCore.toFiberBundleCore (s.chiralSpinorCore (-1)).toFiberBundleCore
    rfl rfl ⟨negativeChiralProjection, continuous_negativeChiralProjection⟩ (by
      intro i j x _ _ ψ
      exact (negativeChiralProjection_spin
        (cechExtendedTransition s.cover s.spinTransitions i j x) ψ).symm)

/-- The inclusion retains the actual base point. -/
theorem chiralSpinorInclusion_proj (s : TangentSpinLift I M) (r : ℂ)
    (p : (s.chiralSpinorCore r).TotalSpace) : (s.chiralSpinorInclusion r p).proj = p.proj := rfl

/-- The positive projection retains the actual base point. -/
theorem positiveSpinorProjection_proj (s : TangentSpinLift I M)
    (p : s.spinorCore.TotalSpace) : (s.positiveSpinorProjection p).proj = p.proj := rfl

/-- The negative projection retains the actual base point. -/
theorem negativeSpinorProjection_proj (s : TangentSpinLift I M)
    (p : s.spinorCore.TotalSpace) : (s.negativeSpinorProjection p).proj = p.proj := rfl

/-- Every original chart sees the literal eigenspace inclusion. -/
theorem chiralSpinorInclusion_localTriv (s : TangentSpinLift I M) (r : ℂ) (i : s.Index)
    (p : (s.chiralSpinorCore r).TotalSpace) (hi : p.proj ∈ s.cover i) :
    s.spinorCore.localTriv i (s.chiralSpinorInclusion r p) =
      (p.proj, (((s.chiralSpinorCore r).localTriv i p).2 : S)) :=
  fiberBundleCoreMap_localTriv (s.chiralSpinorCore r).toFiberBundleCore
    s.spinorCore.toFiberBundleCore rfl rfl _ _ i p hi

/-- Positive projection has its canonical formula in every original chart. -/
theorem positiveSpinorProjection_localTriv (s : TangentSpinLift I M) (i : s.Index)
    (p : s.spinorCore.TotalSpace) (hi : p.proj ∈ s.cover i) :
    (s.chiralSpinorCore 1).localTriv i (s.positiveSpinorProjection p) =
      (p.proj, positiveChiralProjection (s.spinorCore.localTriv i p).2) :=
  fiberBundleCoreMap_localTriv s.spinorCore.toFiberBundleCore
    (s.chiralSpinorCore 1).toFiberBundleCore rfl rfl _ _ i p hi

/-- Negative projection has its canonical formula in every original chart. -/
theorem negativeSpinorProjection_localTriv (s : TangentSpinLift I M) (i : s.Index)
    (p : s.spinorCore.TotalSpace) (hi : p.proj ∈ s.cover i) :
    (s.chiralSpinorCore (-1)).localTriv i (s.negativeSpinorProjection p) =
      (p.proj, negativeChiralProjection (s.spinorCore.localTriv i p).2) :=
  fiberBundleCoreMap_localTriv s.spinorCore.toFiberBundleCore
    (s.chiralSpinorCore (-1)).toFiberBundleCore rfl rfl _ _ i p hi

/-- Positive projection retracts the original positive bundle inclusion. -/
theorem positiveSpinorProjection_inclusion (s : TangentSpinLift I M)
    (p : (s.chiralSpinorCore 1).TotalSpace) :
    s.positiveSpinorProjection (s.chiralSpinorInclusion 1 p) = p := by
  exact congrArg (fun ψ : E(1) => (⟨p.proj, ψ⟩ : (s.chiralSpinorCore 1).TotalSpace))
    (positiveChiralProjection_self (id (α := E(1)) p.2))

/-- Negative projection retracts the original negative bundle inclusion. -/
theorem negativeSpinorProjection_inclusion (s : TangentSpinLift I M)
    (p : (s.chiralSpinorCore (-1)).TotalSpace) :
    s.negativeSpinorProjection (s.chiralSpinorInclusion (-1) p) = p := by
  exact congrArg (fun ψ : E(-1) => (⟨p.proj, ψ⟩ : (s.chiralSpinorCore (-1)).TotalSpace))
    (negativeChiralProjection_self (id (α := E(-1)) p.2))

/-- The opposite positive projection is the zero vector over the same original point. -/
theorem positiveSpinorProjection_negativeInclusion (s : TangentSpinLift I M)
    (p : (s.chiralSpinorCore (-1)).TotalSpace) :
    s.positiveSpinorProjection (s.chiralSpinorInclusion (-1) p) = ⟨p.proj, 0⟩ := by
  exact congrArg (fun ψ : E(1) => (⟨p.proj, ψ⟩ : (s.chiralSpinorCore 1).TotalSpace))
    (positiveChiralProjection_negative (id (α := E(-1)) p.2))

/-- The opposite negative projection is the original zero vector in that fibre. -/
theorem negativeSpinorProjection_positiveInclusion (s : TangentSpinLift I M)
    (p : (s.chiralSpinorCore 1).TotalSpace) :
    s.negativeSpinorProjection (s.chiralSpinorInclusion 1 p) = ⟨p.proj, 0⟩ := by
  exact congrArg (fun ψ : E(-1) => (⟨p.proj, ψ⟩ : (s.chiralSpinorCore (-1)).TotalSpace))
    (negativeChiralProjection_positive (id (α := E(1)) p.2))

/-- Actual complex linear splitting of each original spinor fibre. -/
@[expose] def spinorFiberSplitting (s : TangentSpinLift I M) (x : M) :
    s.spinorCore.Fiber x ≃ₗ[ℂ]
      (s.chiralSpinorCore 1).Fiber x × (s.chiralSpinorCore (-1)).Fiber x := chiralSplitting

/-- The fibre splitting reads exactly the two continuous total-space projections. -/
theorem spinorFiberSplitting_apply (s : TangentSpinLift I M) (x : M)
    (ψ : s.spinorCore.Fiber x) :
    s.spinorFiberSplitting x ψ =
      ((s.positiveSpinorProjection ⟨x, ψ⟩).2, (s.negativeSpinorProjection ⟨x, ψ⟩).2) :=
  chiralSplitting_apply ψ

/-- Reconstruction uses the two actual inclusions in the same original fibre. -/
theorem spinorFiberSplitting_symm_apply (s : TangentSpinLift I M) (x : M)
    (ψ : (s.chiralSpinorCore 1).Fiber x × (s.chiralSpinorCore (-1)).Fiber x) :
    (s.spinorFiberSplitting x).symm ψ =
      id (α := s.spinorCore.Fiber x) (s.chiralSpinorInclusion 1 ⟨x, ψ.1⟩).2 +
        id (α := s.spinorCore.Fiber x) (s.chiralSpinorInclusion (-1) ⟨x, ψ.2⟩).2 := rfl

/-- Positive quaternionic symmetry commutes with the actual global projection. -/
theorem positiveSpinorProjection_quaternionic (s : TangentSpinLift I M)
    (p : s.spinorCore.TotalSpace) :
    s.positiveSpinorProjection (s.spinorQuaternionic p) =
      s.positiveSpinorQuaternionic (s.positiveSpinorProjection p) := by
  exact congrArg (fun ψ : E(1) => (⟨p.proj, ψ⟩ : (s.chiralSpinorCore 1).TotalSpace))
    (positiveChiralProjection_quaternionic (id (α := S) p.2))

/-- Negative quaternionic symmetry commutes with the actual global projection. -/
theorem negativeSpinorProjection_quaternionic (s : TangentSpinLift I M)
    (p : s.spinorCore.TotalSpace) :
    s.negativeSpinorProjection (s.spinorQuaternionic p) =
      s.negativeSpinorQuaternionic (s.negativeSpinorProjection p) := by
  exact congrArg (fun ψ : E(-1) => (⟨p.proj, ψ⟩ : (s.chiralSpinorCore (-1)).TotalSpace))
    (negativeChiralProjection_quaternionic (id (α := S) p.2))

/-- Actual principal association agrees with the original chiral inclusion. -/
theorem chiralSpinorInclusion_evaluation (s : TangentSpinLift I M) (r : ℂ)
    (p : s.TotalSpace) (ψ : E(r)) :
    s.chiralSpinorInclusion r (s.chiralSpinorEvaluation r (p, ψ)) =
      s.spinorEvaluation (p, (ψ : S)) := rfl

/-- Positive projection agrees with original principal association. -/
theorem positiveSpinorProjection_evaluation (s : TangentSpinLift I M)
    (p : s.TotalSpace) (ψ : S) :
    s.positiveSpinorProjection (s.spinorEvaluation (p, ψ)) =
      s.chiralSpinorEvaluation 1 (p, positiveChiralProjection ψ) := by
  exact congrArg (fun φ : E(1) => (⟨p.proj, φ⟩ : (s.chiralSpinorCore 1).TotalSpace))
    (positiveChiralProjection_spin
      (id (α := spinGroup (TauCeti.realCliffordForm 4 0)) p.2) ψ)

/-- Negative projection agrees with original principal association. -/
theorem negativeSpinorProjection_evaluation (s : TangentSpinLift I M)
    (p : s.TotalSpace) (ψ : S) :
    s.negativeSpinorProjection (s.spinorEvaluation (p, ψ)) =
      s.chiralSpinorEvaluation (-1) (p, negativeChiralProjection ψ) := by
  exact congrArg (fun φ : E(-1) => (⟨p.proj, φ⟩ : (s.chiralSpinorCore (-1)).TotalSpace))
    (negativeChiralProjection_spin
      (id (α := spinGroup (TauCeti.realCliffordForm 4 0)) p.2) ψ)

end Smoothability.TangentSpinLift
