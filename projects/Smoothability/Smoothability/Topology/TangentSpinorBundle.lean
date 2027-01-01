/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ActualTangentSpinLift
public import Smoothability.Topology.FiberBundleCoreMap
public import Smoothability.Topology.CechRepresentationEvaluation
public import Smoothability.LinearAlgebra.PositiveSpinLinearAction

/-! # Continuous quaternionic symmetry on the actual tangent Spinor bundle

The complex bundle is glued from the supplied tangent Spin lift's original
cover and original cocycle. Its quaternionic map descends through those actual
transitions. Every chart equation is retained; no smoothness of those stored
continuous transitions or Dirac operator is claimed.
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

/-- The complex spinor core uses precisely the original tangent Spin transitions. -/
@[expose] def spinorCore (s : TangentSpinLift I M) : VectorBundleCore ℂ M S s.Index :=
  cechRepresentationVectorBundleCore s.cover s.spinTransitions s.spinCocycle s.isCover
    spinLinearRepresentation

/-- The original cover is retained. -/
theorem spinorCore_baseSet (s : TangentSpinLift I M) (i : s.Index) :
    s.spinorCore.baseSet i = s.cover i := rfl

/-- Each original overlap carries the represented actual Spin transition. -/
theorem spinorCore_coordChange (s : TangentSpinLift I M) (i j : s.Index)
    (x : M) (hi : x ∈ s.cover i) (hj : x ∈ s.cover j) (ψ : S) :
    s.spinorCore.coordChange i j x ψ =
      spinRepresentation (cechTransitionAt s.cover s.spinTransitions i j x hi hj) *ᵥ ψ := by
  rw [spinorCore, cechRepresentationVectorBundleCore_coordChange_apply]
  rfl

/-- The genuine continuous quaternionic map of the glued original spinor total space. -/
@[expose] def spinorQuaternionic (s : TangentSpinLift I M) :
    C(s.spinorCore.TotalSpace, s.spinorCore.TotalSpace) :=
  fiberBundleCoreMap s.spinorCore.toFiberBundleCore s.spinorCore.toFiberBundleCore rfl rfl
    ⟨quaternionic, continuous_quaternionic⟩ (by
      intro i j x _ _ ψ
      exact (quaternionic_spinLinearRepresentation
        (cechExtendedTransition s.cover s.spinTransitions i j x) ψ).symm)

/-- The map preserves the actual manifold point. -/
theorem spinorQuaternionic_proj (s : TangentSpinLift I M) (p : s.spinorCore.TotalSpace) :
    (s.spinorQuaternionic p).proj = p.proj := rfl

/-- The map is the literal quaternionic action in the chosen fibre chart. -/
theorem spinorQuaternionic_snd (s : TangentSpinLift I M) (p : s.spinorCore.TotalSpace) :
    (s.spinorQuaternionic p).2 = quaternionic p.2 := rfl

/-- Every original local trivialization sees the same quaternionic map. -/
theorem spinorQuaternionic_localTriv (s : TangentSpinLift I M) (i : s.Index)
    (p : s.spinorCore.TotalSpace) (hi : p.proj ∈ s.cover i) :
    s.spinorCore.localTriv i (s.spinorQuaternionic p) =
      (p.proj, quaternionic (s.spinorCore.localTriv i p).2) :=
  fiberBundleCoreMap_localTriv _ _ rfl rfl _ _ i p hi

/-- Quaternionic symmetry is an actual semilinear map on each original glued fibre. -/
@[expose] def spinorQuaternionicFiber (s : TangentSpinLift I M) (x : M) :
    s.spinorCore.Fiber x →ₛₗ[starRingEnd ℂ] s.spinorCore.Fiber x := quaternionic

/-- The fibre semilinear action is the fibre restriction of the continuous total-space map. -/
theorem spinorQuaternionicFiber_totalSpace (s : TangentSpinLift I M) (x : M)
    (ψ : s.spinorCore.Fiber x) :
    s.spinorQuaternionic ⟨x, ψ⟩ = ⟨x, s.spinorQuaternionicFiber x ψ⟩ := rfl

/-- The square is minus identity in each actual original fibre. -/
theorem spinorQuaternionicFiber_sq (s : TangentSpinLift I M) (x : M)
    (ψ : s.spinorCore.Fiber x) :
    s.spinorQuaternionicFiber x (s.spinorQuaternionicFiber x ψ) = -ψ :=
  quaternionic_sq ψ

/-- Squaring the total-space map negates the fibre while retaining the base point. -/
theorem spinorQuaternionic_sq (s : TangentSpinLift I M) (p : s.spinorCore.TotalSpace) :
    s.spinorQuaternionic (s.spinorQuaternionic p) = ⟨p.proj, -p.2⟩ := by
  exact congrArg (fun ψ : S => (⟨p.proj, ψ⟩ : s.spinorCore.TotalSpace))
    (quaternionic_sq (id (α := S) p.2))

/-- Actual principal evaluation into the original represented spinor bundle. -/
@[expose] def spinorEvaluation (s : TangentSpinLift I M) :
    C(s.TotalSpace × S, s.spinorCore.TotalSpace) :=
  cechRepresentationEvaluation s.cover s.spinTransitions s.spinCocycle s.isCover
    spinLinearRepresentation

/-- Principal evaluation preserves the original manifold point. -/
theorem spinorEvaluation_proj (s : TangentSpinLift I M) (p : s.TotalSpace) (ψ : S) :
    (s.spinorEvaluation (p, ψ)).proj = p.proj := rfl

/-- Every original chart sees the represented actual principal coordinate. -/
theorem spinorEvaluation_localTriv (s : TangentSpinLift I M) (i : s.Index)
    (p : s.TotalSpace) (hi : p.proj ∈ s.cover i) (ψ : S) :
    s.spinorCore.localTriv i (s.spinorEvaluation (p, ψ)) =
      (p.proj, spinRepresentation (s.bundleCore.localTriv i p).2 *ᵥ ψ) :=
  cechRepresentationEvaluation_localTriv s.cover s.spinTransitions s.spinCocycle s.isCover
    spinLinearRepresentation i p hi ψ

/-- Association uses the original principal right action and its multiplication order. -/
theorem spinorEvaluation_rightTranslation (s : TangentSpinLift I M)
    (a : spinGroup (TauCeti.realCliffordForm 4 0)) (p : s.TotalSpace) (ψ : S) :
    s.spinorEvaluation (s.rightTranslation a p, ψ) =
      s.spinorEvaluation (p, spinRepresentation a *ᵥ ψ) :=
  cechRepresentationEvaluation_rightTranslation s.cover s.spinTransitions s.spinCocycle
    s.isCover spinLinearRepresentation a p ψ

/-- The descended quaternionic symmetry agrees with original principal evaluation. -/
theorem spinorQuaternionic_evaluation (s : TangentSpinLift I M)
    (p : s.TotalSpace) (ψ : S) :
    s.spinorQuaternionic (s.spinorEvaluation (p, ψ)) =
      s.spinorEvaluation (p, quaternionic ψ) := by
  exact congrArg (fun φ : S => (⟨p.proj, φ⟩ : s.spinorCore.TotalSpace))
    (quaternionic_spinLinearRepresentation
      (id (α := spinGroup (TauCeti.realCliffordForm 4 0)) p.2) ψ)

end Smoothability.TangentSpinLift
