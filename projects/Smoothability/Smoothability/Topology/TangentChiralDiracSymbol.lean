/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentChiralClifford
public import Smoothability.Topology.TangentChiralDirac
public import Smoothability.Topology.TangentDiracRealSymbol

/-! # The actual chiral Dirac commutator and its nonzero-covector inverse -/

public section
noncomputable section
open Bundle TauCeti
open scoped Manifold ContDiff Matrix
namespace Smoothability.TangentSpinLift
open PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ
local notation "E(" r ")" => Module.End.eigenspace (Matrix.toLin' chirality) r

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

local instance chiralSymbolFiberBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance chiralSymbolPositiveBundle : FiberBundle E(1) (s.chiralSpinorCore 1).Fiber :=
  s.chiralSpinorSmoothAtlas 1
local instance chiralSymbolNegativeBundle : FiberBundle E(-1) (s.chiralSpinorCore (-1)).Fiber :=
  s.chiralSpinorSmoothAtlas (-1)

/-- The real commutator of the ORIGINAL positive chiral Dirac operator is its
actual negative Clifford restriction at the ORIGINAL metric dual of df. -/
theorem positiveSpinorDirac_real_leibniz (x : M)
    (ψ : ∀ y, (s.chiralSpinorCore 1).Fiber y)
    (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, E(1)))
      (fun y => (⟨y, ψ y⟩ : (s.chiralSpinorCore 1).TotalSpace)) x)
    (f : M → ℝ) (hf : MDifferentiableAt I 𝓘(ℝ) f x)
    (e : (realCliffordForm 4 0).IsometryEquiv
      ((s.metric.inner x).toBilinForm.toQuadraticMap)) :
    s.positiveSpinorDirac (fun y => f y • ψ y) x = f x • s.positiveSpinorDirac ψ x +
      s.positiveTangentClifford x
        (∑ i : Fin 4, mvfderiv I f x (e (Pi.single i 1)) • e (Pi.single i 1)) (ψ x) := by
  let φ : ∀ y, s.spinorCore.Fiber y := fun y => (s.chiralSpinorInclusion 1 ⟨y, ψ y⟩).2
  have hφ := (s.contMDiff_positiveSpinorInclusion.mdifferentiableAt (by simp)).comp x hψ
  let w := ∑ i : Fin 4, mvfderiv I f x (e (Pi.single i 1)) • e (Pi.single i 1)
  have h := congrArg (fun z : s.spinorCore.Fiber x => negativeChiralProjection z)
    (s.spinorDirac_real_leibniz x φ hφ f hf e)
  have hC : negativeChiralProjection (s.tangentCliffordFiber x w (φ x)) =
      s.positiveTangentClifford x w (ψ x) :=
    negativeChiralProjection_self
      (id (α := E((-1))) (s.positiveTangentClifford x w (ψ x)))
  have hmap : negativeChiralProjection
      (f x • s.spinorDirac φ x + s.tangentCliffordFiber x w (φ x)) =
      f x • negativeChiralProjection (s.spinorDirac φ x) +
        id (α := E(-1)) (s.positiveTangentClifford x w (ψ x)) := by
    exact (negativeChiralProjection.map_add _ _).trans
      (congrArg₂ (fun u v : E(-1) => u + v)
        (LinearMap.map_smul_of_tower negativeChiralProjection (f x) (s.spinorDirac φ x)) hC)
  exact h.trans hmap

/-- At EVERY nonzero original real covector the actual positive commutator symbol
is invertible. The metric dual's nonvanishing is derived, not granted. -/
theorem positiveTangentClifford_metricDual_bijective (x : M)
    (l : TangentSpace I x →L[ℝ] ℝ) (hl : l ≠ 0)
    (e : (realCliffordForm 4 0).IsometryEquiv
      ((s.metric.inner x).toBilinForm.toQuadraticMap)) :
    Function.Bijective (s.positiveTangentClifford x
      (∑ i : Fin 4, l (e (Pi.single i 1)) • e (Pi.single i 1))) := by
  apply s.positiveTangentClifford_bijective
  intro hw
  apply hl
  ext u
  have h := s.tangentMetric_dual_frame x l e u
  rw [hw, map_zero, zero_apply] at h
  exact h.symm

/-- The real commutator of the ORIGINAL negative chiral Dirac operator is its
actual negative Clifford restriction at the ORIGINAL metric dual of df. -/
theorem negativeSpinorDirac_real_leibniz (x : M)
    (ψ : ∀ y, (s.chiralSpinorCore (-1)).Fiber y)
    (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, E((-1))))
      (fun y => (⟨y, ψ y⟩ : (s.chiralSpinorCore (-1)).TotalSpace)) x)
    (f : M → ℝ) (hf : MDifferentiableAt I 𝓘(ℝ) f x)
    (e : (realCliffordForm 4 0).IsometryEquiv
      ((s.metric.inner x).toBilinForm.toQuadraticMap)) :
    s.negativeSpinorDirac (fun y => f y • ψ y) x = f x • s.negativeSpinorDirac ψ x +
      s.negativeTangentClifford x
        (∑ i : Fin 4, mvfderiv I f x (e (Pi.single i 1)) • e (Pi.single i 1)) (ψ x) := by
  let φ : ∀ y, s.spinorCore.Fiber y := fun y => (s.chiralSpinorInclusion (-1) ⟨y, ψ y⟩).2
  have hφ := (s.contMDiff_negativeSpinorInclusion.mdifferentiableAt (by simp)).comp x hψ
  let w := ∑ i : Fin 4, mvfderiv I f x (e (Pi.single i 1)) • e (Pi.single i 1)
  have h := congrArg (fun z : s.spinorCore.Fiber x => positiveChiralProjection z)
    (s.spinorDirac_real_leibniz x φ hφ f hf e)
  have hC : positiveChiralProjection (s.tangentCliffordFiber x w (φ x)) =
      s.negativeTangentClifford x w (ψ x) :=
    positiveChiralProjection_self
      (id (α := E(1)) (s.negativeTangentClifford x w (ψ x)))
  have hmap : positiveChiralProjection
      (f x • s.spinorDirac φ x + s.tangentCliffordFiber x w (φ x)) =
      f x • positiveChiralProjection (s.spinorDirac φ x) +
        id (α := E(1)) (s.negativeTangentClifford x w (ψ x)) := by
    exact (positiveChiralProjection.map_add _ _).trans
      (congrArg₂ (fun u v : E(1) => u + v)
        (LinearMap.map_smul_of_tower positiveChiralProjection (f x) (s.spinorDirac φ x)) hC)
  exact h.trans hmap

/-- At EVERY nonzero original real covector the actual negative commutator symbol
is invertible. The metric dual's nonvanishing is derived, not granted. -/
theorem negativeTangentClifford_metricDual_bijective (x : M)
    (l : TangentSpace I x →L[ℝ] ℝ) (hl : l ≠ 0)
    (e : (realCliffordForm 4 0).IsometryEquiv
      ((s.metric.inner x).toBilinForm.toQuadraticMap)) :
    Function.Bijective (s.negativeTangentClifford x
      (∑ i : Fin 4, l (e (Pi.single i 1)) • e (Pi.single i 1))) := by
  apply s.negativeTangentClifford_bijective
  intro hw
  apply hl
  ext u
  have h := s.tangentMetric_dual_frame x l e u
  rw [hw, map_zero, zero_apply] at h
  exact h.symm

end Smoothability.TangentSpinLift
