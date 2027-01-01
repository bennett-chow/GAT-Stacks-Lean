/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSymbolSmooth
public import Smoothability.Topology.TangentSmoothSpinorMaps
public import Smoothability.LinearAlgebra.PositiveSymbolChirality

/-! # Smooth restrictions of the original symbol to actual chiral fibres -/

public section
noncomputable section
open Bundle TauCeti TopologicalSpace
open scoped Bundle Manifold ContDiff Matrix

namespace Smoothability.TangentSpinLift

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A]

open PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ

local notation "E(" r ")" => Module.End.eigenspace (Matrix.toLin' chirality) r

/-- The original tangent symbol restricted to the actual positive chiral fibre. -/
@[expose] def positiveTangentSymbol (s : TangentSpinLift I M) (x : M)
    (v : TangentSpace I x) :
    (s.chiralSpinorCore 1).Fiber x →ₗ[ℂ] (s.chiralSpinorCore (-1)).Fiber x :=
  ((s.tangentSymbolFiber x v).comp (E(1)).subtype).codRestrict E((-1)) (by
    intro ψ
    change symbol
      ((s.frameProjection
        (⟨x, (1 : spinGroup (realCliffordForm 4 0))⟩ : s.TotalSpace)).frame.symm v)
        *ᵥ (ψ : S) ∈ E((-1))
    exact symbol_mem_eigenspace_neg _ 1 ψ)

/-- Inclusion of the restricted action is literally the original full action. -/
theorem positiveTangentSymbol_inclusion (s : TangentSpinLift I M) (x : M)
    (v : TangentSpace I x) (ψ : (s.chiralSpinorCore 1).Fiber x) :
    s.chiralSpinorInclusion (-1) ⟨x, s.positiveTangentSymbol x v ψ⟩ =
      (⟨x, s.tangentSymbolFiber x v
        (s.chiralSpinorInclusion 1 ⟨x, ψ⟩).2⟩ : s.spinorCore.TotalSpace) := rfl

/-- The old opposite projection recovers the actual restricted action. -/
theorem positiveTangentSymbol_projection (s : TangentSpinLift I M) (x : M)
    (v : TangentSpace I x) (ψ : (s.chiralSpinorCore 1).Fiber x) :
    s.negativeSpinorProjection
        (⟨x, s.tangentSymbolFiber x v
          (s.chiralSpinorInclusion 1 ⟨x, ψ⟩).2⟩ : s.spinorCore.TotalSpace) =
      ⟨x, s.positiveTangentSymbol x v ψ⟩ := by
  rw [← s.positiveTangentSymbol_inclusion]
  exact s.negativeSpinorProjection_inclusion _

/-- Smooth original positive spinor families have a smooth actual opposite-chirality
symbol product with any smooth original tangent family over the same base. -/
theorem contMDiff_positiveTangentSymbol_apply (s : TangentSpinLift I M) (β : A → M)
    (v : ∀ z, TangentSpace I (β z))
    (ψ : ∀ z, (s.chiralSpinorCore 1).Fiber (β z))
    (hv : ContMDiff IA (I.prod 𝓘(ℝ, F)) ∞
      (fun z => TotalSpace.mk' F (β z) (v z))) :
    let _ : FiberBundle E(1) (s.chiralSpinorCore 1).Fiber :=
      s.chiralSpinorSmoothAtlas 1
    let _ : FiberBundle E((-1)) (s.chiralSpinorCore (-1)).Fiber :=
      s.chiralSpinorSmoothAtlas (-1)
    ContMDiff IA (I.prod 𝓘(ℝ, E(1))) ∞
        (fun z => (⟨β z, ψ z⟩ : (s.chiralSpinorCore 1).TotalSpace)) →
      ContMDiff IA (I.prod 𝓘(ℝ, E((-1)))) ∞
        (fun z => (⟨β z, s.positiveTangentSymbol (β z) (v z) (ψ z)⟩ :
          (s.chiralSpinorCore (-1)).TotalSpace)) := by
  let _ : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
  let _ : FiberBundle E(1) (s.chiralSpinorCore 1).Fiber := s.chiralSpinorSmoothAtlas 1
  let _ : FiberBundle E((-1)) (s.chiralSpinorCore (-1)).Fiber := s.chiralSpinorSmoothAtlas (-1)
  dsimp only
  intro hψ
  have hfull := s.contMDiff_positiveSpinorInclusion.comp hψ
  have hact := s.contMDiff_tangentSymbol_apply β v
    (fun z => (s.chiralSpinorInclusion 1 ⟨β z, ψ z⟩).2) hv hfull
  exact (s.contMDiff_negativeSpinorProjection.comp hact).congr fun z =>
    (s.positiveTangentSymbol_projection (β z) (v z) (ψ z)).symm

/-- The original tangent symbol restricted to the actual negative chiral fibre. -/
@[expose] def negativeTangentSymbol (s : TangentSpinLift I M) (x : M)
    (v : TangentSpace I x) :
    (s.chiralSpinorCore (-1)).Fiber x →ₗ[ℂ] (s.chiralSpinorCore 1).Fiber x :=
  ((s.tangentSymbolFiber x v).comp (E((-1))).subtype).codRestrict E(1) (by
    intro ψ
    change symbol
      ((s.frameProjection
        (⟨x, (1 : spinGroup (realCliffordForm 4 0))⟩ : s.TotalSpace)).frame.symm v)
        *ᵥ (ψ : S) ∈ E(1)
    simpa only [neg_neg] using symbol_mem_eigenspace_neg _ (-1) ψ)

/-- Inclusion of the restricted action is literally the original full action. -/
theorem negativeTangentSymbol_inclusion (s : TangentSpinLift I M) (x : M)
    (v : TangentSpace I x) (ψ : (s.chiralSpinorCore (-1)).Fiber x) :
    s.chiralSpinorInclusion 1 ⟨x, s.negativeTangentSymbol x v ψ⟩ =
      (⟨x, s.tangentSymbolFiber x v
        (s.chiralSpinorInclusion (-1) ⟨x, ψ⟩).2⟩ : s.spinorCore.TotalSpace) := rfl

/-- The old opposite projection recovers the actual restricted action. -/
theorem negativeTangentSymbol_projection (s : TangentSpinLift I M) (x : M)
    (v : TangentSpace I x) (ψ : (s.chiralSpinorCore (-1)).Fiber x) :
    s.positiveSpinorProjection
        (⟨x, s.tangentSymbolFiber x v
          (s.chiralSpinorInclusion (-1) ⟨x, ψ⟩).2⟩ : s.spinorCore.TotalSpace) =
      ⟨x, s.negativeTangentSymbol x v ψ⟩ := by
  rw [← s.negativeTangentSymbol_inclusion]
  exact s.positiveSpinorProjection_inclusion _

/-- Smooth original negative spinor families have a smooth actual opposite-chirality
symbol product with any smooth original tangent family over the same base. -/
theorem contMDiff_negativeTangentSymbol_apply (s : TangentSpinLift I M) (β : A → M)
    (v : ∀ z, TangentSpace I (β z))
    (ψ : ∀ z, (s.chiralSpinorCore (-1)).Fiber (β z))
    (hv : ContMDiff IA (I.prod 𝓘(ℝ, F)) ∞
      (fun z => TotalSpace.mk' F (β z) (v z))) :
    let _ : FiberBundle E((-1)) (s.chiralSpinorCore (-1)).Fiber :=
      s.chiralSpinorSmoothAtlas (-1)
    let _ : FiberBundle E(1) (s.chiralSpinorCore 1).Fiber :=
      s.chiralSpinorSmoothAtlas 1
    ContMDiff IA (I.prod 𝓘(ℝ, E((-1)))) ∞
        (fun z => (⟨β z, ψ z⟩ : (s.chiralSpinorCore (-1)).TotalSpace)) →
      ContMDiff IA (I.prod 𝓘(ℝ, E(1))) ∞
        (fun z => (⟨β z, s.negativeTangentSymbol (β z) (v z) (ψ z)⟩ :
          (s.chiralSpinorCore 1).TotalSpace)) := by
  let _ : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
  let _ : FiberBundle E((-1)) (s.chiralSpinorCore (-1)).Fiber := s.chiralSpinorSmoothAtlas (-1)
  let _ : FiberBundle E(1) (s.chiralSpinorCore 1).Fiber := s.chiralSpinorSmoothAtlas 1
  dsimp only
  intro hψ
  have hfull := s.contMDiff_negativeSpinorInclusion.comp hψ
  have hact := s.contMDiff_tangentSymbol_apply β v
    (fun z => (s.chiralSpinorInclusion (-1) ⟨β z, ψ z⟩).2) hv hfull
  exact (s.contMDiff_positiveSpinorProjection.comp hact).congr fun z =>
    (s.negativeTangentSymbol_projection (β z) (v z) (ψ z)).symm

end Smoothability.TangentSpinLift
