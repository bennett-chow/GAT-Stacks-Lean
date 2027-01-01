/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSymbolChart
public import Smoothability.Topology.TangentSmoothSpinorBundle
public import Smoothability.LinearAlgebra.PositiveSymbolSmooth

/-! # Smooth original tangent Clifford action over a common base -/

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

/-- The original tangent symbol takes any two smooth families over the same
base to a smooth family in the constructed original spinor atlas. -/
theorem contMDiff_tangentSymbol_apply (s : TangentSpinLift I M) (β : A → M)
    (v : ∀ z, TangentSpace I (β z)) (ψ : ∀ z, s.spinorCore.Fiber (β z))
    (hv : ContMDiff IA (I.prod 𝓘(ℝ, F)) ∞
      (fun z => TotalSpace.mk' F (β z) (v z))) :
    let _ : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
    ContMDiff IA (I.prod 𝓘(ℝ, S)) ∞
        (fun z => (⟨β z, ψ z⟩ : s.spinorCore.TotalSpace)) →
      ContMDiff IA (I.prod 𝓘(ℝ, S)) ∞
        (fun z => (⟨β z, s.tangentSymbolFiber (β z) (v z) (ψ z)⟩ :
          s.spinorCore.TotalSpace)) := by
  let _ : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
  let _ : VectorBundle ℝ S s.spinorCore.Fiber := s.spinorSmoothAtlas_realVectorBundle
  let _ : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
    s.spinorSmoothAtlas_contMDiffVectorBundle
  dsimp only
  intro hψ z₀
  have hβ : ContMDiff IA I ∞ β :=
    (contMDiff_proj (TangentSpace I : M → Type)).comp hv
  let c := s.smoothFrameLiftCover
  let U := c.cover (β z₀)
  let D : Opens A := ⟨β ⁻¹' (U : Set M), U.isOpen.preimage hβ.continuous⟩
  have hz₀ : z₀ ∈ D := c.mem_cover (β z₀)
  let βU : D → U := fun z => ⟨β z.val, z.property⟩
  have hβU : ContMDiff IA I ∞ βU :=
    (ContMDiff.subtypeVal_comp_iff U βU).mp (hβ.comp contMDiff_subtype_val)
  let p : D → s.TotalSpace := fun z => c.localSection (β z₀) (βU z)
  have hp : ∀ z : D, (p z).proj = β z.val :=
    fun z => c.localSection_proj (β z₀) (βU z)
  have hcoord : ContMDiff IA 𝓘(ℝ, Fin 4 → ℝ) ∞
      (fun z : D => (s.projectedFrameAt (p z) (β z.val) (hp z)).symm (v z.val)) := by
    apply s.contMDiff_projectedFrameCoordinates p (fun z => β z.val) hp
      (fun z => v z.val)
    · intro i
      exact (c.frame_smooth (β z₀) i).comp hβU
    · exact hv.comp contMDiff_subtype_val
  let e : Trivialization S (π S s.spinorCore.Fiber) :=
    cechRepresentationTrivializationOfSection s.cover s.spinTransitions
    s.spinCocycle s.isCover spinLinearRepresentation U
    (c.localSection (β z₀)) (c.localSection_proj (β z₀))
  let _ : MemTrivializationAtlas e := ⟨⟨β z₀, rfl⟩⟩
  have hψcoord : ContMDiff IA 𝓘(ℝ, S) ∞
      (fun z : D => (e (⟨β z.val, ψ z.val⟩ : s.spinorCore.TotalSpace)).2) :=
    ((e.contMDiff_iff (f := fun z : D =>
      (⟨β z.val, ψ z.val⟩ : s.spinorCore.TotalSpace))
        (fun z : D => e.mem_source.mpr z.property)).mp
      (hψ.comp contMDiff_subtype_val)).2
  have hresult : ContMDiff IA (I.prod 𝓘(ℝ, S)) ∞
      (fun z : D => (⟨β z.val,
        s.tangentSymbolFiber (β z.val) (v z.val) (ψ z.val)⟩ :
          s.spinorCore.TotalSpace)) := by
    apply (e.contMDiff_iff (f := fun z : D =>
      (⟨β z.val, s.tangentSymbolFiber (β z.val) (v z.val) (ψ z.val)⟩ :
        s.spinorCore.TotalSpace)) (fun z : D => e.mem_source.mpr z.property)).mpr
    refine ⟨hβ.comp contMDiff_subtype_val, ?_⟩
    apply (contMDiff_symbol_mulVec hcoord hψcoord).congr
    intro z
    exact congrArg Prod.snd (s.tangentSymbolFiber_sectionChart U
      (c.localSection (β z₀)) (c.localSection_proj (β z₀))
      (βU z) (v z.val) (ψ z.val))
  exact (contMDiffAt_subtype_iff (x := (⟨z₀, hz₀⟩ : D))).mp (hresult ⟨z₀, hz₀⟩)

end Smoothability.TangentSpinLift
