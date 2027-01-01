/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Geometry.Kahler.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Basic

/-! # Restriction of a complex smooth bundle atlas to the underlying real base. -/

noncomputable section
open scoped Manifold ContDiff
open Bundle

namespace RicciFlow.Geometry.Kahler

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- Complex smooth maps are smooth on the underlying real manifolds. -/
theorem contMDiffOn_complexToReal {n : ℕ∞ω} {f : M → F} {s : Set M}
    (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) n f s) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) n f s := by
  intro x hx
  have h := hf x hx
  rw [contMDiffWithinAt_iff] at h ⊢
  exact ⟨h.1, h.2.restrict_scalars ℝ⟩

section RestrictBundle

variable {V : M → Type*} [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℂ F V]

/-- A complex linear bundle trivialization is real linear. -/
theorem complexTrivialization_realLinear (e : Trivialization F (π F V))
    [MemTrivializationAtlas e] : e.IsLinear ℝ where
  linear _ hb := (((e.linear ℂ hb).mk' _).restrictScalars ℝ).isLinear

/-- Restricting the scalar field preserves the given bundle atlas. -/
theorem complexVectorBundle_real : VectorBundle ℝ F V := by
  let (e : Trivialization F (π F V)) [MemTrivializationAtlas e] : e.IsLinear ℝ :=
    complexTrivialization_realLinear e
  refine ⟨?_, ?_⟩
  · intro e he
    exact complexTrivialization_realLinear e
  intro e e' he he'
  have h := (ContinuousLinearMap.continuous_restrictScalars (𝕜 := ℂ) (𝕜' := ℝ)
    (E := F) (F := F)).comp_continuousOn (continuousOn_coordChange (R := ℂ) e e')
  apply h.congr
  intro x hx
  ext v
  change (e.coordChangeL ℝ e' x) v = (e.coordChangeL ℂ e' x) v
  rw [Trivialization.coordChangeL_apply', Trivialization.coordChangeL_apply'] <;> exact hx

/-- Complex smooth bundle transitions are real smooth in the same atlas. -/
theorem complexSmoothVectorBundle_real {n : ℕ∞ω}
    [ContMDiffVectorBundle n F V 𝓘(ℂ, E)] :
    let _ := complexVectorBundle_real (F := F) (V := V)
    ContMDiffVectorBundle n F V 𝓘(ℝ, E) := by
  let _ := complexVectorBundle_real (F := F) (V := V)
  constructor
  intro e e' he he'
  have h := contMDiffOn_complexToReal
    (contMDiffOn_coordChangeL (IB := 𝓘(ℂ, E)) (n := n) e e')
  have h' := (ContinuousLinearMap.restrictScalarsL ℂ F F ℝ ℝ).contMDiff.comp_contMDiffOn h
  apply h'.congr
  intro x hx
  ext v
  change (e.coordChangeL ℝ e' x) v = (e.coordChangeL ℂ e' x) v
  rw [Trivialization.coordChangeL_apply', Trivialization.coordChangeL_apply'] <;> exact hx

end RestrictBundle

end RicciFlow.Geometry.Kahler
