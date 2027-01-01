/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Bundle.SmoothSubbundle.LocalFrame
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# Smooth coefficients in an arbitrary smooth local frame

The coefficient regularity statement applies to genuine `IsLocalFrameOn` data,
not only to frames chosen from a fixed bundle trivialization atlas.
-/

open Bundle Set
open scoped Manifold ContDiff

namespace IsLocalFrameOn

variable {𝕜 E H M F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  {n : WithTop ℕ∞} [ContMDiffVectorBundle n F V I]
  {ι : Type*} [Finite ι] {s : ι → (x : M) → V x} {W U : Set M}

/-- A smooth section has smooth coefficients in every smooth local frame,
on every open subset of the frame domain. -/
theorem contMDiffOn_coeff_of_subset (hs : IsLocalFrameOn I F n s W)
    (hU : IsOpen U) (hUW : U ⊆ W) (σ : (x : M) → V x)
    (hσ : ContMDiffOn I (I.prod 𝓘(𝕜, F)) n
      (fun x => TotalSpace.mk' F x (σ x)) U) (i : ι) :
    ContMDiffOn I 𝓘(𝕜) n (fun x => hs.coeff i x (σ x)) U := by
  let : Fintype ι := Fintype.ofFinite ι
  let hs' : IsSubbundleFrameOn (I := I) (F := F) (n := n)
      (fun x => (⊤ : Submodule 𝕜 (V x))) s W :=
    ⟨hs.linearIndependent, fun hx => top_unique (hs.generating hx), hs.contMDiffOn⟩
  have hc := hs'.contMDiffOn_coeff_of_subset hU hUW
    (fun x => ⟨σ x, Submodule.mem_top⟩) hσ i
  apply hc.congr
  intro x hx
  have hsum := hs.coeff_sum_eq σ (hUW hx)
  exact (congrFun (hs'.coeff_eq_of_eq_sum (hUW hx)
    ⟨σ x, Submodule.mem_top⟩ (fun j => hs.coeff j x (σ x)) hsum) i).symm

end IsLocalFrameOn
