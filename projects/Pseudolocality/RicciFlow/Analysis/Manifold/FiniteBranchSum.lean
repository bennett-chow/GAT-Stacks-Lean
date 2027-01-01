/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! # Fiber sums represented by finitely many inverse branches -/
set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Manifold

/-- A finite injective list of inverse branches that contains every nonzero
fiber contribution computes the actual fiber sum. Zero-weight branches may be
included, so the formula remains stable when support changes. -/
theorem fiber_sum_eq_finite_sum
    {X Y ι : Type*} [Fintype ι] (F : X → Y) (f : X → ℝ) (y : Y) (b : ι → X)
    (hb : ∀ i, F (b i) = y) (hinj : Function.Injective b)
    (hcover : ∀ x, F x = y → f x ≠ 0 → ∃ i, b i = x) :
    (∑' x : F ⁻¹' {y}, f x) = ∑ i, f (b i) := by
  let e : ι → F ⁻¹' {y} := fun i => ⟨b i, hb i⟩
  have he : Function.Injective e := fun i j hij => hinj (congrArg Subtype.val hij)
  have hc : Function.support (fun x : F ⁻¹' {y} => f x) ⊆ range e := by
    intro x hx
    obtain ⟨i, hi⟩ := hcover x x.property hx
    exact ⟨i, Subtype.ext hi⟩
  have hs := he.tsum_eq hc
  rw [tsum_fintype] at hs
  exact hs.symm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- Smooth local branch formulas make the actual fiber sum smooth at the
base point. Branch completeness is checked on a neighborhood, not just at the
single fiber, and every branch retains its actual map equation. -/
theorem contMDiffAt_fiber_sum_of_finite_branches
    {X ι : Type*} [Finite ι] (F : X → M) (f : X → ℝ) (y : M)
    (b : ι → M → X) {U : Set M} (hU : U ∈ nhds y)
    (hb : ∀ z ∈ U, ∀ i, F (b i z) = z)
    (hinj : ∀ z ∈ U, Function.Injective (fun i => b i z))
    (hcover : ∀ z ∈ U, ∀ x, F x = z → f x ≠ 0 → ∃ i, b i z = x)
    (hsmooth : ∀ i, ContMDiffAt I 𝓘(ℝ) ∞ (fun z => f (b i z)) y) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun z => ∑' x : F ⁻¹' {z}, f x) y := by
  let : Fintype ι := Fintype.ofFinite ι
  have he : (fun z => ∑' x : F ⁻¹' {z}, f x) =ᶠ[nhds y]
      (fun z => ∑ i, f (b i z)) := by
    filter_upwards [hU] with z hz
    exact fiber_sum_eq_finite_sum F f z (fun i => b i z) (hb z hz) (hinj z hz) (hcover z hz)
  exact (contMDiffAt_finsetSum (fun i _ => hsmooth i)).congr_of_eventuallyEq he

end RicciFlow.Analysis.Manifold
