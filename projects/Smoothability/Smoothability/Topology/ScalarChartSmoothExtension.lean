/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Topology.Algebra.Support

/-! # Compact model extension of an original smooth scalar -/

public section
noncomputable section
open Set
open scoped Manifold ContDiff

namespace Smoothability

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A native smooth scalar supported compactly inside the original chart extends
to a smooth compact model scalar on any genuine open target containing its
coordinate support, with the original values recovered throughout the source. -/
theorem contDiff_compact_chart_scalar_extension (a : M) (Ω : TopologicalSpace.Opens F)
    (hΩ : (Ω : Set F) ⊆ (extChartAt I a).target) (κ : M → ℝ)
    (hκ : ContMDiff I 𝓘(ℝ) ∞ κ) (hc : HasCompactSupport κ)
    (hs : tsupport κ ⊆ (extChartAt I a).source)
    (hi : (extChartAt I a) '' tsupport κ ⊆ Ω) :
    let χ : F → ℝ := (Ω : Set F).indicator (κ ∘ (extChartAt I a).symm)
    ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ (extChartAt I a) '' tsupport κ ∧
      (∀ y ∈ Ω, χ y = κ ((extChartAt I a).symm y)) ∧
      (∀ x ∈ (extChartAt I a).source, χ (extChartAt I a x) = κ x) := by
  classical
  let e := extChartAt I a
  let D : Set F := e '' tsupport κ
  let χ : F → ℝ := (Ω : Set F).indicator (κ ∘ e.symm)
  change ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ D ∧
    (∀ y ∈ Ω, χ y = κ (e.symm y)) ∧ (∀ x ∈ e.source, χ (e x) = κ x)
  have hD : IsCompact D :=
    hc.isCompact.image_of_continuousOn ((continuousOn_extChartAt (I := I) a).mono hs)
  have hval (y : F) (hy : y ∈ Ω) : χ y = κ (e.symm y) :=
    indicator_of_mem hy _
  have houtside (y : F) (hy : y ∉ D) : χ y = 0 := by
    by_cases hyo : y ∈ Ω
    · have hnot : e.symm y ∉ tsupport κ := by
        intro hk
        exact hy ⟨e.symm y, hk, e.right_inv (hΩ hyo)⟩
      rw [hval y hyo]
      exact image_eq_zero_of_notMem_tsupport hnot
    · exact indicator_of_notMem hyo _
  have hinv : ContMDiffOn 𝓘(ℝ, F) I ∞ e.symm (Ω : Set F) :=
    (contMDiffOn_extChartAt_symm (I := I) (n := ∞) a).mono hΩ
  have hlocal : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ) ∞ χ (Ω : Set F) := by
    apply (hκ.comp_contMDiffOn hinv).congr
    intro y hy
    exact hval y hy
  have hzero : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ) ∞ χ Dᶜ := by
    apply ((contMDiff_const (c := (0 : ℝ))).contMDiffOn).congr
    intro y hy
    exact houtside y hy
  have hcover : (Ω : Set F) ∪ Dᶜ = univ := by
    ext y
    constructor
    · intro _
      exact mem_univ y
    · intro _
      by_cases hy : y ∈ D
      · exact Or.inl (hi hy)
      · exact Or.inr hy
  have hglobal : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ χ :=
    contMDiff_of_contMDiffOn_union_of_isOpen hlocal hzero hcover Ω.isOpen
      hD.isClosed.isOpen_compl
  have hsupp : Function.support χ ⊆ D := by
    intro y hy
    by_contra hyD
    change χ y ≠ 0 at hy
    exact hy (houtside y hyD)
  have hts : tsupport χ ⊆ D := closure_minimal hsupp hD.isClosed
  refine ⟨hglobal.contDiff, HasCompactSupport.intro hD houtside, hts, hval, ?_⟩
  intro x hx
  by_cases hxo : e x ∈ Ω
  · rw [hval (e x) hxo, e.left_inv hx]
  · have hnot : x ∉ tsupport κ := fun hk => hxo (hi ⟨x, hk, rfl⟩)
    exact (indicator_of_notMem hxo _).trans
      (image_eq_zero_of_notMem_tsupport hnot).symm

end Smoothability
