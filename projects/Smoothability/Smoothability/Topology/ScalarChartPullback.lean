/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Topology.Algebra.Support

/-! # Compact scalar pullback through the original extended chart -/

public section
noncomputable section
open Set
open scoped Manifold ContDiff

namespace Smoothability

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

open Classical in
/-- A globally smooth model scalar supported compactly in the actual chart target
pulls back to a globally smooth compactly supported scalar, extended by zero
outside the original chart source. No interior-point hypothesis is needed. -/
theorem contMDiff_compact_chart_pullback (a : M) (χ : F → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (ht : tsupport χ ⊆ (extChartAt I a).target) :
    let κ : M → ℝ := fun x =>
      if x ∈ (extChartAt I a).source then χ (extChartAt I a x) else 0
    ContMDiff I 𝓘(ℝ) ∞ κ ∧ HasCompactSupport κ ∧
      tsupport κ ⊆ (extChartAt I a).symm '' tsupport χ ∧
      ∀ y ∈ (extChartAt I a).target, κ ((extChartAt I a).symm y) = χ y := by
  classical
  let e := extChartAt I a
  let C : Set M := e.symm '' tsupport χ
  let κ : M → ℝ := fun x => if x ∈ e.source then χ (e x) else 0
  change ContMDiff I 𝓘(ℝ) ∞ κ ∧ HasCompactSupport κ ∧
    tsupport κ ⊆ C ∧ ∀ y ∈ e.target, κ (e.symm y) = χ y
  have hC : IsCompact C :=
    hc.isCompact.image_of_continuousOn
      ((continuousOn_extChartAt_symm (I := I) a).mono ht)
  have hCO : C ⊆ e.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact e.map_target (ht hy)
  have houtside (x : M) (hx : x ∉ C) : κ x = 0 := by
    by_cases hs : x ∈ e.source
    · have hnot : e x ∉ tsupport χ := by
        intro hy
        exact hx ⟨e x, hy, e.left_inv hs⟩
      simp only [κ, ite_eq_left hs, image_eq_zero_of_notMem_tsupport hnot]
    · simp only [κ, ite_eq_right hs]
  have he : ContMDiffOn I 𝓘(ℝ, F) ∞ e e.source := by
    change ContMDiffOn I 𝓘(ℝ, F) ∞ (extChartAt I a) (extChartAt I a).source
    simpa only [extChartAt_source] using
      (contMDiffOn_extChartAt (I := I) (n := ∞) (x := a))
  have hlocal : ContMDiffOn I 𝓘(ℝ) ∞ κ e.source := by
    apply (hχ.contMDiff.comp_contMDiffOn he).congr
    intro x hx
    simp only [κ, ite_eq_left hx, Function.comp_apply]
  have hzero : ContMDiffOn I 𝓘(ℝ) ∞ κ Cᶜ := by
    apply ((contMDiff_const (c := (0 : ℝ))).contMDiffOn).congr
    intro x hx
    exact houtside x hx
  have hcover : e.source ∪ Cᶜ = univ := by
    ext x
    constructor
    · intro _
      exact mem_univ x
    · intro _
      by_cases hx : x ∈ C
      · exact Or.inl (hCO hx)
      · exact Or.inr hx
  have hglobal : ContMDiff I 𝓘(ℝ) ∞ κ :=
    contMDiff_of_contMDiffOn_union_of_isOpen hlocal hzero hcover
      (isOpen_extChartAt_source (I := I) a) hC.isClosed.isOpen_compl
  have hsupp : Function.support κ ⊆ C := by
    intro x hx
    by_contra hxC
    change κ x ≠ 0 at hx
    exact hx (houtside x hxC)
  have hts : tsupport κ ⊆ C := closure_minimal hsupp hC.isClosed
  refine ⟨hglobal, HasCompactSupport.intro hC houtside, hts, ?_⟩
  intro y hy
  simp only [κ, ite_eq_left (e.map_target hy), e.right_inv hy]

end Smoothability
