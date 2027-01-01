/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorCoordinateRegularity
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-! # Native spinor sections with prescribed compact model coordinates -/

public section
noncomputable section
open Bundle Set
open scoped Manifold ContDiff Topology
namespace Smoothability.TangentSpinLift
local notation "S" => Fin 4 → ℂ

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] (s : TangentSpinLift I M)

local instance coordinateTestAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance coordinateTestSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance coordinateTestBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance coordinateTestVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance coordinateTestSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance coordinateTestMem (a : M) :
    MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold spinorConnectionChart
  infer_instance

/-- A smooth compact model test supported in the genuine chart target lifts to
an original native smooth spinor section. Its coordinates and vanishing are
retained exactly, without an interior-point or global compactness assumption. -/
theorem exists_spinorSection_of_compact_coordinates (a b : M) (φ : F → S)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (ht : tsupport φ ⊆ (extChartAt I a).target)
    (hb : ∀ y ∈ tsupport φ,
      (extChartAt I a).symm y ∈ s.smoothFrameLiftCover.cover b) :
    ∃ ψ : ContMDiffSection I S ∞ s.spinorCore.Fiber,
      (∀ x ∈ (extChartAt I a).source,
        (s.spinorConnectionChart b).continuousLinearMapAt ℝ x (ψ x) =
          φ (extChartAt I a x)) ∧
      (∀ x, x ∉ (extChartAt I a).symm '' tsupport φ → ψ x = 0) := by
  classical
  let χ := extChartAt I a
  let e := s.spinorConnectionChart b
  let C : Set M := χ.symm '' tsupport φ
  let O : Set M := χ.source ∩ e.baseSet
  let ψ₀ : ∀ x, s.spinorCore.Fiber x := fun x =>
    if x ∈ χ.source then e.symmL ℝ x (φ (χ x)) else 0
  have hC : IsCompact C :=
    hc.isCompact.image_of_continuousOn
      ((continuousOn_extChartAt_symm (I := I) a).mono ht)
  have hCO : C ⊆ O := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨χ.map_target (ht hy), hb y hy⟩
  have hO : IsOpen O := (isOpen_extChartAt_source (I := I) a).inter e.open_baseSet
  have houtside (x : M) (hx : x ∉ C) : ψ₀ x = 0 := by
    by_cases hs : x ∈ χ.source
    · have hnot : χ x ∉ tsupport φ := by
        intro hy
        exact hx ⟨χ x, hy, χ.left_inv hs⟩
      simp only [ψ₀, ite_eq_left hs, image_eq_zero_of_notMem_tsupport hnot, map_zero]
    · simp only [ψ₀, ite_eq_right hs]
  have hχ : ContMDiffOn I 𝓘(ℝ, F) ∞ χ χ.source := by
    change ContMDiffOn I 𝓘(ℝ, F) ∞ (extChartAt I a) (extChartAt I a).source
    simpa only [extChartAt_source] using (contMDiffOn_extChartAt (I := I) (n := ∞) (x := a))
  have hlocal : ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞
      (fun x => TotalSpace.mk' S x (ψ₀ x)) O := by
    apply (e.contMDiffOn_section_iff hO inter_subset_right).mpr
    apply (hφ.contMDiff.comp_contMDiffOn (hχ.mono inter_subset_left)).congr
    intro x hx
    change (e ⟨x, ψ₀ x⟩).2 = φ (χ x)
    rw [← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e hx.2]
    simp only [ψ₀, ite_eq_left hx.1]
    exact e.continuousLinearMapAt_symmL hx.2 _
  have hzero : ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞
      (fun x => TotalSpace.mk' S x (ψ₀ x)) Cᶜ := by
    apply ((contMDiff_zeroSection ℝ s.spinorCore.Fiber).contMDiffOn).congr
    intro x hx
    change TotalSpace.mk' S x (ψ₀ x) = TotalSpace.mk' S x 0
    rw [houtside x hx]
  have hcover : O ∪ Cᶜ = univ := by
    ext x
    constructor
    · intro _
      exact mem_univ x
    · intro _
      by_cases hx : x ∈ C
      · exact Or.inl (hCO hx)
      · exact Or.inr hx
  have hglobal : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞
      (fun x => TotalSpace.mk' S x (ψ₀ x)) :=
    contMDiff_of_contMDiffOn_union_of_isOpen hlocal hzero hcover hO hC.isClosed.isOpen_compl
  refine ⟨⟨ψ₀, hglobal⟩, ?_, houtside⟩
  intro x hx
  change x ∈ χ.source at hx
  change e.continuousLinearMapAt ℝ x (ψ₀ x) = φ (χ x)
  simp only [ψ₀, ite_eq_left hx]
  by_cases he : x ∈ e.baseSet
  · exact e.continuousLinearMapAt_symmL he _
  · have hnot : χ x ∉ tsupport φ := by
      intro hy
      apply he
      have hmem := hb (χ x) hy
      rw [χ.left_inv hx] at hmem
      exact hmem
    simp only [image_eq_zero_of_notMem_tsupport hnot, map_zero]

end Smoothability.TangentSpinLift
