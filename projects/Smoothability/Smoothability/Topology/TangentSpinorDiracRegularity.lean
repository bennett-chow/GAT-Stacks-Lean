/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorDirac

/-! # Smoothness of the original frame-independent spinor Dirac operator -/

public section
noncomputable section
open Bundle TauCeti
open scoped Manifold ContDiff Matrix
namespace Smoothability.TangentSpinLift
local notation "S" => Fin 4 → ℂ

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

local instance diracRegularityTopologicalAddGroup (x : M) :
    IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance diracRegularityRealSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance diracRegularityComplexSMul (x : M) : ContinuousSMul ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℂ S)
local instance diracRegularityFiberBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance diracRegularityRealVectorBundle :
    VectorBundle ℝ S s.spinorCore.Fiber := s.spinorSmoothAtlas_realVectorBundle
local instance diracRegularityComplexVectorBundle :
    VectorBundle ℂ S s.spinorCore.Fiber := s.spinorSmoothAtlas_vectorBundle
local instance diracRegularitySmoothVectorBundle : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance diracRegularityChartMem (a : M) :
    MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold spinorConnectionChart
  infer_instance

private theorem contMDiffOn_complex_smul (a : M) (z : ℂ)
    (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞
      (fun y => TotalSpace.mk' S y (ψ y)) (s.smoothFrameLiftCover.cover a)) :
    ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞
      (fun y => TotalSpace.mk' S y (z • ψ y)) (s.smoothFrameLiftCover.cover a) := by
  let e := s.spinorConnectionChart a
  let U := s.smoothFrameLiftCover.cover a
  have hq := (e.contMDiffOn_section_iff U.isOpen (by rfl)).mp hψ
  let L : S →L[ℝ] S := (z • ContinuousLinearMap.id ℂ S).restrictScalars ℝ
  have h : ContMDiffOn I 𝓘(ℝ, S) ∞
      (fun y => L ((e (⟨y, ψ y⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)).2)) U :=
    L.contMDiff.comp_contMDiffOn hq
  apply (e.contMDiffOn_section_iff U.isOpen (by rfl)).mpr
  apply h.congr
  intro y hy
  exact (e.linear ℂ hy).map_smul z (ψ y)

/-- The original Dirac contraction sends smooth original sections to smooth
original sections. The proof computes in fixed smooth principal frames locally. -/
theorem contMDiff_spinorDirac (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞
      (fun y => TotalSpace.mk' S y (ψ y))) :
    ContMDiff I (I.prod 𝓘(ℝ, S)) ∞
      (fun y => TotalSpace.mk' S y (s.spinorDirac ψ y)) := by
  have hnabla : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] S)) ∞
      (fun y => TotalSpace.mk' (F →L[ℝ] S) y (s.spinConnection ψ y)) := by
    rw [← contMDiffOn_univ]
    exact s.spinConnection_contMDiff.contMDiff.contMDiff (by simpa using hψ.contMDiffOn)
  intro x
  let c := s.smoothFrameLiftCover
  let U := c.cover x
  let P : Fin 4 → ∀ y, s.spinorCore.Fiber y := fun i y =>
    s.tangentSymbolFiber y (c.frameColumn x i y)
      (s.spinConnection ψ y (c.frameColumn x i y))
  have hP (i : Fin 4) : ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞
      (fun y => TotalSpace.mk' S y (P i y)) U := by
    have he := c.contMDiffOn_frameColumn x i
    have hχ := hnabla.contMDiffOn.clm_bundle_apply he
    have heU := he.comp_contMDiff contMDiff_subtype_val (fun z : U => z.property)
    have hχU := hχ.comp_contMDiff contMDiff_subtype_val (fun z : U => z.property)
    have h := s.contMDiff_tangentSymbol_apply (fun z : U => z.val)
      (fun z => c.frameColumn x i z.val)
      (fun z => s.spinConnection ψ z.val (c.frameColumn x i z.val)) heU hχU
    intro y hy
    exact ((contMDiffAt_subtype_iff (x := (⟨y, hy⟩ : U))).mp
      (h ⟨y, hy⟩)).contMDiffWithinAt
  have hsum : ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞
      (fun y => TotalSpace.mk' S y (∑ i : Fin 4, P i y)) U :=
    ContMDiffOn.sum_section fun i _ => hP i
  have hnegative := s.contMDiffOn_complex_smul x (-Complex.I) (fun y => ∑ i : Fin 4, P i y) hsum
  have hD : ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞
      (fun y => TotalSpace.mk' S y (s.spinorDirac ψ y)) U := by
    apply hnegative.congr
    intro y hy
    congr 1
    rw [s.spinorDirac_inChart x y hy ψ, Finset.smul_sum]
    rfl
  exact hD.contMDiffAt (U.isOpen.mem_nhds (c.mem_cover x))

end Smoothability.TangentSpinLift
