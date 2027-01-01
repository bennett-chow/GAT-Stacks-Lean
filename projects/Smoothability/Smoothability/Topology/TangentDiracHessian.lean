/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorHessian
public import Smoothability.Topology.TangentSpinorDiracRegularity
public import Smoothability.Topology.ComplexBundleSection
public import Smoothability.Topology.TangentFrameGauge
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic

/-! # Differentiating the original Clifford contraction with its actual frame corrections -/
public section
noncomputable section
open Bundle TauCeti
open scoped Manifold ContDiff Topology
namespace Smoothability.TangentSpinLift
local notation "S" => Fin 4 → ℂ
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)
local instance diracHessianAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance diracHessianSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance diracHessianBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance diracHessianVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance diracHessianComplexVector : VectorBundle ℂ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_vectorBundle
local instance diracHessianSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

private theorem clifford_frame_derivative_cancel (a x : M)
    (hx : x ∈ s.smoothFrameLiftCover.cover a) (v : TangentSpace I x)
    (A : TangentSpace I x →L[ℝ] s.spinorCore.Fiber x) :
    (∑ j : Fin 4, s.tangentCliffordFiber x
      (s.tangentMetricConnection (s.smoothFrameLiftCover.frameColumn a j) x v)
      (A (s.smoothFrameLiftCover.frameColumn a j x))) =
    -∑ j : Fin 4, s.tangentCliffordFiber x (s.smoothFrameLiftCover.frameColumn a j x)
      (A (s.tangentMetricConnection (s.smoothFrameLiftCover.frameColumn a j) x v)) := by
  let c := s.smoothFrameLiftCover
  let e := fun j => c.frameColumn a j x
  let d := fun j => s.tangentMetricConnection (c.frameColumn a j) x v
  let coeff := c.frameConnectionMatrix a x v
  let C : TangentSpace I x →ₗ[ℝ] (s.spinorCore.Fiber x →ₗ[ℝ] s.spinorCore.Fiber x) :=
    (LinearMap.restrictScalarsₗ ℝ ℂ (s.spinorCore.Fiber x) (s.spinorCore.Fiber x) ℝ).comp
      (s.tangentCliffordFiber x)
  have hskew (j k : Fin 4) : coeff j k = -coeff k j := by
    exact congrFun (congrFun (c.frameConnectionMatrix_transpose a x hx v) k) j
  have hfirst (j : Fin 4) : C (d j) (A (e j)) =
      ∑ k : Fin 4, coeff k j • C (e k) (A (e j)) := by
    change C (d j) (A (e j)) = ∑ k : Fin 4,
      s.metric.inner x (c.frameColumn a k x) (d j) • C (c.frameColumn a k x) (A (e j))
    have h := congrArg (C.flip (A (e j))) (c.frameColumn_expansion a x hx (d j))
    simpa only [map_sum, map_smul, LinearMap.flip_apply] using h
  have hsecond (j : Fin 4) : C (e j) (A (d j)) =
      ∑ k : Fin 4, coeff k j • C (e j) (A (e k)) := by
    change C (e j) (A (d j)) = ∑ k : Fin 4,
      s.metric.inner x (c.frameColumn a k x) (d j) • C (e j) (A (c.frameColumn a k x))
    have h := congrArg ((C (e j)).comp A.toLinearMap) (c.frameColumn_expansion a x hx (d j))
    simpa only [map_sum, map_smul, LinearMap.comp_apply, ContinuousLinearMap.coe_coe] using h
  change (∑ j : Fin 4, C (d j) (A (e j))) = -∑ j : Fin 4, C (e j) (A (d j))
  calc
    _ = ∑ j : Fin 4, ∑ k : Fin 4, coeff k j • C (e k) (A (e j)) :=
      Finset.sum_congr rfl fun j _ => hfirst j
    _ = ∑ j : Fin 4, ∑ k : Fin 4, coeff j k • C (e j) (A (e k)) := Finset.sum_comm
    _ = _ := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [hsecond j, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [hskew j k, neg_smul]

private theorem negative_clifford_local_smooth (a : M)
    (Y : ∀ y : M, TangentSpace I y) (ψ : ∀ y, s.spinorCore.Fiber y)
    (hY : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun y => TotalSpace.mk' F y (Y y)) (s.smoothFrameLiftCover.cover a))
    (hψ : ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞
      (fun y => TotalSpace.mk' S y (ψ y)) (s.smoothFrameLiftCover.cover a)) :
    ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞
      (fun y => TotalSpace.mk' S y (s.tangentCliffordFiber y (Y y) (ψ y)))
      (s.smoothFrameLiftCover.cover a) := by
  let U := s.smoothFrameLiftCover.cover a
  have hYU := hY.comp_contMDiff contMDiff_subtype_val (fun z : U => z.property)
  have hψU := hψ.comp_contMDiff contMDiff_subtype_val (fun z : U => z.property)
  have h := s.contMDiff_tangentSymbol_apply (fun z : U => z.val)
    (fun z => Y z.val) (fun z => ψ z.val) hYU hψU
  have hpositive : ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞
      (fun y => TotalSpace.mk' S y (s.tangentSymbolFiber y (Y y) (ψ y))) U := by
    intro y hy
    exact ((contMDiffAt_subtype_iff (x := (⟨y, hy⟩ : U))).mp
      (h ⟨y, hy⟩)).contMDiffWithinAt
  exact contMDiffOn_complex_smul_section (IB := I) (F := S)
    (E := s.spinorCore.Fiber) (contMDiffOn_const (c := -Complex.I)) hpositive

/-- The derivative of the SAME original Dirac operator is the Clifford
contraction of the corrected Hessian. Actual derivatives of the principal
frame cancel by metric compatibility; they are never assumed to vanish. -/
theorem spinConnection_spinorDirac_inChart (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (ψ y)))
    (a x : M) (hx : x ∈ s.smoothFrameLiftCover.cover a) (v : TangentSpace I x) :
    s.spinConnection (s.spinorDirac ψ) x v = ∑ j : Fin 4,
      s.tangentCliffordFiber x (s.smoothFrameLiftCover.frameColumn a j x)
        (s.spinConnectionHessian ψ hψ x (s.smoothFrameLiftCover.frameColumn a j x) v) := by
  let c := s.smoothFrameLiftCover
  let U := c.cover a
  have hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] S)) ∞
      (fun y => TotalSpace.mk' (F →L[ℝ] S) y (s.spinConnection ψ y)) := by
    rw [← contMDiffOn_univ]
    exact s.spinConnection_contMDiff.contMDiff.contMDiff (by simpa using hψ.contMDiffOn)
  let V : Fin 4 → ∀ y, s.spinorCore.Fiber y := fun j y =>
    s.spinConnection ψ y (c.frameColumn a j y)
  let P : Fin 4 → ∀ y, s.spinorCore.Fiber y := fun j y =>
    s.tangentCliffordFiber y (c.frameColumn a j y) (V j y)
  have hE (j : Fin 4) := ((c.contMDiffOn_frameColumn a j).contMDiffAt
    (U.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
  have hV (j : Fin 4) := ((hA.contMDiffOn.clm_bundle_apply
    (c.contMDiffOn_frameColumn a j)).contMDiffAt (U.isOpen.mem_nhds hx)).mdifferentiableAt
      (by simp)
  have hP (j : Fin 4) : MDifferentiableAt I (I.prod 𝓘(ℝ, S))
      (fun y => TotalSpace.mk' S y (P j y)) x :=
    ((s.negative_clifford_local_smooth a (c.frameColumn a j) (V j)
      (c.contMDiffOn_frameColumn a j) (hA.contMDiffOn.clm_bundle_apply
        (c.contMDiffOn_frameColumn a j))).contMDiffAt (U.isOpen.mem_nhds hx)).mdifferentiableAt
          (by simp)
  have hsum : MDifferentiableAt I (I.prod 𝓘(ℝ, S))
      (fun y => TotalSpace.mk' S y ((∑ j : Fin 4, P j) y)) x := by
    simpa only [Finset.sum_apply] using
      MDifferentiableAt.sum_section (t := P) (s := Finset.univ) (fun j _ => hP j)
  have heq : (s.spinorDirac ψ) =ᶠ[𝓝 x] (∑ j : Fin 4, P j) :=
    Filter.eventuallyEq_of_mem (U.isOpen.mem_nhds hx) fun y hy => by
      exact (s.spinorDirac_inChart a y hy ψ).trans (Finset.sum_apply y Finset.univ P).symm
  have hderiv := s.spinConnection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (((s.contMDiff_spinorDirac ψ hψ) x).mdifferentiableAt (by simp)) hsum
    Filter.univ_mem heq
  have hsumDeriv := Manifold.covariantDerivative_sum (s := Finset.univ) (τ := P)
    s.spinConnection.isCovariantDerivativeOnUniv (Set.mem_univ x) (fun j _ => hP j)
  change s.spinConnection (∑ j : Fin 4, P j) x = ∑ j : Fin 4, s.spinConnection (P j) x
    at hsumDeriv
  rw [hderiv, hsumDeriv]
  simp only [sum_apply]
  have hterm (j : Fin 4) : s.spinConnection (P j) x v =
      s.tangentCliffordFiber x (s.tangentMetricConnection (c.frameColumn a j) x v) (V j x) +
        s.tangentCliffordFiber x (c.frameColumn a j x) (s.spinConnection (V j) x v) :=
    s.spinConnection_tangentClifford x (c.frameColumn a j) (V j) (hE j) (hV j) v
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  have hc := s.clifford_frame_derivative_cancel a x hx v (s.spinConnection ψ x)
  change (∑ j : Fin 4, s.tangentCliffordFiber x
    (s.tangentMetricConnection (c.frameColumn a j) x v) (V j x)) = _ at hc
  rw [hc]
  have hH (j : Fin 4) : s.tangentCliffordFiber x (c.frameColumn a j x)
      (s.spinConnectionHessian ψ hψ x (c.frameColumn a j x) v) =
      s.tangentCliffordFiber x (c.frameColumn a j x) (s.spinConnection (V j) x v) -
        s.tangentCliffordFiber x (c.frameColumn a j x)
          (s.spinConnection ψ x (s.tangentMetricConnection (c.frameColumn a j) x v)) := by
    rw [s.spinConnectionHessian_apply ψ hψ x (c.frameColumn a j) (hE j) v, map_sub]
  change _ = ∑ j : Fin 4, s.tangentCliffordFiber x (c.frameColumn a j x)
    (s.spinConnectionHessian ψ hψ x (c.frameColumn a j x) v)
  rw [Finset.sum_congr rfl (fun j _ => hH j)]
  rw [Finset.sum_sub_distrib]
  abel

end Smoothability.TangentSpinLift
