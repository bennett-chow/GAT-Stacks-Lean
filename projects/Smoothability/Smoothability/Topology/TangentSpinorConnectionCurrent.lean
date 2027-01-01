/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorHermitianRegularity
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Riesz

/-! # The original metric current for the full spin connection pairing -/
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
local instance connectionCurrentAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance connectionCurrentSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance connectionCurrentBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance connectionCurrentVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance connectionCurrentSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

/-- The actual original metric dual of the full covector pairing H(psi,A(v)). -/
@[expose] def spinorConnectionCurrentVector (L : ℂ →L[ℝ] ℝ) (x : M)
    (ψ : s.spinorCore.Fiber x) (A : TangentSpace I x →L[ℝ] s.spinorCore.Fiber x) :
    TangentSpace I x := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ F (TangentSpace I) x
  exact Riemannian.Tensor.rieszDual x
    (L.toLinearMap.comp (((s.spinorHermitianFiber x ψ).restrictScalars ℝ).comp
      A.toLinearMap)).toContinuousLinearMap

/-- Duality is derived for every original tangent vector using the same metric. -/
theorem spinorConnectionCurrentVector_inner (L : ℂ →L[ℝ] ℝ) (x : M)
    (ψ : s.spinorCore.Fiber x) (A : TangentSpace I x →L[ℝ] s.spinorCore.Fiber x)
    (v : TangentSpace I x) :
    s.metric.inner x (s.spinorConnectionCurrentVector L x ψ A) v =
      L (s.spinorHermitianFiber x ψ (A v)) := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ F (TangentSpace I) x
  exact Riemannian.Tensor.inner_rieszDual
    (L.toLinearMap.comp (((s.spinorHermitianFiber x ψ).restrictScalars ℝ).comp
      A.toLinearMap)).toContinuousLinearMap v

/-- Native smoothness of both original inputs gives a native smooth metric
current, proved in genuine original local frames. -/
theorem contMDiff_spinorConnectionCurrentVector (L : ℂ →L[ℝ] ℝ)
    (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (ψ y)))
    (A : ∀ y, TangentSpace I y →L[ℝ] s.spinorCore.Fiber y)
    (hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] S)) ∞
      (fun y => TotalSpace.mk' (F →L[ℝ] S) y (A y))) :
    ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun y => TotalSpace.mk' F y (s.spinorConnectionCurrentVector L y (ψ y) (A y))) := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  let _ (y : M) : FiniteDimensional ℝ (TangentSpace I y) :=
    VectorBundle.finiteDimensional ℝ F (TangentSpace I) y
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let Φ : ∀ y, TangentSpace I y →L[ℝ] ℝ := fun y =>
    (L.toLinearMap.comp (((s.spinorHermitianFiber y (ψ y)).restrictScalars ℝ).comp
      (A y).toLinearMap)).toContinuousLinearMap
  intro x
  change ContMDiffAt I (I.prod 𝓘(ℝ, F)) ∞
    (fun y => TotalSpace.mk' F y (Riemannian.Tensor.rieszDual y (Φ y))) x
  apply Riemannian.Tensor.contMDiffAt_rieszDual x (mem_chart_source H x)
  intro j
  let Y := Riemannian.Tensor.chartLocalFrame (I := I) x j
  have hY : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun y => TotalSpace.mk' F y (Y y)) (chartAt H x).source := by
    have h := Riemannian.Tensor.contMDiffOn_chartLocalFrame (I := I) (n := ∞) x j
    rw [TangentBundle.trivializationAt_baseSet] at h
    exact h
  have hAY := hA.contMDiffOn.clm_bundle_apply hY
  have hAYx := hAY.contMDiffAt ((chartAt H x).open_source.mem_nhds (mem_chart_source H x))
  exact L.contDiff.comp_contMDiffAt
    (s.contMDiffAt_spinorHermitianFiber ψ (fun y => A y (Y y)) x (hψ x) hAYx)

end Smoothability.TangentSpinLift
