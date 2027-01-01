/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorConnectionCurrent
public import Smoothability.Topology.TangentSpinorRoughLaplacian
public import Smoothability.Topology.TangentSpinorGradient
public import Smoothability.Topology.TangentMetricTrace
public import Smoothability.Topology.TangentSpinConnectionHermitian

/-! # Divergence of the original full-connection pairing current -/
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
local instance connectionDivAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance connectionDivSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance connectionDivBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance connectionDivVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance connectionDivSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

private theorem connection_current_covariant_frame (L : ℂ →L[ℝ] ℝ) (x : M)
    (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (ψ y)))
    (A : ∀ y, TangentSpace I y →L[ℝ] s.spinorCore.Fiber y)
    (hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] S)) ∞
      (fun y => TotalSpace.mk' (F →L[ℝ] S) y (A y)))
    (j : Fin 4) (v : TangentSpace I x) :
    s.metric.inner x
      (s.tangentMetricConnection
        (fun y => s.spinorConnectionCurrentVector L y (ψ y) (A y)) x v)
      (s.smoothFrameLiftCover.frameColumn x j x) =
      L (s.spinorHermitianFiber x (s.spinConnection ψ x v)
        (A x (s.smoothFrameLiftCover.frameColumn x j x))) +
      L (s.spinorHermitianFiber x (ψ x)
        (s.spinConnectionHomAt A x ((hA x).mdifferentiableAt (by simp))
          (s.smoothFrameLiftCover.frameColumn x j x) v)) := by
  let c := s.smoothFrameLiftCover
  let Y := c.frameColumn x j
  let J := fun y => s.spinorConnectionCurrentVector L y (ψ y) (A y)
  have hYsmooth := (c.contMDiffOn_frameColumn x j).contMDiffAt
    ((c.cover x).isOpen.mem_nhds (c.mem_cover x))
  have hY := hYsmooth.mdifferentiableAt (by simp)
  have hAY := (hA x).clm_bundle_apply hYsmooth
  have hJ := (s.contMDiff_spinorConnectionCurrentVector L ψ hψ A hA x).mdifferentiableAt
    (by simp)
  have hm := s.tangentMetricConnection_metric x J Y hJ hY v
  have hfun : (fun y => s.metric.inner y (J y) (Y y)) =
      (fun y => L (s.spinorHermitianFiber y (ψ y) (A y (Y y)))) := by
    funext y
    exact s.spinorConnectionCurrentVector_inner L y (ψ y) (A y) (Y y)
  rw [hfun] at hm
  have hd := mvfderiv_comp_apply_of_differentiableAt L.differentiableAt
    ((s.contMDiffAt_spinorHermitianFiber ψ (fun y => A y (Y y)) x
      (hψ x) hAY).mdifferentiableAt (by simp)) v
  rw [L.hasFDerivAt.fderiv] at hd
  change mvfderiv I (fun y => L (s.spinorHermitianFiber y (ψ y) (A y (Y y)))) x v =
    L (mvfderiv I (fun y => s.spinorHermitianFiber y (ψ y) (A y (Y y))) x v) at hd
  rw [hd, s.spinConnection_hermitian x ψ (fun y => A y (Y y))
    ((hψ x).mdifferentiableAt (by simp)) (hAY.mdifferentiableAt (by simp)) v] at hm
  have hc := s.spinorConnectionCurrentVector_inner L x (ψ x) (A x)
    (s.tangentMetricConnection Y x v)
  change s.metric.inner x (J x) (s.tangentMetricConnection Y x v) = _ at hc
  rw [hc, map_add] at hm
  rw [s.spinConnectionHomAt_apply A x _ Y hY v, map_sub, map_sub]
  change s.metric.inner x (s.tangentMetricConnection J x v) (Y x) = _
  linarith

/-- The original metric trace produces the full derivative pairing minus the
actual rough-Laplacian pairing. No normal frame or analytic premise is used. -/
theorem trace_spinorConnectionCurrentVector (L : ℂ →L[ℝ] ℝ) (x : M)
    (ψ φ : ∀ y, s.spinorCore.Fiber y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (ψ y)))
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (φ y))) :
    LinearMap.trace ℝ (TangentSpace I x)
      (s.tangentMetricConnection
        (fun y => s.spinorConnectionCurrentVector L y (ψ y) (s.spinConnection φ y)) x).toLinearMap =
      L (s.spinorGradientHermitian ψ φ x -
        s.spinorHermitianFiber x (ψ x) (s.spinorRoughLaplacian φ hφ x)) := by
  have hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] S)) ∞
      (fun y => TotalSpace.mk' (F →L[ℝ] S) y (s.spinConnection φ y)) := by
    rw [← contMDiffOn_univ]
    exact s.spinConnection_contMDiff.contMDiff.contMDiff (by simpa using hφ.contMDiffOn)
  let c := s.smoothFrameLiftCover
  let hx := c.mem_cover x
  let e := s.projectedFrameAt (c.localSection x ⟨x, hx⟩) x (c.localSection_proj x ⟨x, hx⟩)
  have hf (i : Fin 4) : e (Pi.single i 1) = c.frameColumn x i x :=
    (c.frameColumn_on x i x hx).symm
  have hP : s.spinorRoughLaplacian φ hφ x =
      -∑ i : Fin 4, s.spinConnectionHomAt (s.spinConnection φ) x
        ((hA x).mdifferentiableAt (by simp))
        (c.frameColumn x i x) (c.frameColumn x i x) := by
    change s.spinorCovectorCodifferential (s.spinConnection φ) hA x = _
    rw [s.spinorCovectorCodifferential_in_frame _ hA x e]
    simp only [hf]
  rw [s.tangentMetric_trace_in_frame x _ e]
  simp only [hf]
  rw [s.spinorGradientHermitian_inChart x x hx ψ φ, hP]
  simp only [map_neg, sub_neg_eq_add, map_add, map_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact s.connection_current_covariant_frame L x ψ hψ (s.spinConnection φ) hA i
    (c.frameColumn x i x)

/-- Divergence uses exactly the original metric and the constructed full
connection current, retaining the actual smooth rough-Laplacian output. -/
theorem divergence_spinorConnectionCurrentVector (L : ℂ →L[ℝ] ℝ) (x : M)
    (ψ φ : ∀ y, s.spinorCore.Fiber y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (ψ y)))
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (φ y))) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    TauCeti.Manifold.divergence I
      (fun y => s.spinorConnectionCurrentVector L y (ψ y) (s.spinConnection φ y)) x =
      L (s.spinorGradientHermitian ψ φ x -
        s.spinorHermitianFiber x (ψ x) (s.spinorRoughLaplacian φ hφ x)) := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  change TauCeti.Manifold.divergence I
    (fun y => s.spinorConnectionCurrentVector L y (ψ y) (s.spinConnection φ y)) x = _
  rw [TauCeti.Manifold.divergence_def]
  exact s.trace_spinorConnectionCurrentVector L x ψ φ hψ hφ

end Smoothability.TangentSpinLift
