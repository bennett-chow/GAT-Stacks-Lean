/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorCurrentRegularity
public import Smoothability.Topology.TangentMetricTrace
public import Smoothability.Topology.TangentSpinConnectionHermitian

/-! # Divergence of the original Clifford pairing current -/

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

local instance currentDivergenceAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance currentDivergenceSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance currentDivergenceBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance currentDivergenceVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance currentDivergenceSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

private theorem current_positive (x : M) (v : TangentSpace I x)
    (ψ φ : s.spinorCore.Fiber x) :
    s.spinorCliffordCurrent x ψ φ v =
      Complex.I * s.spinorHermitianFiber x (s.tangentSymbolFiber x v ψ) φ := by
  change PositiveCliffordQuaternionic.spinorHermitian
      ((-Complex.I) • (id (α := S) (s.tangentSymbolFiber x v ψ))) (id (α := S) φ) = _
  rw [PositiveCliffordQuaternionic.spinorHermitian.map_smulₛₗ, LinearMap.smul_apply]
  simp only [map_neg, Complex.conj_I, neg_neg, smul_eq_mul]
  rfl

private theorem frame_symbol_smooth (a x : M) (hx : x ∈ s.smoothFrameLiftCover.cover a)
    (j : Fin 4) (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (ψ y))) :
    ContMDiffAt I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y
      (s.tangentSymbolFiber y (s.smoothFrameLiftCover.frameColumn a j y) (ψ y))) x := by
  let c := s.smoothFrameLiftCover
  let U := c.cover a
  have hY := (c.contMDiffOn_frameColumn a j).comp_contMDiff
    contMDiff_subtype_val (fun z : U => z.property)
  have h := s.contMDiff_tangentSymbol_apply (fun z : U => z.val)
    (fun z => c.frameColumn a j z.val) (fun z => ψ z.val) hY
    (hψ.comp contMDiff_subtype_val)
  exact (contMDiffAt_subtype_iff (x := (⟨x, hx⟩ : U))).mp (h ⟨x, hx⟩)

private theorem current_derivative (L : ℂ →L[ℝ] ℝ) (x : M)
    (Y : ∀ y, TangentSpace I y) (ψ φ : ∀ y, s.spinorCore.Fiber y)
    (hY : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y => TotalSpace.mk' F y (Y y)) x)
    (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, S))
      (fun y => TotalSpace.mk' S y (ψ y)) x)
    (hφ : ContMDiffAt I (I.prod 𝓘(ℝ, S)) ∞
      (fun y => TotalSpace.mk' S y (φ y)) x)
    (hB : ContMDiffAt I (I.prod 𝓘(ℝ, S)) ∞
      (fun y => TotalSpace.mk' S y (s.tangentSymbolFiber y (Y y) (ψ y))) x)
    (v : TangentSpace I x) :
    mvfderiv I (fun y => L (s.spinorCliffordCurrent y (ψ y) (φ y) (Y y))) x v =
      L (s.spinorCliffordCurrent x (ψ x) (φ x) (s.tangentMetricConnection Y x v)) +
        L (s.spinorCliffordCurrent x (s.spinConnection ψ x v) (φ x) (Y x)) +
        L (s.spinorCliffordCurrent x (ψ x) (s.spinConnection φ x v) (Y x)) := by
  let Bψ := fun y => s.tangentSymbolFiber y (Y y) (ψ y)
  let t := fun y => s.spinorHermitianFiber y (Bψ y) (φ y)
  let A : ℂ →L[ℝ] ℝ :=
    L.comp ((Complex.I • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)
  have ht := (s.contMDiffAt_spinorHermitianFiber Bψ φ x hB hφ).mdifferentiableAt (by simp)
  have hd := mvfderiv_comp_apply_of_differentiableAt A.differentiableAt ht v
  rw [A.hasFDerivAt.fderiv] at hd
  change mvfderiv I (fun y => A (t y)) x v = A (mvfderiv I t x v) at hd
  have hfun : (fun y => L (s.spinorCliffordCurrent y (ψ y) (φ y) (Y y))) =
      (fun y => A (t y)) := by
    funext y
    exact congrArg L (s.current_positive y (Y y) (ψ y) (φ y))
  rw [hfun, hd]
  have hp := s.spinConnection_hermitian x Bψ φ
    (hB.mdifferentiableAt (by simp)) (hφ.mdifferentiableAt (by simp)) v
  change mvfderiv I t x v = _ at hp
  rw [hp, s.spinConnection_tangentSymbol x Y ψ hY hψ v]
  simp only [map_add, LinearMap.add_apply, s.current_positive]
  rfl

private theorem current_covariant_frame (L : ℂ →L[ℝ] ℝ) (x : M)
    (ψ φ : ∀ y, s.spinorCore.Fiber y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (ψ y)))
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (φ y)))
    (j : Fin 4) (v : TangentSpace I x) :
    s.metric.inner x
      (s.tangentMetricConnection (fun y => s.spinorCurrentVector L y (ψ y) (φ y)) x v)
      (s.smoothFrameLiftCover.frameColumn x j x) =
      L (s.spinorCliffordCurrent x (s.spinConnection ψ x v) (φ x)
        (s.smoothFrameLiftCover.frameColumn x j x)) +
      L (s.spinorCliffordCurrent x (ψ x) (s.spinConnection φ x v)
        (s.smoothFrameLiftCover.frameColumn x j x)) := by
  let c := s.smoothFrameLiftCover
  let Y := c.frameColumn x j
  let J := fun y => s.spinorCurrentVector L y (ψ y) (φ y)
  have hx := c.mem_cover x
  have hY := ((c.contMDiffOn_frameColumn x j).contMDiffAt
    ((c.cover x).isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
  have hJ := (s.contMDiff_spinorCurrentVector L ψ φ hψ hφ x).mdifferentiableAt (by simp)
  have hm := s.tangentMetricConnection_metric x J Y hJ hY v
  have hfun : (fun y => s.metric.inner y (J y) (Y y)) =
      (fun y => L (s.spinorCliffordCurrent y (ψ y) (φ y) (Y y))) := by
    funext y
    exact s.spinorCurrentVector_inner L y (ψ y) (φ y) (Y y)
  rw [hfun] at hm
  rw [s.current_derivative L x Y ψ φ hY ((hψ x).mdifferentiableAt (by simp))
    (hφ x) (s.frame_symbol_smooth x x hx j ψ hψ) v] at hm
  have hc := s.spinorCurrentVector_inner L x (ψ x) (φ x)
    (s.tangentMetricConnection Y x v)
  change s.metric.inner x (J x) (s.tangentMetricConnection Y x v) =
    L (s.spinorCliffordCurrent x (ψ x) (φ x) (s.tangentMetricConnection Y x v)) at hc
  rw [hc] at hm
  change s.metric.inner x (s.tangentMetricConnection J x v) (Y x) = _
  linarith

/-- The trace of the SAME metric connection on the actual current is the
original Dirac pairing difference. No normal-frame or analytic hypothesis is assumed. -/
theorem trace_spinorCurrentVector (L : ℂ →L[ℝ] ℝ) (x : M)
    (ψ φ : ∀ y, s.spinorCore.Fiber y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (ψ y)))
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (φ y))) :
    LinearMap.trace ℝ (TangentSpace I x)
      (s.tangentMetricConnection (fun y => s.spinorCurrentVector L y (ψ y) (φ y)) x).toLinearMap =
      L (s.spinorHermitianFiber x (s.spinorDirac ψ x) (φ x) -
        s.spinorHermitianFiber x (ψ x) (s.spinorDirac φ x)) := by
  let c := s.smoothFrameLiftCover
  let hx := c.mem_cover x
  let e := s.projectedFrameAt (c.localSection x ⟨x, hx⟩) x (c.localSection_proj x ⟨x, hx⟩)
  let J := fun y => s.spinorCurrentVector L y (ψ y) (φ y)
  have hf (i : Fin 4) : e (Pi.single i 1) = c.frameColumn x i x :=
    (c.frameColumn_on x i x hx).symm
  rw [s.tangentMetric_trace_in_frame x _ e]
  simp only [hf]
  rw [s.spinorDirac_inChart x x hx ψ, s.spinorDirac_inChart x x hx φ]
  simp only [map_sub, map_sum, LinearMap.sum_apply, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hc := s.current_covariant_frame L x ψ φ hψ hφ i (c.frameColumn x i x)
  refine hc.trans ?_
  change L (s.spinorHermitianFiber x
      (s.tangentCliffordFiber x (c.frameColumn x i x)
        (s.spinConnection ψ x (c.frameColumn x i x))) (φ x)) +
    L (s.spinorHermitianFiber x (s.tangentCliffordFiber x (c.frameColumn x i x) (ψ x))
      (s.spinConnection φ x (c.frameColumn x i x))) = _
  rw [s.spinorHermitianFiber_tangentCliffordFiber x (c.frameColumn x i x) (ψ x), map_neg]
  rfl

/-- Divergence for EXACTLY the original metric, applied to its constructed
current. Its two components therefore give the full complex Green integrand. -/
theorem divergence_spinorCurrentVector (L : ℂ →L[ℝ] ℝ) (x : M)
    (ψ φ : ∀ y, s.spinorCore.Fiber y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (ψ y)))
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (φ y))) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    TauCeti.Manifold.divergence I (fun y => s.spinorCurrentVector L y (ψ y) (φ y)) x =
      L (s.spinorHermitianFiber x (s.spinorDirac ψ x) (φ x) -
        s.spinorHermitianFiber x (ψ x) (s.spinorDirac φ x)) := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  change TauCeti.Manifold.divergence I
    (fun y => s.spinorCurrentVector L y (ψ y) (φ y)) x = _
  rw [TauCeti.Manifold.divergence_def]
  exact s.trace_spinorCurrentVector L x ψ φ hψ hφ

end Smoothability.TangentSpinLift
