/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorCurrentDual
public import Smoothability.Topology.TangentSpinorHermitianRegularity
public import Smoothability.Topology.TangentSymbolSmooth

/-! # Native smoothness of the original metric current -/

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

local instance currentRegularityAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance currentRegularitySMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance currentRegularityBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance currentRegularityVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance currentRegularitySmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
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

/-- Smooth native spinor sections have a smooth current in the ORIGINAL tangent
bundle. Its metric duality and smoothness are derived, not assumed. -/
theorem contMDiff_spinorCurrentVector (L : ℂ →L[ℝ] ℝ)
    (ψ φ : ∀ y, s.spinorCore.Fiber y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (ψ y)))
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (φ y))) :
    ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun y => TotalSpace.mk' F y (s.spinorCurrentVector L y (ψ y) (φ y))) := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  let _ (y : M) : FiniteDimensional ℝ (TangentSpace I y) :=
    VectorBundle.finiteDimensional ℝ F (TangentSpace I) y
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let Φ : ∀ y, TangentSpace I y →L[ℝ] ℝ := fun y =>
    (L.toLinearMap.comp (s.spinorCliffordCurrent y (ψ y) (φ y))).toContinuousLinearMap
  intro x
  change ContMDiffAt I (I.prod 𝓘(ℝ, F)) ∞
    (fun y => TotalSpace.mk' F y (Riemannian.Tensor.rieszDual y (Φ y))) x
  apply Riemannian.Tensor.contMDiffAt_rieszDual x (mem_chart_source H x)
  intro j
  let U : TopologicalSpace.Opens M := ⟨(chartAt H x).source, (chartAt H x).open_source⟩
  let Y := Riemannian.Tensor.chartLocalFrame (I := I) x j
  have hY : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun y => TotalSpace.mk' F y (Y y)) U := by
    have h := Riemannian.Tensor.contMDiffOn_chartLocalFrame (I := I) (n := ∞) x j
    rw [TangentBundle.trivializationAt_baseSet] at h
    exact h
  have hYU := hY.comp_contMDiff contMDiff_subtype_val (fun z : U => z.property)
  have hB := s.contMDiff_tangentSymbol_apply (fun z : U => z.val)
    (fun z => Y z.val) (fun z => ψ z.val) hYU (hψ.comp contMDiff_subtype_val)
  have hx : x ∈ U := mem_chart_source H x
  have hBx : ContMDiffAt I (I.prod 𝓘(ℝ, S)) ∞
      (fun y => TotalSpace.mk' S y (s.tangentSymbolFiber y (Y y) (ψ y))) x :=
    (contMDiffAt_subtype_iff (x := (⟨x, hx⟩ : U))).mp (hB ⟨x, hx⟩)
  have hpair := s.contMDiffAt_spinorHermitianFiber
    (fun y => s.tangentSymbolFiber y (Y y) (ψ y)) φ x hBx (hφ x)
  let A : ℂ →L[ℝ] ℝ :=
    L.comp ((Complex.I • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)
  have hL := A.contDiff.comp_contMDiffAt hpair
  apply hL.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun y =>
    congrArg L (s.current_positive y (Y y) (ψ y) (φ y))

end Smoothability.TangentSpinLift
