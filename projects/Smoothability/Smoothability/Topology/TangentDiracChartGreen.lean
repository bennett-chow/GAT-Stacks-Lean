/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorL2Localization
public import Smoothability.Topology.TangentSpinorWeightedCoordinateLp
public import Smoothability.LinearAlgebra.SpinorHermitianPairing
public import Smoothability.Topology.RiemannianChartComplexIntegral
public import Smoothability.Topology.TangentSpinorL2ChartPairing
public import Smoothability.Topology.TangentSpinorCoordinateTestDirac
public import Smoothability.Topology.TangentSpinorH1Completion
public import Mathlib.MeasureTheory.Function.Holder

public import Smoothability.Topology.TangentSpinorDiracTestPairing
public import Smoothability.Topology.TangentSpinorH1Green

/-! # Weighted local Green identity for the original chart Dirac operator -/

public section
noncomputable section
open Bundle TauCeti MeasureTheory Set
open scoped Manifold ContDiff Topology ENNReal ComplexConjugate
namespace Smoothability.TangentSpinLift
open PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [BoundarylessManifold I M] (s : TangentSpinLift I M)
local instance chartGreenAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance chartGreenSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance chartGreenBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance chartGreenVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance chartGreenSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance chartGreenMem (a : M) :
    MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold spinorConnectionChart
  infer_instance
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- The ORIGINAL global Green identity descends to genuine compact model
tests, with the SAME density and Haar measure. Both integrability conclusions
are proved; no formal-transpose or coefficient compatibility is assumed. -/
theorem integral_spinorDiracChartOperator_green_on (a b : M) (K : Set M)
    (hK : IsCompact K) (ha : K ⊆ (trivializationAt F (TangentSpace I) a).baseSet)
    (hb : K ⊆ s.smoothFrameLiftCover.cover b) (Ω : TopologicalSpace.Opens F)
    (hΩK : (Ω : Set F) ⊆ (extChartAt I a) '' K)
    (hΩ : (Ω : Set F) ⊆ interior (extChartAt I a).target)
    (φ θ : F → S) (hφ : ContDiff ℝ ∞ φ) (hθ : ContDiff ℝ ∞ θ)
    (hcφ : HasCompactSupport φ) (hcθ : HasCompactSupport θ)
    (hsφ : tsupport φ ⊆ Ω) (hsθ : tsupport θ ⊆ Ω) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    let μ := (Module.finBasis ℝ F).addHaar.restrict Ω
    let δ := fun y => chartVolumeDensity (I := I) a ((extChartAt I a).symm y)
    Integrable (fun y => (δ y : ℂ) * spinorHermitian
      (s.spinorDiracChartOperator a b φ y) (θ y)) μ ∧
    Integrable (fun y => (δ y : ℂ) * spinorHermitian
      (φ y) (s.spinorDiracChartOperator a b θ y)) μ ∧
    (∫ y, (δ y : ℂ) * spinorHermitian
      (s.spinorDiracChartOperator a b φ y) (θ y) ∂μ) =
      ∫ y, (δ y : ℂ) * spinorHermitian
        (φ y) (s.spinorDiracChartOperator a b θ y) ∂μ := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  let χ := extChartAt I a
  let μ := (Module.finBasis ℝ F).addHaar.restrict Ω
  let δ := fun y => chartVolumeDensity (I := I) a (χ.symm y)
  let f := fun y => (δ y : ℂ) * spinorHermitian
    (s.spinorDiracChartOperator a b φ y) (θ y)
  let g := fun y => (δ y : ℂ) * spinorHermitian
    (s.spinorDiracChartOperator a b θ y) (φ y)
  let r := fun y => (δ y : ℂ) * spinorHermitian
    (φ y) (s.spinorDiracChartOperator a b θ y)
  obtain ⟨A, hA, htest⟩ := s.exists_spinorL2_coordinateLocalization_with_dirac_tests
    a b K hK ha hb Ω hΩK hΩ
  obtain ⟨ψφ, hψφ, _, _, hpφ⟩ := htest φ hφ hcφ hsφ
  obtain ⟨ψθ, hψθ, _, _, hpθ⟩ := htest θ hθ hcθ hsθ
  have hnative (ψ : s.SmoothSpinorH1) (η : F → S)
      (hq : ∀ x ∈ χ.source,
        (s.spinorConnectionChart b).continuousLinearMapAt ℝ x (s.toH1SpinorSection ψ x) =
          η (χ x)) :
      A (s.spinorH1ToL2 (s.spinorH1Embedding ψ)) =ᵐ[μ] η := by
    rw [s.spinorH1ToL2_embedding]
    filter_upwards [hA (s.smoothSpinorH1ToL2 ψ),
      ae_restrict_mem Ω.isOpen.measurableSet] with y hy hyΩ
    have hyt := interior_subset (hΩ hyΩ)
    change A (s.spinorL2Embedding (s.smoothSpinorH1ToL2 ψ)) y = η y
    rw [hy]
    change (s.spinorConnectionChart b).continuousLinearMapAt ℝ (χ.symm y)
      (s.toH1SpinorSection ψ (χ.symm y)) = η y
    rw [hq (χ.symm y) (χ.map_target hyt), χ.right_inv hyt]
  have hφA := hnative ψφ φ hψφ
  have hθA := hnative ψθ θ hψθ
  have hfAE : (fun y => (δ y : ℂ) * spinorHermitian
      (s.spinorDiracChartOperator a b φ y)
        (A (s.spinorH1ToL2 (s.spinorH1Embedding ψθ)) y)) =ᵐ[μ] f := by
    filter_upwards [hθA] with y hy
    exact congrArg (fun z => (δ y : ℂ) * spinorHermitian
      (s.spinorDiracChartOperator a b φ y) z) hy
  have hgAE : (fun y => (δ y : ℂ) * spinorHermitian
      (s.spinorDiracChartOperator a b θ y)
        (A (s.spinorH1ToL2 (s.spinorH1Embedding ψφ)) y)) =ᵐ[μ] g := by
    filter_upwards [hφA] with y hy
    exact congrArg (fun z => (δ y : ℂ) * spinorHermitian
      (s.spinorDiracChartOperator a b θ y) z) hy
  obtain ⟨hfi, hf⟩ := hpφ (s.spinorH1ToL2 (s.spinorH1Embedding ψθ))
  obtain ⟨hgi, hg⟩ := hpθ (s.spinorH1ToL2 (s.spinorH1Embedding ψφ))
  have hfc : Integrable f μ := hfi.congr hfAE
  have hgc : Integrable g μ := hgi.congr hgAE
  have hr (y : F) : r y = conj (g y) := by
    dsimp only [r, g]
    rw [map_mul, Complex.conj_ofReal, ← spinorHermitian_symm]
  have hrc : Integrable r μ := by
    have hconj : Integrable (fun y => conj (g y)) μ :=
      Complex.conjCLE.toContinuousLinearMap.integrable_comp hgc
    exact hconj.congr (Filter.Eventually.of_forall fun y => (hr y).symm)
  have hfg : (∫ y, f y ∂μ) = conj (∫ y, g y ∂μ) := by
    rw [← integral_congr_ae hfAE, ← integral_congr_ae hgAE, ← hf, ← hg]
    rw [s.spinorH1Dirac_green]
    exact (inner_conj_symm _ _).symm
  refine ⟨hfc, hrc, ?_⟩
  change (∫ y, f y ∂μ) = ∫ y, r y ∂μ
  simp_rw [hr]
  rw [integral_conj]
  exact hfg

end Smoothability.TangentSpinLift
