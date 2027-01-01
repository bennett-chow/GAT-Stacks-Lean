/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorIntegral
public import Smoothability.Topology.TangentMetricGlobalDivergence
public import Smoothability.Topology.TangentSpinConnectionRegularity
public import Smoothability.Topology.TangentSpinConnectionHermitian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity

/-! # Directional integration by parts for the original metric spin connection -/
public section
noncomputable section
open Bundle TauCeti TauCeti.Manifold MeasureTheory
open scoped Manifold ContDiff Topology
namespace Smoothability.TangentSpinLift
local notation "S" => Fin 4 → ℂ
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)
local instance directionalAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance directionalSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance directionalBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance directionalVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance directionalSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

/-- The actual original connection has directional formal adjoint
`-nabla_Y-div(Y)` for the same Hermitian form and original metric volume. -/
theorem integral_spinConnection_directional_pairing
    [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [BoundarylessManifold I M] (Y : ∀ y : M, TangentSpace I y)
    (ψ φ : ∀ y, s.spinorCore.Fiber y)
    (hY : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (fun y => TotalSpace.mk' F y (Y y)))
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (ψ y)))
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (φ y))) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle F (TangentSpace I : M → Type) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    (∫ x, s.spinorHermitianFiber x (s.spinConnection ψ x (Y x)) (φ x) ∂s.metricVolume) =
      ∫ x, s.spinorHermitianFiber x (ψ x)
        (-s.spinConnection φ x (Y x) - (divergence I Y x : ℂ) • φ x) ∂s.metricVolume := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle F (TangentSpace I : M → Type) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let _ : CovariantDerivative.ContMDiffCovariantDerivative s.spinConnection ∞ :=
    s.spinConnection_contMDiff
  let μ := s.metricVolume
  let f := fun x => s.spinorHermitianFiber x (ψ x) (φ x)
  let a := fun x => s.spinorHermitianFiber x (s.spinConnection ψ x (Y x)) (φ x)
  let b := fun x => s.spinorHermitianFiber x (ψ x) (s.spinConnection φ x (Y x))
  let d := fun x => (divergence I Y x : ℂ) * f x
  have hnablaψ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞
      (fun x => TotalSpace.mk' S x (s.spinConnection ψ x (Y x))) :=
    CovariantDerivative.contMDiff_apply s.spinConnection hY (by simpa using hψ)
  have hnablaφ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞
      (fun x => TotalSpace.mk' S x (s.spinConnection φ x (Y x))) :=
    CovariantDerivative.contMDiff_apply s.spinConnection hY (by simpa using hφ)
  have hf := s.contMDiff_spinorHermitianFiber ψ φ hψ hφ
  have ha := s.contMDiff_spinorHermitianFiber _ φ hnablaψ hφ
  have hb := s.contMDiff_spinorHermitianFiber ψ _ hψ hnablaφ
  have hdiv : ContMDiff I 𝓘(ℝ, ℝ) ∞ (divergence I Y) :=
    contMDiff_divergence (I := I) (n := ∞) (m := ∞) (k := ∞)
      (by simp) (by simp) (by simpa using hY)
  have hd : ContMDiff I 𝓘(ℝ, ℂ) ∞ d := by
    have hm : ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.1 * p.2) := contDiff_fst.mul contDiff_snd
    exact hm.comp_contMDiff ((Complex.ofRealCLM.contMDiff.comp hdiv).prodMk_space hf)
  have hia : Integrable a μ :=
    ha.continuous.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have hib : Integrable b μ :=
    hb.continuous.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have hid : Integrable d μ :=
    hd.continuous.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have hL (L : ℂ →L[ℝ] ℝ) : L (∫ x, a x + b x + d x ∂μ) = 0 := by
    rw [← L.integral_comp_comm (φ := fun x => a x + b x + d x) ((hia.add hib).add hid)]
    have hLf : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => L (f x)) :=
      L.contMDiff.comp hf
    have hfield : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
        (fun x => TotalSpace.mk' F x (L (f x) • Y x)) := hLf.smul_section hY
    calc
      (∫ x, L (a x + b x + d x) ∂μ) =
          ∫ x, divergence I (fun y => L (f y) • Y y) x ∂μ := by
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro x
        have hc := mvfderiv_comp_apply_of_differentiableAt L.differentiableAt
          (hf.mdifferentiable (by simp)).mdifferentiableAt (Y x)
        rw [L.hasFDerivAt.fderiv] at hc
        change mvfderiv I (fun y => L (f y)) x (Y x) = L (mvfderiv I f x (Y x)) at hc
        have hh := s.spinConnection_hermitian x ψ φ
          (hψ.mdifferentiable (by simp)).mdifferentiableAt
          (hφ.mdifferentiable (by simp)).mdifferentiableAt (Y x)
        change mvfderiv I f x (Y x) = a x + b x at hh
        have hprod := divergence_smul_function I (fun y => L (f y)) Y x
          (hLf.mdifferentiable (by simp)).mdifferentiableAt
          (hY.mdifferentiable (by simp)).mdifferentiableAt
        change divergence I (fun y => L (f y) • Y y) x =
          L (f x) * divergence I Y x + mvfderiv I (fun y => L (f y)) x (Y x) at hprod
        rw [hprod, hc, hh]
        have hscale : L (d x) = divergence I Y x * L (f x) := by
          change L ((divergence I Y x : ℂ) * f x) = _
          rw [← Complex.real_smul, L.map_smul]
          rfl
        simp only [map_add, hscale]
        ring
      _ = 0 := s.integral_divergence_eq_zero_of_compact _ hfield
  have hz : (∫ x, a x + b x + d x ∂μ) = 0 := by
    apply Complex.ext
    · exact hL Complex.reCLM
    · exact hL Complex.imCLM
  have hiab : Integrable (fun x => a x + b x) μ := hia.add hib
  rw [integral_add hiab hid, integral_add hia hib] at hz
  have he : (∫ x, a x ∂μ) = -(∫ x, b x ∂μ) - ∫ x, d x ∂μ := by
    linear_combination hz
  change (∫ x, a x ∂μ) = _
  have hinb : Integrable (fun x => -b x) μ := hib.neg
  rw [he, ← integral_neg, ← integral_sub hinb hid]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  change -b x - d x = s.spinorHermitianFiber x (ψ x)
    (-s.spinConnection φ x (Y x) - (divergence I Y x : ℂ) • φ x)
  rw [map_sub, map_neg, map_smul]
  rfl

end Smoothability.TangentSpinLift
