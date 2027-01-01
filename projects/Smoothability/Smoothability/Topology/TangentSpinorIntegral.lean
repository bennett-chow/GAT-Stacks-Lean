/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorHermitianRegularity
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Definiteness of the integrated original spinor form -/
public section
noncomputable section
open Bundle TauCeti MeasureTheory
open scoped Manifold ContDiff Topology
namespace Smoothability.TangentSpinLift
local notation "S" => Fin 4 → ℂ

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

local instance l2Add (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance l2SMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance l2Bundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance l2Vector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance l2Smooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
variable [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

/-- The volume of the original tangent metric, with its rank-derived dimension instance. -/
@[expose] def metricVolume : Measure M := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle F (TangentSpace I : M → Type) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  exact riemannianVolume I M

/-- This name is exactly the previous original volume under the same metric instances. -/
theorem metricVolume_eq_riemannianVolume :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle F (TangentSpace I : M → Type) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    s.metricVolume = riemannianVolume I M := rfl

instance metricVolume_isLocallyFiniteMeasure : IsLocallyFiniteMeasure s.metricVolume := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle F (TangentSpace I : M → Type) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  change IsLocallyFiniteMeasure (riemannianVolume I M)
  infer_instance

instance metricVolume_isOpenPosMeasure : Measure.IsOpenPosMeasure s.metricVolume := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle F (TangentSpace I : M → Type) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  change Measure.IsOpenPosMeasure (riemannianVolume I M)
  infer_instance

variable [CompactSpace M]

/-- Integrability uses the actual smooth bundle form and original metric volume. -/
theorem integrable_spinorHermitianFiber (ψ φ : ∀ y, s.spinorCore.Fiber y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (ψ y)))
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (φ y))) :
    Integrable (fun x => s.spinorHermitianFiber x (ψ x) (φ x)) s.metricVolume :=
  (s.contMDiff_spinorHermitianFiber ψ φ hψ hφ).continuous.integrable_of_hasCompactSupport
    (isClosed_tsupport _).isCompact

/-- A nonzero original smooth section has strictly positive integrated self-pairing. -/
theorem integral_spinorHermitianFiber_self_pos (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (ψ y)))
    {x : M} (hx : ψ x ≠ 0) :
    0 < (∫ y, s.spinorHermitianFiber y (ψ y) (ψ y) ∂s.metricVolume).re := by
  let f := fun y => s.spinorHermitianFiber y (ψ y) (ψ y)
  have hc : Continuous f := (s.contMDiff_spinorHermitianFiber ψ ψ hψ hψ).continuous
  have hf : Integrable f s.metricVolume := s.integrable_spinorHermitianFiber ψ ψ hψ hψ
  have hn : ∀ y, 0 ≤ (f y).re := by
    intro y
    by_cases hy : ψ y = 0
    · simp [f, hy]
    · exact (s.spinorHermitianFiber_pos y (ψ y) hy).le
  have hp : 0 < ∫ y, (f y).re ∂s.metricVolume :=
    (Complex.continuous_re.comp hc).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (isClosed_tsupport _).isCompact hn (ne_of_gt (s.spinorHermitianFiber_pos x (ψ x) hx))
  have he := Complex.reCLM.integral_comp_comm hf
  change (∫ y, (f y).re ∂s.metricVolume) = (∫ y, f y ∂s.metricVolume).re at he
  exact he ▸ hp

/-- The integrated original form is definite on the actual smooth-section carrier. -/
theorem integral_spinorHermitianFiber_self_eq_zero_iff (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (ψ y))) :
    (∫ y, s.spinorHermitianFiber y (ψ y) (ψ y) ∂s.metricVolume) = 0 ↔ ψ = 0 := by
  constructor
  · intro hz
    funext x
    by_contra hx
    have hp := s.integral_spinorHermitianFiber_self_pos ψ hψ hx
    rw [hz] at hp
    exact (lt_irrefl 0) hp
  · intro hz
    subst ψ
    simp

end Smoothability.TangentSpinLift
