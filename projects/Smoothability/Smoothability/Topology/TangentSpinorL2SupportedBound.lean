/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorL2Reconstruction
public import Smoothability.Topology.TangentSpinorL2
public import Smoothability.Analysis.LpTwoNormIntegral

/-! # Supported native spinors controlled by their original model coordinates -/

public section
noncomputable section
open Bundle TauCeti MeasureTheory Set
open scoped Manifold ContDiff ENNReal NNReal

namespace Smoothability.TangentSpinLift
local notation "S" => Fin 4 → ℂ

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  (s : TangentSpinLift I M)

local instance supportedNativeL2BoundAdd (x : M) :
    IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance supportedNativeL2BoundSMul (x : M) :
    ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance supportedNativeL2BoundBundle : FiberBundle S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas
local instance supportedNativeL2BoundVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance supportedNativeL2BoundSmooth :
    ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance supportedNativeL2BoundMem (a : M) :
    MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold spinorConnectionChart
  infer_instance
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- A single constant controls every native spinor supported in this compact
chart overlap by any whole-Haar L2 model function agreeing with its actual
coordinates there. No regularity or support condition is imposed on that
model function, and both norms retain their original definitions. -/
theorem exists_compact_chart_spinorL2_supported_bound (a b : M) (K : Set M)
    (hK : IsCompact K)
    (ha : K ⊆ (trivializationAt F (TangentSpace I) a).baseSet)
    (hb : K ⊆ s.smoothFrameLiftCover.cover b) :
    let _ : FiniteDimensional ℝ F :=
      .of_finrank_pos (by rw [s.modelRank]; decide)
    ∃ C : ℝ≥0, ∀ (ψ : s.SmoothSpinorL2) (φ : F → S)
      (hφ : MemLp φ 2 (Module.finBasis ℝ F).addHaar),
      (∀ x, x ∉ K → s.toSpinorSection ψ x = 0) →
      (∀ x ∈ K, (s.spinorConnectionChart b).continuousLinearMapAt ℝ x
        (s.toSpinorSection ψ x) = φ (extChartAt I a x)) →
      ‖s.spinorL2Embedding ψ‖ ≤ (C : ℝ) * ‖hφ.toLp φ‖ := by
  let _ : FiniteDimensional ℝ F :=
    .of_finrank_pos (by rw [s.modelRank]; decide)
  obtain ⟨C₀, hC₀, hrec⟩ := s.exists_compact_chart_spinorL2_reconstruction
    a b K hK ha hb (ContinuousLinearEquiv.refl ℝ F)
  refine ⟨⟨Real.sqrt C₀, Real.sqrt_nonneg _⟩, ?_⟩
  intro ψ φ hφ hzero hcoord
  let χ := extChartAt I a
  let ν := (Module.finBasis ℝ F).addHaar
  let Eψ := fun x => (s.spinorHermitianFiber x
    (s.toSpinorSection ψ x) (s.toSpinorSection ψ x)).re
  let q := fun y => (s.spinorConnectionChart b).continuousLinearMapAt ℝ (χ.symm y)
    (s.toSpinorSection ψ (χ.symm y))
  have hKs : K ⊆ χ.source := by
    simpa only [χ, extChartAt_source, TangentBundle.trivializationAt_baseSet] using ha
  have himage : MeasurableSet (χ '' K) := hK.measurableSet.image_extChartAt a hKs
  have hq : EqOn q φ (χ '' K) := by
    rintro _ ⟨x, hx, rfl⟩
    dsimp only [q]
    rw [χ.left_inv (hKs hx)]
    exact hcoord x hx
  have hrecK := hrec K hK.measurableSet (subset_refl K) (s.toSpinorSection ψ)
  have hbound : (∫⁻ x in K, ENNReal.ofReal (Eψ x) ∂s.metricVolume) ≤
      ENNReal.ofReal C₀ * ∫⁻ y in χ '' K, ENNReal.ofReal (‖q y‖ ^ 2) ∂ν := by
    simp only [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl',
      Set.image_id, Measure.map_id, id_eq] at hrecK
    convert hrecK using 1
  have hsupport : Function.support (fun x => ENNReal.ofReal (Eψ x)) ⊆ K := by
    intro x hx
    by_contra hxK
    exact hx (by simp [Eψ, hzero x hxK])
  have hi : Integrable Eψ s.metricVolume :=
    (s.integrable_spinorHermitianFiber _ _
      (s.toSpinorSection ψ).contMDiff (s.toSpinorSection ψ).contMDiff).re
  have hnonneg (x : M) : 0 ≤ Eψ x := by
    by_cases hx : s.toSpinorSection ψ x = 0
    · simp [Eψ, hx]
    · exact (s.spinorHermitianFiber_pos x _ hx).le
  have hnative : ENNReal.ofReal (‖s.spinorL2Embedding ψ‖ ^ 2) =
      ∫⁻ x, ENNReal.ofReal (Eψ x) ∂s.metricVolume := by
    rw [s.norm_spinorL2Embedding_sq]
    exact ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hnonneg)
  have hmodel : (∫⁻ y, ENNReal.ofReal (‖φ y‖ ^ 2) ∂ν) =
      ENNReal.ofReal (‖hφ.toLp φ‖ ^ 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hφ.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
      (Filter.Eventually.of_forall fun y => sq_nonneg ‖φ y‖),
      ← hφ.norm_toLp_sq_integral]
  have hcoordIntegral : (∫⁻ y in χ '' K, ENNReal.ofReal (‖q y‖ ^ 2) ∂ν) =
      ∫⁻ y in χ '' K, ENNReal.ofReal (‖φ y‖ ^ 2) ∂ν := by
    apply setLIntegral_congr_fun himage
    intro y hy
    change ENNReal.ofReal (‖q y‖ ^ 2) = ENNReal.ofReal (‖φ y‖ ^ 2)
    rw [hq hy]
  have hlin : ENNReal.ofReal (‖s.spinorL2Embedding ψ‖ ^ 2) ≤
      ENNReal.ofReal C₀ * ENNReal.ofReal (‖hφ.toLp φ‖ ^ 2) := by
    calc
      _ = ∫⁻ x in K, ENNReal.ofReal (Eψ x) ∂s.metricVolume :=
        hnative.trans (setLIntegral_eq_of_support_subset hsupport).symm
      _ ≤ ENNReal.ofReal C₀ * ∫⁻ y in χ '' K,
          ENNReal.ofReal (‖q y‖ ^ 2) ∂ν := hbound
      _ = ENNReal.ofReal C₀ * ∫⁻ y in χ '' K,
          ENNReal.ofReal (‖φ y‖ ^ 2) ∂ν := by rw [hcoordIntegral]
      _ ≤ ENNReal.ofReal C₀ * ∫⁻ y,
          ENNReal.ofReal (‖φ y‖ ^ 2) ∂ν :=
        mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)
      _ = _ := by rw [hmodel]
  rw [← ENNReal.ofReal_mul hC₀] at hlin
  have hsq := (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hC₀ (sq_nonneg ‖hφ.toLp φ‖))).mp hlin
  change ‖s.spinorL2Embedding ψ‖ ≤ Real.sqrt C₀ * ‖hφ.toLp φ‖
  nlinarith [Real.sq_sqrt hC₀, norm_nonneg (s.spinorL2Embedding ψ),
    norm_nonneg (hφ.toLp φ), mul_nonneg (Real.sqrt_nonneg C₀) (norm_nonneg (hφ.toLp φ))]

end Smoothability.TangentSpinLift
