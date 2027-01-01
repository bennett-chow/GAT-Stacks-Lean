/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorL2
public import Smoothability.LinearAlgebra.SpinorHermitianPairing
public import Mathlib.Topology.Algebra.LinearMapCompletion

/-! # Actual smooth scalar multiplication on the original spinor L2 completion -/
public section
noncomputable section
open Bundle TauCeti MeasureTheory Set
open scoped Manifold ContDiff Topology
namespace Smoothability.TangentSpinLift
open PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)
local instance l2MulAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance l2MulSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance l2MulBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance l2MulVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance l2MulComplex : VectorBundle ℂ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_vectorBundle
local instance l2MulSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

/-- Literal variable real-scalar multiplication on the original native smooth
sections, bundled complex-linearly with the original selected atlas. -/
@[expose] def smoothSpinorL2Mul (κ : M → ℝ) (hκ : ContMDiff I 𝓘(ℝ, ℝ) ∞ κ) :
    s.SmoothSpinorL2 →ₗ[ℂ] s.SmoothSpinorL2 where
  toFun ψ := ⟨fun x => κ x • s.toSpinorSection ψ x,
    hκ.smul_section (s.toSpinorSection ψ).contMDiff⟩
  map_add' ψ φ := by
    apply ContMDiffSection.ext
    intro x
    exact smul_add (κ x) (s.toSpinorSection ψ x) (s.toSpinorSection φ x)
  map_smul' z ψ := by
    apply ContMDiffSection.ext
    intro x
    exact smul_comm (κ x) z (s.toSpinorSection ψ x)

/-- The native construction retains its literal pointwise formula. -/
theorem smoothSpinorL2Mul_apply (κ : M → ℝ) (hκ : ContMDiff I 𝓘(ℝ, ℝ) ∞ κ)
    (ψ : s.SmoothSpinorL2) (x : M) :
    s.toSpinorSection (s.smoothSpinorL2Mul κ hκ ψ) x = κ x • s.toSpinorSection ψ x := rfl

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

/-- One actual scalar bound controls the ORIGINAL integrated Hermitian norm.
No comparison with a replacement fibre norm is used. -/
theorem norm_smoothSpinorL2Mul_le (κ : M → ℝ) (hκ : ContMDiff I 𝓘(ℝ, ℝ) ∞ κ)
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ x, ‖κ x‖ ≤ B) (ψ : s.SmoothSpinorL2) :
    ‖s.smoothSpinorL2Mul κ hκ ψ‖ ≤ B * ‖ψ‖ := by
  let ψκ := s.smoothSpinorL2Mul κ hκ ψ
  let E := fun x => (s.spinorHermitianFiber x
    (s.toSpinorSection ψ x) (s.toSpinorSection ψ x)).re
  let Eκ := fun x => (s.spinorHermitianFiber x
    (s.toSpinorSection ψκ x) (s.toSpinorSection ψκ x)).re
  have hn (x : M) : 0 ≤ E x := by
    by_cases hx : s.toSpinorSection ψ x = 0
    · simp only [E, hx, map_zero, Complex.zero_re, le_refl]
    · exact (s.spinorHermitianFiber_pos x _ hx).le
  have he (x : M) : Eκ x = (κ x) ^ 2 * E x := by
    let z : S := s.toSpinorSection ψ x
    change (spinorHermitianRealCLM (κ x • z) (κ x • z)).re = (κ x) ^ 2 * E x
    simp only [map_smul, _root_.smul_apply, Complex.smul_re, smul_eq_mul]
    change κ x * (κ x * E x) = (κ x) ^ 2 * E x
    ring
  have hi : Integrable E s.metricVolume :=
    (s.integrable_spinorHermitianFiber _ _
      (s.toSpinorSection ψ).contMDiff (s.toSpinorSection ψ).contMDiff).re
  have hiκ : Integrable Eκ s.metricVolume :=
    (s.integrable_spinorHermitianFiber _ _
      (s.toSpinorSection ψκ).contMDiff (s.toSpinorSection ψκ).contMDiff).re
  have hb2 (x : M) : (κ x) ^ 2 ≤ B ^ 2 := by
    have h := (sq_le_sq₀ (norm_nonneg (κ x)) hB).mpr (hb x)
    simpa only [Real.norm_eq_abs, sq_abs] using h
  have hint : (∫ x, Eκ x ∂s.metricVolume) ≤ B ^ 2 * ∫ x, E x ∂s.metricVolume := by
    rw [← integral_const_mul]
    apply integral_mono hiκ (hi.const_mul _)
    intro x
    rw [he x]
    exact mul_le_mul_of_nonneg_right (hb2 x) (hn x)
  have hψ := s.norm_spinorL2Embedding_sq ψ
  have hψκ := s.norm_spinorL2Embedding_sq ψκ
  rw [s.spinorL2Embedding.norm_map] at hψ hψκ
  change ‖ψ‖ ^ 2 = ∫ x, E x ∂s.metricVolume at hψ
  change ‖ψκ‖ ^ 2 = ∫ x, Eκ x ∂s.metricVolume at hψκ
  rw [← hψ, ← hψκ] at hint
  change ‖ψκ‖ ≤ B * ‖ψ‖
  nlinarith [norm_nonneg ψκ, mul_nonneg hB (norm_nonneg ψ)]

/-- Compactness supplies a bound before the original native input is chosen. -/
theorem exists_norm_smoothSpinorL2Mul_bound (κ : M → ℝ)
    (hκ : ContMDiff I 𝓘(ℝ, ℝ) ∞ κ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ψ : s.SmoothSpinorL2,
      ‖s.smoothSpinorL2Mul κ hκ ψ‖ ≤ B * ‖ψ‖ := by
  obtain ⟨B, hb⟩ := isCompact_univ.exists_bound_of_continuousOn hκ.continuous.continuousOn
  exact ⟨max B 0, le_max_right _ _, s.norm_smoothSpinorL2Mul_le κ hκ (max B 0)
    (le_max_right _ _) (fun x => (hb x (mem_univ x)).trans (le_max_left _ _))⟩

/-- The bounded original native multiplication map, into the same L2 completion. -/
@[expose] def smoothSpinorL2MulBounded (κ : M → ℝ)
    (hκ : ContMDiff I 𝓘(ℝ, ℝ) ∞ κ) : s.SmoothSpinorL2 →L[ℂ] s.SpinorL2 :=
  (s.spinorL2Embedding.toLinearMap.comp (s.smoothSpinorL2Mul κ hκ)).mkContinuous
    (s.exists_norm_smoothSpinorL2Mul_bound κ hκ).choose (by
      intro ψ
      simpa only [LinearMap.comp_apply, LinearIsometry.coe_toLinearMap,
        LinearIsometry.norm_map] using
        (s.exists_norm_smoothSpinorL2Mul_bound κ hκ).choose_spec.2 ψ)

/-- Actual smooth cutoff multiplication on the ORIGINAL Hilbert completion. -/
@[expose] def spinorL2SmoothMul (κ : M → ℝ) (hκ : ContMDiff I 𝓘(ℝ, ℝ) ∞ κ) :
    s.SpinorL2 →L[ℂ] s.SpinorL2 := (s.smoothSpinorL2MulBounded κ hκ).fromCompletion

/-- The extension agrees exactly with native original multiplication. -/
theorem spinorL2SmoothMul_embedding (κ : M → ℝ) (hκ : ContMDiff I 𝓘(ℝ, ℝ) ∞ κ)
    (ψ : s.SmoothSpinorL2) :
    s.spinorL2SmoothMul κ hκ (s.spinorL2Embedding ψ) =
      s.spinorL2Embedding (s.smoothSpinorL2Mul κ hκ ψ) :=
  ContinuousLinearMap.fromCompletion_apply_coe (s.smoothSpinorL2MulBounded κ hκ) ψ

/-- A finite genuine scalar partition acts as the identity on original L2.
This is extended from the exact native identity by density, without pointwise
representatives for arbitrary completion elements. -/
theorem sum_spinorL2SmoothMul_eq_id {ι : Type*} [Fintype ι]
    (κ : ι → M → ℝ) (hκ : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (κ i))
    (hsum : ∀ x, ∑ i, κ i x = 1) :
    (∑ i, s.spinorL2SmoothMul (κ i) (hκ i)) = ContinuousLinearMap.id ℂ s.SpinorL2 := by
  ext v
  refine s.denseRange_spinorL2Embedding.induction_on v
    (isClosed_eq (ContinuousLinearMap.continuous (∑ i, s.spinorL2SmoothMul (κ i) (hκ i)))
      continuous_id) ?_
  intro ψ
  simp only [_root_.sum_apply, s.spinorL2SmoothMul_embedding,
    ContinuousLinearMap.id_apply]
  rw [← map_sum]
  congr 1
  apply ContMDiffSection.ext
  intro x
  change ((ContMDiffSection.coeAddHom I S ∞ s.spinorCore.Fiber)
    (∑ i, s.toSpinorSection (s.smoothSpinorL2Mul (κ i) (hκ i) ψ))) x =
      s.toSpinorSection ψ x
  rw [map_sum, Finset.sum_apply]
  change (∑ i, κ i x • s.toSpinorSection ψ x) = s.toSpinorSection ψ x
  rw [← Finset.sum_smul, hsum, one_smul]

end Smoothability.TangentSpinLift
