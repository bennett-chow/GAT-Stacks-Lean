/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Sobolev.ScalarH10BoundedTests
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Sobolev.ScalarH10WeakSupport
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.TensorH1GradientPairing
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-! Actual signed Laplacian variation controls canonical harmonic replacement error. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.Measure Integral.L2 Tensor0SBundle
open Geometry.Operator Geometry.Connection Integral.DivergenceTheorem
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A finite signed measure representing the actual distributional Laplacian
on the original domain controls the H1 energy error of its bounded harmonic
replacement. The rough datum need not have a smooth Laplacian density. -/
theorem tensorH1_harmonic_replacement_energy_le_laplacian_variation
    (g : SmoothRiemannianMetric I M) {U : Set M} (hU : MeasurableSet U)
    (f : M → ℝ) (u₀ u : TensorH1Compl g 0 0)
    (hrep : (tensorH1ScalarLpNoncompact g u₀ : M → ℝ)
      =ᵐ[riemannianVolumeMeasure I M g] f)
    (σ : SignedMeasure M) [IsFiniteMeasure σ.variation]
    (hσ : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      tsupport (φ : M → ℝ) ⊆ U →
      (∫ x, f x * ΔG g φ x ∂riemannianVolumeMeasure I M g) =
        ∫ᵛ x, φ x ∂<•σ)
    {A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ᵐ x ∂riemannianVolumeMeasure I M g, x ∈ U → |f x| ≤ A)
    (htrace : u - u₀ ∈ scalarH10 g U)
    (horth : ∀ v ∈ scalarH10 g U,
      ⟪tensorCovGradL2Compl g 0 0 u, tensorCovGradL2Compl g 0 0 v⟫_ℝ = 0)
    (hu : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      x ∈ U → |tensorH1ScalarLpNoncompact g u x| ≤ A) :
    ‖tensorCovGradL2Compl g 0 0 (u₀ - u)‖ ^ 2 ≤
      2 * A * σ.variation.real U := by
  let μ := riemannianVolumeMeasure I M g
  let J := tensorH1ScalarLpNoncompact g
  let D := tensorCovGradL2Compl g 0 0
  let w := u₀ - u
  have hw : w ∈ scalarH10 g U := by
    change u₀ - u ∈ scalarH10 g U
    rw [← neg_sub]
    exact (scalarH10 g U).neg_mem htrace
  obtain ⟨G, _, _, hout, _⟩ := scalarH10_exists_weak_gradient_zero_off g hU w hw
  have hrepw : (J w : M → ℝ) =ᵐ[μ] fun x => f x - J u x := by
    change (J (u₀ - u) : M → ℝ) =ᵐ[μ] _
    rw [map_sub]
    filter_upwards [hrep, Lp.coeFn_sub (J u₀) (J u)] with x hx hy
    rw [hy]
    change J u₀ x - J u x = _
    rw [hx]
  have hwb : ∀ᵐ x ∂μ, |J w x| ≤ 2 * A := by
    filter_upwards [hrepw, hf, hu, hout] with x hx hfx hux hox
    by_cases hxU : x ∈ U
    · rw [hx]
      exact (abs_sub _ _).trans (by linarith [hfx hxU, hux hxU])
    · rw [show J w x = 0 from (hox hxU).1, abs_zero]
      positivity
  let l : TensorH1Compl g 0 0 →L[ℝ] ℝ := (innerSL ℝ (D u₀)).comp D
  have hl (T : SmoothCcTensorH1 g 0 0)
      (hT : tsupport (TensorRSField.scalar0 T.toCcTensor.toSection) ⊆ U)
      (C : ℝ) (_hC : 0 ≤ C)
      (hbound : ∀ x, |TensorRSField.scalar0 T.toCcTensor.toSection x| ≤ C) :
      l (smoothToTensorH1Compl g 0 0 T) ≤ C * σ.variation.real U := by
    let φ : C^∞⟮I, M; ℝ⟯ :=
      ⟨TensorRSField.scalar0 T.toCcTensor.toSection,
        TensorRSField.scalar0_smooth T.toCcTensor.toSection⟩
    have hφc : HasCompactSupport (φ : M → ℝ) :=
      SmoothCcTensor.hasCompactSupport_scalar0 g T.toCcTensor
    have hid : l (smoothToTensorH1Compl g 0 0 T) = -(∫ᵛ x, φ x ∂<•σ) := by
      change ⟪D u₀, D (smoothToTensorH1Compl g 0 0 T)⟫_ℝ = _
      rw [tensorH1_derivative_pairing_integration_by_parts]
      change -(∫ x, J u₀ x * ΔG g φ x ∂μ) = _
      rw [← hσ φ hφc hT]
      congr 1
      apply integral_congr_ae
      filter_upwards [hrep] with x hx
      rw [hx]
    rw [hid]
    apply (neg_le_abs _).trans
    have hsupp : (∫ᵛ x in U, φ x ∂<•σ) = ∫ᵛ x, φ x ∂<•σ :=
      VectorMeasure.setIntegral_eq_integral_of_forall_compl_eq_zero hU (fun x hx =>
        image_eq_zero_of_notMem_tsupport (fun hy => hx (hT hy)))
    rw [← hsupp]
    have hb : ∀ x ∈ U, ‖φ x‖ ≤ C :=
      fun x _ => by
        rw [Real.norm_eq_abs]
        exact hbound x
    have hh := VectorMeasure.norm_setIntegral_le_of_norm_le_const
      (B := (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).flip) (μ := σ) hb
    simpa only [Real.norm_eq_abs, ContinuousLinearMap.opNorm_flip,
      ContinuousLinearMap.opNorm_lsmul, mul_one] using hh
  have hb := scalarH10_linear_le_of_bounded_smooth_tests g U l
    (σ.variation.real U) hl ⟨w, hw⟩ (by positivity : 0 ≤ 2 * A) hwb
  have he : ‖D w‖ ^ 2 = l w := by
    have hz := horth w hw
    change ⟪D u, D w⟫_ℝ = 0 at hz
    have hid : u₀ = w + u := by dsimp only [w]; abel
    change ‖D w‖ ^ 2 = ⟪D u₀, D w⟫_ℝ
    rw [hid, map_add, inner_add_left, hz, add_zero, real_inner_self_eq_norm_sq]
  change ‖D w‖ ^ 2 ≤ _
  rw [he]
  exact hb
end DifferentialGeometry
