/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.CompactScalarH1Energy
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Sobolev.ScalarH10WeakSupport
import Mathlib.Tactic

/-! The actual L1 Laplacian defect controls canonical harmonic replacement error. -/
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

/-- The canonical gradient error of a bounded harmonic replacement of actual
compact smooth data is controlled by the L1 Laplacian error on the SAME domain.
Its exterior values and boundary are handled by the canonical H1_0 support. -/
theorem tensorH1_harmonic_replacement_energy_le_laplacian
    (g : SmoothRiemannianMetric I M) {U : Set M} (hU : MeasurableSet U)
    (f : compactlySupportedSmoothFunctions I M) {A : ℝ}
    (hbound : ∀ x, |f.val x| ≤ A) (u : TensorH1Compl g 0 0)
    (htrace : u - smoothToTensorH1Compl g 0 0 ⟨SmoothCcTensor.ofScalar g f⟩ ∈ scalarH10 g U)
    (horth : ∀ v ∈ scalarH10 g U,
      ⟪tensorCovGradL2Compl g 0 0 u, tensorCovGradL2Compl g 0 0 v⟫_ℝ = 0)
    (hu : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      x ∈ U → |tensorH1ScalarLpNoncompact g u x| ≤ A) :
    ‖tensorCovGradL2Compl g 0 0
      (smoothToTensorH1Compl g 0 0 ⟨SmoothCcTensor.ofScalar g f⟩ - u)‖ ^ 2 ≤
      2 * A * ∫ x in U, |laplacian (LeviCivita g) g f.val x|
        ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let J := tensorH1ScalarLpNoncompact g
  let D := tensorCovGradL2Compl g 0 0
  let u₀ : TensorH1Compl g 0 0 := smoothToTensorH1Compl g 0 0 ⟨SmoothCcTensor.ofScalar g f⟩
  let w := u₀ - u
  have hw : w ∈ scalarH10 g U := by
    change u₀ - u ∈ scalarH10 g U
    rw [← neg_sub]
    exact (scalarH10 g U).neg_mem htrace
  have hrep₀ : (J u₀ : M → ℝ) =ᵐ[μ] (f.val : M → ℝ) := by
    dsimp only [J, u₀]
    rw [tensorH1ScalarLpNoncompact_smooth]
    simpa only [SmoothCcTensor.scalar0_ofScalar] using
      MemLp.coeFn_toLp (SmoothCcTensor.memLp_scalar0 g (SmoothCcTensor.ofScalar g f) 2)
  have hrepw : (J w : M → ℝ) =ᵐ[μ] (fun x => f.val x - J u x) := by
    change (J (u₀ - u) : M → ℝ) =ᵐ[μ] _
    rw [map_sub]
    filter_upwards [hrep₀, Lp.coeFn_sub (J u₀) (J u)] with x hx hxs
    rw [hxs]
    change J u₀ x - J u x = _
    rw [hx]
  have hwb : ∀ᵐ x ∂μ, x ∈ U → |J w x| ≤ 2 * A := by
    filter_upwards [hrepw, hu] with x hx hy
    intro hxU
    rw [hx]
    have hh := abs_sub (f.val x) (J u x)
    linarith [hbound x, hy hxU]
  obtain ⟨G, _, _, hout, _⟩ := scalarH10_exists_weak_gradient_zero_off g hU w hw
  let Δf := laplacian (LeviCivita g) g f.val
  have hΔmem : MemLp Δf 2 μ := memLp_laplacian_compact_smooth g f
  have hΔI : Integrable Δf μ := by
    let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
    have heq : Δf = ΔG g f.val := by
      funext x
      exact laplacian_levi_eq g f.val.contMDiff x
    rw [heq]
    exact (Δ_g_contMDiff g f.val).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_divergence_g g (hasCompactSupport_grad_g g f.val f.property))
  have hprod : Integrable (fun x => J w x * Δf x) μ :=
    (Lp.memLp (J w)).integrable_mul hΔmem
  have he : ‖D w‖ ^ 2 = ⟪D u₀, D w⟫_ℝ := by
    have hz := horth w hw
    change ⟪D u, D w⟫_ℝ = 0 at hz
    have hid : u₀ = w + u := by dsimp only [w]; abel
    rw [hid, map_add, inner_add_left, hz, add_zero, real_inner_self_eq_norm_sq]
  have hp : ⟪D u₀, D w⟫_ℝ = -(∫ x, J w x * Δf x ∂μ) := by
    have hh := tensorH1_compact_scalar_energy g f w
    change ⟪D u₀, D w⟫_ℝ = -⟪hΔmem.toLp Δf, J w⟫_ℝ at hh
    rw [hh, L2.inner_def]
    congr 1
    apply integral_congr_ae
    filter_upwards [hΔmem.coeFn_toLp] with x hx
    rw [hx]
    rfl
  have hrestrict : (∫ x, J w x * Δf x ∂μ) = ∫ x in U, J w x * Δf x ∂μ := by
    symm
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [hout] with x hx
    intro hxU
    rw [show J w x = 0 from (hx hxU).1, zero_mul]
  change ‖D w‖ ^ 2 ≤ 2 * A * ∫ x in U, |Δf x| ∂μ
  rw [he, hp, hrestrict, ← integral_neg, ← integral_const_mul]
  apply integral_mono_ae hprod.integrableOn.neg (hΔI.abs.integrableOn.const_mul (2 * A))
  filter_upwards [(ae_restrict_iff' hU).mpr hwb] with x hx
  calc
    -(J w x * Δf x) ≤ |J w x * Δf x| := neg_le_abs _
    _ = |J w x| * |Δf x| := abs_mul _ _
    _ ≤ 2 * A * |Δf x| := mul_le_mul_of_nonneg_right hx (abs_nonneg _)
end DifferentialGeometry
