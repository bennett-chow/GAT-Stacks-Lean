/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Analysis.Integration.ByParts.CompactLeftGreen
import DifferentialGeometry.Geometry.Operator.WithBoundary.GradientContinuity
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Recovering spatial heat-kernel translation symmetry from compact tests

Bamler III v2, equation `eq_K_infty_spatial_symm`. On an earlier regular
slice, integration by parts in the harmonic splitting direction moves a
derivative off an arbitrary compact heat seed and onto the actual kernel.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Integration.ByParts
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- If heat propagation commutes with differentiation against all compact
smooth seeds, the later and earlier directional derivatives of its kernel
sum to zero pointwise. Only the earlier slice is integrated. -/
theorem closedLine_kernel_directional_sum_eq_zero
    (g : SmoothRiemannianMetric (𝓡 d) M) (y K A : M → ℝ)
    (hy : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ y) (hK : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ K)
    (hA : Continuous A) (hharm : ∀ x, laplacian (LeviCivita g) g y x = 0) :
    let D := fun (u : M → ℝ) x => g.inner x (gradientFun g u x) (gradientFun g y x)
    let μ := riemannianVolumeMeasure (𝓡 d) M g
    (∀ ψ : M → ℝ, ContMDiff (𝓡 d) 𝓘(ℝ) ∞ ψ → HasCompactSupport ψ →
      (∫ x, ψ x * A x ∂μ) = ∫ x, K x * D ψ x ∂μ) →
    ∀ x : M, A x + D K x = 0 := by
  intro D μ htest
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  have cont {u : M → ℝ} (hu : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ u) : Continuous (D u) :=
    WithBoundary.continuous_g_inner_gradFun_gradFun g hu hy
  have hsum := hA.add (cont hK)
  have hz : (fun x => A x + D K x) =ᵐ[μ] 0 := by
    apply ae_eq_zero_of_integral_contMDiff_smul_eq_zero (𝓡 d) hsum.locallyIntegrable
    intro ψ hψ hcompact
    have hDc : HasCompactSupport (D ψ) := by
      apply hcompact.of_isClosed_subset (isClosed_tsupport _)
      apply closure_minimal _ (isClosed_tsupport ψ)
      intro x hx
      by_contra h
      have hg := (laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita g) g
        (notMem_tsupport_iff_eventuallyEq.mp h)).2
      exact hx (by simp only [D, hg, map_zero, zero_apply])
    have h₁ : Integrable (fun x => ψ x * A x) μ :=
      (hψ.continuous.mul hA).integrable_of_hasCompactSupport hcompact.mul_right
    have h₂ : Integrable (fun x => ψ x * D K x) μ :=
      (hψ.continuous.mul (cont hK)).integrable_of_hasCompactSupport hcompact.mul_right
    have h₃ : Integrable (fun x => K x * D ψ x) μ :=
      (hK.continuous.mul (cont hψ)).integrable_of_hasCompactSupport hDc.mul_left
    have green := integral_gradient_pairing_eq_neg_laplacian_of_compact_left g
      (hψ.mul hK) hy hcompact.mul_right
    have prod (x : M) : D (ψ * K) x = ψ x * D K x + K x * D ψ x := by
      change g.inner x (gradientFun g (fun z => ψ z * K z) x) (gradientFun g y x) = _
      dsimp only [D]
      rw [gradientFun_mul g (hψ.mdifferentiable (by simp) x) (hK.mdifferentiable (by simp) x)]
      simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul]
    change (∫ x, D (ψ * K) x ∂μ) = _ at green
    simp only [hharm, mul_zero, integral_zero, neg_zero, prod, integral_add h₂ h₃] at green
    change (∫ x, ψ x * (A x + D K x) ∂μ) = 0
    simp only [mul_add, integral_add h₁ h₂, htest ψ hψ hcompact]
    linarith only [green]
  exact fun x => congrFun (Measure.eq_of_ae_eq hz hsum continuous_const) x

end RicciFlow.VolumeDichotomy
