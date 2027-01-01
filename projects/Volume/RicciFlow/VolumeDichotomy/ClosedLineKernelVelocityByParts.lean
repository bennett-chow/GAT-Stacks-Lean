/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Analysis.Integration.ByParts.CompactLeftGreen
import DifferentialGeometry.Geometry.Operator.WithBoundary.GradientContinuity

/-! # Testing a two-point kernel against the earlier harmonic direction

With the later pole fixed, move the spatial derivative off the compact seed.
This identifies the candidate velocity in Bamler III v2, equation `eq_K_infty_spatial_symm`.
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

/-- The signed integral on the prescribed support is the compact test of
the negative earlier directional derivative of the kernel. -/
theorem closedLine_kernel_test_of_harmonic_direction
    (g : SmoothRiemannianMetric (𝓡 d) M) (u K ψ : M → ℝ)
    (hu : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ u) (hK : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ K)
    (hψ : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ ψ) (hc : HasCompactSupport ψ)
    (harm : ∀ x, laplacian (LeviCivita g) g u x = 0) :
    let μ := riemannianVolumeMeasure (𝓡 d) M g
    (∫ x in tsupport ψ, K x * g.inner x (gradientFun g u x) (gradientFun g ψ x) ∂μ) =
      ∫ x, ψ x * (-mvfderiv (𝓡 d) K x (gradientFun g u x)) ∂μ := by
  intro μ
  let D (f : M → ℝ) (x : M) := g.inner x (gradientFun g f x) (gradientFun g u x)
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have cont {f : M → ℝ} (hf : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ f) : Continuous (D f) :=
    WithBoundary.continuous_g_inner_gradFun_gradFun g hf hu
  have hd (x : M) (hx : x ∉ tsupport ψ) : D ψ x = 0 := by
    have hz := (laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita g) g
      (notMem_tsupport_iff_eventuallyEq.mp hx)).2
    simp only [D, hz, map_zero, zero_apply]
  have hdC : HasCompactSupport (D ψ) := by
    apply hc.of_isClosed_subset (isClosed_tsupport _)
    exact closure_minimal (fun x hx => not_not.mp fun h => hx (hd x h)) (isClosed_tsupport ψ)
  have h₁ : Integrable (fun x => ψ x * D K x) μ :=
    (hψ.continuous.mul (cont hK)).integrable_of_hasCompactSupport
    (μ := μ) hc.mul_right
  have h₂ : Integrable (fun x => K x * D ψ x) μ :=
    (hK.continuous.mul (cont hψ)).integrable_of_hasCompactSupport
    (μ := μ) hdC.mul_left
  have green := integral_gradient_pairing_eq_neg_laplacian_of_compact_left g
    (hψ.mul hK) hu hc.mul_right
  have prod (x : M) : D (ψ * K) x = ψ x * D K x + K x * D ψ x := by
    change g.inner x (gradientFun g (fun y => ψ y * K y) x) (gradientFun g u x) = _
    dsimp only [D]
    rw [gradientFun_mul g (hψ.mdifferentiable (by simp) x) (hK.mdifferentiable (by simp) x)]
    simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul]
  change (∫ x, D (ψ * K) x ∂μ) = _ at green
  simp only [harm, mul_zero, integral_zero, neg_zero, prod, integral_add h₁ h₂] at green
  simp_rw [g.symm _ (gradientFun g u _), ← inner_gradientFun g K]
  change (∫ x in tsupport ψ, K x * D ψ x ∂μ) = ∫ x, ψ x * (-D K x) ∂μ
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hd x hx, mul_zero])]
  simp only [mul_neg, integral_neg]
  linarith only [green]

end RicciFlow.VolumeDichotomy
