/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Analysis.Integration.ByParts.CompactLeftGreen
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification
import DifferentialGeometry.Geometry.Operator.WithBoundary.GradientContinuity

/-! # Spatial adjoint of the shrinking drift Laplacian on a regular chart -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Integration.ByParts DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Move the full drift Laplacian from a compact heat seed to the ordinary
two-point kernel. The divergence of the nonharmonic soliton drift contributes
the term containing the Laplacian of the potential. -/
theorem closedTangent_compact_drift_kernel_adjoint
    (g : SmoothRiemannianMetric (𝓡 d) M) (f K φ : M → ℝ)
    (hf : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ f) (hK : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ K)
    (hφ : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ φ) (hc : HasCompactSupport φ) :
    let μ := riemannianVolumeMeasure (𝓡 d) M g
    let L := laplacian (LeviCivita g) g
    let D (u : M → ℝ) (x : M) := g.inner x (gradientFun g u x) (gradientFun g f x)
    (∫ x, K x * (L φ x - D φ x) ∂μ) =
      ∫ x, φ x * (L K x + D K x + K x * L f x) ∂μ := by
  intro μ L D
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have cD {u : M → ℝ} (hu : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ u) : Continuous (D u) :=
    WithBoundary.continuous_g_inner_gradFun_gradFun g hu hf
  have cL {u : M → ℝ} (hu : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ u) : Continuous (L u) :=
    (contMDiff_laplacian_leviCivita g hu).continuous
  have comp (u : M → ℝ) (zero : ∀ x ∉ tsupport φ, u x = 0) : HasCompactSupport u :=
    HasCompactSupport.intro' hc (isClosed_tsupport φ) zero
  have lφ : HasCompactSupport (L φ) := comp _ (fun _ hx =>
    (laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita g) g
      (notMem_tsupport_iff_eventuallyEq.mp hx)).1)
  have dφ : HasCompactSupport (D φ) := by
    apply comp
    intro x hx
    have zero := (laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita g) g
      (notMem_tsupport_iff_eventuallyEq.mp hx)).2
    simp only [D,zero,map_zero,zero_apply]
  have h₁ : Integrable (fun x => K x * L φ x) μ :=
    (hK.continuous.mul (cL hφ)).integrable_of_hasCompactSupport (μ := μ) lφ.mul_left
  have h₂ : Integrable (fun x => K x * D φ x) μ :=
    (hK.continuous.mul (cD hφ)).integrable_of_hasCompactSupport (μ := μ) dφ.mul_left
  have h₃ : Integrable (fun x => φ x * L K x) μ :=
    (hφ.continuous.mul (cL hK)).integrable_of_hasCompactSupport (μ := μ) hc.mul_right
  have h₄ : Integrable (fun x => φ x * D K x) μ :=
    (hφ.continuous.mul (cD hK)).integrable_of_hasCompactSupport (μ := μ) hc.mul_right
  have h₅ : Integrable (fun x => φ x * (K x * L f x)) μ :=
    (hφ.continuous.mul (hK.continuous.mul (cL hf))).integrable_of_hasCompactSupport
      (μ := μ) hc.mul_right
  have sum : Integrable (fun x => φ x * L K x + φ x * D K x) μ := h₃.add h₄
  have second := green_second_identity_of_hasCompactSupport g hφ hK (Or.inl hc)
  simp_rw [← laplacian_levi_eq g hK,← laplacian_levi_eq g hφ] at second
  change (∫ x, φ x * L K x - K x * L φ x ∂μ) = 0 at second
  rw [integral_sub h₃ h₁] at second
  have green := integral_gradient_pairing_eq_neg_laplacian_of_compact_left g
    (hφ.mul hK) hf hc.mul_right
  have prod (x : M) : D (φ * K) x = φ x * D K x + K x * D φ x := by
    change g.inner x (gradientFun g (fun y => φ y * K y) x) (gradientFun g f x) = _
    dsimp only [D]
    rw [gradientFun_mul g (hφ.mdifferentiable (by simp) x) (hK.mdifferentiable (by simp) x)]
    simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul]
  change (∫ x, D (φ * K) x ∂μ) = -∫ x, (φ x * K x) * L f x ∂μ at green
  simp_rw [prod,mul_assoc] at green
  rw [integral_add h₄ h₂] at green
  simp_rw [mul_sub,mul_add]
  rw [integral_sub h₁ h₂,integral_add sum h₅,integral_add h₃ h₄]
  linarith only [green,second]

end RicciFlow.VolumeDichotomy
