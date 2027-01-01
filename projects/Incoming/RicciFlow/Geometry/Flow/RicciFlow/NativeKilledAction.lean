/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDirichletEnergyLimit
import RicciFlow.Geometry.Flow.RicciFlow.NativeTimeAction

/-! # Ambient curvature cost for the killed heat -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace


/-- Spatial approximation at one time, without any measurable choice of the sequence. -/
def nativeDirichletApproximation (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (ρ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (a : ℝ) (u : M → ℝ) : Prop :=
  let μ := (riemannianVolumeMeasure 𝓘(ℝ, E) M g).restrict (domain ρ a)
  let T := fun (f : M → ℝ) x => f x ^ 2 + normGradSqFun g f x
  let D := fun x => (laplacian (LeviCivita g) g u x) ^ 2
  Integrable (T u) μ ∧ Integrable D μ ∧
  ∃ v : ℕ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯, (∀ j x, ρ x = a → v j x = 0) ∧
    Tendsto (fun j => ∫ x, T (v j) x ∂μ) atTop (𝓝 (∫ x, T u x ∂μ)) ∧
    (∀ᵐ x ∂μ, Tendsto (fun j => v j x) atTop (𝓝 (u x)) ∧
      Tendsto (fun j => gradFun g (v j) x) atTop (𝓝 (gradFun g u x))) ∧
    (∀ᵐ x ∂μ, ∀ Y Z : TangentSpace 𝓘(ℝ, E) x,
      Tendsto (fun j => hessFun g (v j) x Y Z) atTop (𝓝 (hessFun g u x Y Z))) ∧
    Tendsto (fun j => ∫ x, (ΔG g (v j) x) ^ 2 ∂μ) atTop (𝓝 (∫ x, D x ∂μ))

/-- The scalar energy and its signed curvature contribution on any subdomain. -/
def nativeKilledCostContract (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) : Prop :=
  ∀ (Ω : Set M) (u : M → ℝ) (K V B : ℝ),
    let ν := riemannianVolumeMeasure 𝓘(ℝ, E) M g
    let μ := ν.restrict Ω
    let R := metricScalarAt g
    let C := fun x => R x ^ 2 / 2 + tensorSq g (ricciBilinear g) x
    let Y := fun x => u x ^ 2
    let U := fun x => R x * Y x
    IsFiniteMeasure ν → ν.real univ ≤ V → Integrable C ν →
    (∀ᵐ x ∂μ, -K ≤ R x) → AEStronglyMeasurable u μ → (∀ᵐ x ∂μ, |u x| ≤ B) →
    Integrable Y μ ∧ Integrable U μ ∧ (∫ x, Y x ∂μ) ≤ V * B ^ 2 ∧
    -K * (∫ x, Y x ∂μ) ≤ (∫ x, U x ∂μ) ∧
    |∫ x, U x ∂μ| ≤ B ^ 2 * (V + ∫ x, C x ∂ν) ∧ (∫ x, C x ∂μ) ≤ ∫ x, C x ∂ν

/-- Bound both signed terms using the ambient cost. The pointwise majorant
for the absolute scalar curvature needs no Ricci lower bound. -/
theorem native_killed_cost (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    nativeKilledCostContract g := by
  intro Ω u K V B ν μ R C Y U hf hv hc hr hm hb
  have hcn (x : M) : 0 ≤ C x :=
    add_nonneg (div_nonneg (sq_nonneg _) zero_le_two) (tensorSq_nonneg _ _ _)
  have hci : (∫ x, C x ∂μ) ≤ ∫ x, C x ∂ν :=
    setIntegral_le_integral hc (Eventually.of_forall hcn)
  have hvol : μ.real univ ≤ V := by
    have h := setIntegral_le_integral (s := Ω)
      (integrable_const (μ := ν) (1 : ℝ)) (Eventually.of_forall fun _ => zero_le_one)
    rw [integral_const, integral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h
    exact h.trans hv
  have hy (x) : 0 ≤ Y x := sq_nonneg _
  have hys : ∀ᵐ x ∂μ, Y x ≤ B ^ 2 := by
    filter_upwards [hb] with x hx
    unfold Y
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hY : Integrable Y μ := by
    refine (integrable_const (B ^ 2)).mono'
      (by simpa only [Y, sq, Pi.mul_def] using hm.mul hm) ?_
    filter_upwards [hys] with x hx
    rwa [Real.norm_eq_abs, abs_of_nonneg (hy x)]
  have h₁ : Integrable (fun x => 1 + C x) μ := (integrable_const _).add hc.restrict
  have h₂ := h₁.const_mul (B ^ 2)
  have hu : ∀ᵐ x ∂μ, |U x| ≤ B ^ 2 * (1 + C x) := by
    filter_upwards [hys] with x hx
    unfold U
    rw [abs_mul, abs_of_nonneg (hy x), mul_comm]
    refine mul_le_mul hx ?_ (abs_nonneg _) (sq_nonneg _)
    unfold C
    nlinarith only [sq_nonneg (|R x| - 1), sq_abs (R x),
      tensorSq_nonneg g (ricciBilinear g) x]
  have hR : Continuous R := (metricScalar_smooth g).continuous
  have hU : Integrable U μ := by
    refine h₂.mono' (hR.aestronglyMeasurable.mul hY.1) ?_
    simpa only [Real.norm_eq_abs] using hu
  refine ⟨hY, hU, ?_, ?_, ?_, hci⟩
  · refine (integral_mono_ae hY (integrable_const _) hys).trans ?_
    rw [integral_const, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right hvol (sq_nonneg _)
  · rw [← integral_const_mul]
    refine integral_mono_ae (hY.const_mul _) hU ?_
    filter_upwards [hr] with x hx
    exact mul_le_mul_of_nonneg_right hx (hy x)
  refine abs_integral_le_integral_abs.trans ((integral_mono_ae hU.abs h₂ hu).trans ?_)
  rw [integral_const_mul, integral_add (integrable_const _) hc.restrict,
    integral_const, smul_eq_mul, mul_one]
  exact mul_le_mul_of_nonneg_left (add_le_add hvol hci) (sq_nonneg _)

end DifferentialGeometry.PDE.RicciFlow
end
