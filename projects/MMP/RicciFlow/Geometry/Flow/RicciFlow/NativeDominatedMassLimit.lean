/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeLiftedCutTest

/-! # From captured mass to convergence of dominated rows -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {X : Type*} [MeasurableSpace X]

/-- No monotonicity in the approximation index is needed. The
dominating probability density can be replaced by any representative. -/
def nativeDominatedMassLimitContract (μ : Measure X) : Prop :=
  ∀ (B : ℝ) (Z : ℕ → X → ℝ) (k : X → ℝ),
    Integrable k μ → (∫ x, k x ∂μ) = 1 → (∀ᵐ x ∂μ, k x ≤ B) →
    (∀ j, Integrable (Z j) μ ∧ (∀ᵐ x ∂μ, 0 ≤ Z j x ∧ Z j x ≤ k x)) →
    (∀ j, let D := 1 - ∫ x, Z j x ∂μ
      (∫ x, |Z j x - k x| ∂μ) = D ∧
        Integrable (fun x => (Z j x - k x) ^ 2) μ ∧
        (∫ x, (Z j x - k x) ^ 2 ∂μ) ≤ B * D) ∧
    ((∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, 1 - ε < ∫ x, Z j x ∂μ) →
      ∀ f : X → ℝ, f =ᵐ[μ] k → TendstoInMeasure μ Z atTop f)

/-- The L¹ error is exactly the mass deficit, with one factor of
the cap for the squared L² error. -/
theorem native_dominated_mass_limit (μ : Measure X) :
    nativeDominatedMassLimitContract μ := by
  intro B Z k hi hm hb hz
  have err (j : ℕ) : (∫ x, |Z j x - k x| ∂μ) = 1 - ∫ x, Z j x ∂μ := by
    rw [← hm, ← integral_sub hi (hz j).1]
    apply integral_congr_ae
    filter_upwards [(hz j).2] with x hx
    exact (abs_sub_comm _ _).trans (abs_of_nonneg (sub_nonneg.mpr hx.2))
  constructor
  · intro j D
    have h := ((hz j).1.sub hi).abs.const_mul B
    have he : ∀ᵐ x ∂μ, (Z j x - k x) ^ 2 ≤ B * |Z j x - k x| := by
      filter_upwards [(hz j).2, hb] with x hx hx'
      rw [← sq_abs, sq]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx.2)]
      exact (sub_le_self _ hx.1).trans hx'
    have hj : Integrable (fun x => (Z j x - k x) ^ 2) μ := by
      refine h.mono' (((hz j).1.sub hi).1.pow 2) ?_
      filter_upwards [he] with x hx
      rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    refine ⟨err j, hj, (integral_mono_ae hj h he).trans_eq ?_⟩
    rw [integral_const_mul]
    exact congrArg (B * ·) (err j)
  intro hlim f hf
  have ht : Tendsto (fun j => ∫ x, |Z j x - k x| ∂μ) atTop (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun _ =>
      ha.trans_le (integral_nonneg fun _ => abs_nonneg _), fun ε hε => ?_⟩
    filter_upwards [hlim ε hε] with j hj
    rw [err]
    linarith only [hj]
  refine TendstoInMeasure.congr_right hf.symm ?_
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
  have hv := ENNReal.tendsto_ofReal ht
  rw [ENNReal.ofReal_zero] at hv
  refine hv.congr' (Eventually.of_forall fun j => ?_)
  have hj := (hz j).1.sub hi
  change _ = eLpNorm (Z j - k) 1 μ
  rw [eLpNorm_one_eq_lintegral_enorm hj.1, ← ofReal_integral_norm_eq_lintegral_enorm hj]
  simp only [Pi.sub_apply, Real.norm_eq_abs]

end DifferentialGeometry.PDE.RicciFlow
end
