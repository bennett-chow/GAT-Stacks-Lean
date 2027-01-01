import RicciFlow.CheegerNaber2015.SectionNorm.ZeroSet.Profile
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green.Identities
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared

/-! Uniform control of the derivative energy in a shrinking smooth cutoff layer. -/

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Integral.Measure Integral.DivergenceTheorem
  Analysis.CutoffProfile

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Green's formula gives one bound independent of all positive energy scales.
The smooth energy a need not be proper and the base can be an open manifold. -/
theorem exists_uniform_integral_cutoff_slope_normGradSq_le (g : SmoothRiemannianMetric I M)
    (a η : C^∞⟮I, M; ℝ⟯) (hc : HasCompactSupport (η : M → ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε →
      (∫ x, η x * slope ε (a x) * normGradSqFun g a x ∂riemannianVolumeMeasure I M g) ≤ C := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let X := smoothSmul (I := I) (η : M → ℝ) η.contMDiff (gradG g a)
  have hX : HasCompactSupport X := hc.smul_right
  let d := divergenceG g X
  have hd : Integrable d μ :=
    (divergence_g_contMDiff g X).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_divergence_g g hX)
  refine ⟨∫ x, |d x| ∂μ, integral_nonneg (fun x => abs_nonneg _), fun ε _ => ?_⟩
  let θ : C^∞⟮I, M; ℝ⟯ := ⟨fun y => scaled ε (a y), (scaled_contDiff ε).contMDiff.comp a.contMDiff⟩
  have hIBP := integral_tangentSectionAction_eq_neg_integral_smul_divergence g θ.contMDiff X hX
  have heq (x : M) : tangentSectionAction X (θ : M → ℝ) x =
      -(η x * slope ε (a x) * normGradSqFun g a x) := by
    rw [tangentSectionAction_eq_inner_grad_g g θ]
    change g.inner x (η x • gradientFun g a x) (gradientFun g (fun y => scaled ε (a y)) x) = _
    rw [gradientFun_comp g ((scaled_contDiff ε).differentiable (by simp) _)
      (a.contMDiff.mdifferentiableAt (by simp)), deriv_scaled]
    simp only [map_smul, smul_apply, smul_eq_mul]
    change -slope ε (a x) * (η x * normGradSqFun g a x) = _
    ring
  simp_rw [heq] at hIBP
  rw [integral_neg, neg_inj] at hIBP
  rw [hIBP]
  have hint : Integrable (fun x => θ x * d x) μ :=
    ((θ.contMDiff.continuous.mul (divergence_g_contMDiff g X).continuous)
      |>.integrable_of_hasCompactSupport
      (hasCompactSupport_divergence_g g hX).mul_left)
  apply integral_mono hint hd.abs
  intro x
  exact (le_abs_self _).trans (by
    change |value (a x / ε) * d x| ≤ |d x|
    rw [abs_mul, abs_of_nonneg (mem_Icc (a x / ε)).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (mem_Icc _).2)

end DifferentialGeometry
