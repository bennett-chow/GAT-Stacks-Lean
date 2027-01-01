/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDirichletAction
import OriginalHeatGradientClosureSources

/-! # The absolute curvature error on a Dirichlet domain -/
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

/-- The coefficient of the Laplacian square is one. The bounded multiplier
need not be the approximating Dirichlet function. -/
def nativeDirichletCurvatureContract (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) : Prop :=
  IsKahler g →
  ∀ (ρ v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (a : ℝ),
    IsCompact (domain ρ a) → RegularLevel (E := E) ρ a → LeviNonnegative g ρ a →
    (∀ x, ρ x = a → v x = 0) →
    let μ := (riemannianVolumeMeasure 𝓘(ℝ, E) M g).restrict (domain ρ a)
    let Rc := ricciBilinear g
    let R := metricScalarAt g
    let H := fun x => rowHermitianSquare g v x (ComplexManifold.canonicalRealTangentJ x).toLinearMap
    let Z := fun x => (ΔG g v x) ^ 2
    let C := fun x => R x ^ 2 / 2 + tensorSq g Rc x
    Integrable H μ ∧ Integrable Z μ ∧ Integrable C μ ∧
    2 * (∫ x, H x ∂μ) ≤ (∫ x, Z x ∂μ) ∧
    ∀ (ψ : M → ℝ) (B : ℝ), Measurable ψ → (∀ x ∈ domain ρ a, |ψ x| ≤ B) →
      let F := fun x => ψ x * (R x * ΔG g v x - 2 * tensorPair g Rc (hessFun g v) x)
      Integrable F μ ∧ (∫ x, |F x| ∂μ) ≤ (∫ x, Z x ∂μ) + B ^ 2 * ∫ x, C x ∂μ

/-- Integrate the projected curvature source against any bounded multiplier, with
no bound on the approximating Dirichlet function. -/
theorem native_dirichlet_curvature (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    nativeDirichletCurvatureContract g := by
  intro hg ρ v a hc hr hl hv μ Rc R H Z C
  let ν := riemannianVolumeMeasure 𝓘(ℝ, E) M g
  let : IsFiniteMeasureOnCompacts ν := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have he : H = tensorSq g (hermitianHessian g v) :=
    funext fun x => (native_dirichlet_action g hg v x).1
  obtain ⟨hi, hz, _, hh⟩ := (dirichletContract g hg).1 ρ v a hc hr hl hv
  have hH : Integrable H μ := he.symm ▸ (show Integrable (tensorSq g (hermitianHessian g v)) μ
    from hi)
  have hZ : Integrable Z μ := hz
  have hR : Continuous R := (metricScalar_smooth g).continuous
  have hCc : Continuous C := ((hR.pow 2).div_const 2).add (tensorSq_ricci_smooth g).continuous
  have hC : Integrable C μ :=
    hCc.continuousOn.integrableOn_compact (μ := ν) hc
  have hest : 2 * (∫ x, H x ∂μ) ≤ ∫ x, Z x ∂μ := by
    rw [he]
    change (∫ x, tensorSq g (hermitianHessian g v) x ∂μ) ≤
      (1 / 2 : ℝ) * ∫ x, Z x ∂μ at hh
    linarith only [hh]
  refine ⟨hH, hZ, hC, hest, ?_⟩
  intro ψ B hm hb F
  let A := fun x => Z x / 2 + H x + B ^ 2 * C x
  have ha : Integrable A μ := ((hZ.div_const 2).add hH).add (hC.const_mul _)
  have hk : ∀ᵐ x ∂μ, |F x| ≤ A x := by
    filter_upwards [ae_restrict_mem (μ := ν) hc.measurableSet] with x hx
    refine ((native_dirichlet_action g hg v x).2 (ψ x)).trans ?_
    have hsq : ψ x ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb x hx) 2
    exact add_le_add_right (mul_le_mul_of_nonneg_right hsq
      (add_nonneg (div_nonneg (sq_nonneg _) zero_le_two) (tensorSq_nonneg g _ _))) _
  have hf : Integrable F μ := by
    have hq := (ricci_pair_smooth g hg v).continuous
    have hfm : Measurable F := hm.mul
      ((hR.mul (Δ_g_contMDiff g v).continuous).sub (continuous_const.mul hq)).measurable
    exact ha.mono' hfm.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using hk)
  refine ⟨hf, (integral_mono_ae hf.abs ha hk).trans ?_⟩
  unfold A
  have hj : Integrable (fun x => Z x / 2 + H x) μ := (hZ.div_const 2).add hH
  rw [integral_add hj (hC.const_mul (B ^ 2)),
    integral_add (hZ.div_const 2) hH, integral_div, integral_const_mul]
  linarith only [hest]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_dirichlet_curvature))

end DifferentialGeometry.PDE.RicciFlow
end
