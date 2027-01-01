/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeFluxIntegration
import OriginalFluxBoundsSources

/-! # Scaled divergence estimate on the actual probability row -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

open DifferentialGeometry.Geometry DifferentialGeometry.Integral.DivergenceTheorem
local notation "Sc" => C^∞⟮II, M; ℝ⟯

local notation "PP" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
local notation "Vec" => Cₛ^∞⟮II; E, (fun p : M => TangentSpace II p)⟯

open DifferentialGeometry.Tensor.Coordinates

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

local notation "Met" => SmoothRiemannianMetric II M

/-- The error in using the divergence square to measure mass is controlled
by the two original energies. The lag need not equal the adjoint duration. -/
def nativeSolitonDivergenceEstimateContract (g : Met) : Prop :=
  let μ := riemannianVolumeMeasure II M g
  ∀ (ρ : Sc) (hp : ∀ x, 0 < ρ x) (k : Lp ℝ 2 μ), ⇑ρ =ᵐ[μ] k → hasRowCutoffs g ρ →
    let ν := nativeRowMeasure μ k
    IsProbabilityMeasure ν → ∀ (W : Vec) (q : ℝ), 0 < q →
    let X := smoothSmul (fun y => (ρ y)⁻¹) (ρ.contMDiff.inv₀ fun y => (hp y).ne') W
    let d := rowAdjointDivergence g ρ W
    let A := ambientGradientSquare g X
    let S := nativeSolitonSquare g ρ q
    (∀ x, g.inner x (X x) (X x) ≤ 1) →
    Integrable (fun x => d x ^ 2) ν →
    Integrable (fun x => ρ x * A x) μ → Integrable S ν →
    |2 * q * (∫ x, d x ^ 2 ∂ν) - ∫ x, ρ x * g.inner x (X x) (X x) ∂μ| ≤
      2 * q * ((∫ x, ρ x * A x ∂μ) + Real.sqrt (∫ x, S x ∂ν))

open DifferentialGeometry.Analysis
open private fisher_reweight from RicciFlow.Geometry.Flow.RicciFlow.NativeFisherAction

private lemma scale_mass {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (m d A S : Ω → ℝ) (q : ℝ) (hq : 0 < q) (hm : Integrable m ν)
    (hd : Integrable (fun x => d x ^ 2) ν)
    (hb : |∫ x, d x ^ 2 - m x / (2 * q) ∂ν| ≤ (∫ x, A x ∂ν) + Real.sqrt (∫ x, S x ∂ν)) :
    |2 * q * (∫ x, d x ^ 2 ∂ν) - ∫ x, m x ∂ν| ≤
      2 * q * ((∫ x, A x ∂ν) + Real.sqrt (∫ x, S x ∂ν)) := by
  have hq' : 0 < 2 * q := by positivity
  have ht := mul_le_mul_of_nonneg_left hb hq'.le
  have hscale (p : ℝ) : 2 * q * |p| = |2 * q * p| := by rw [abs_mul, abs_of_pos hq']
  have hcancel (p : ℝ) : 2 * q * (p / (2 * q)) = p := by field_simp
  rw [integral_sub hd (hm.div_const (2 * q)), integral_div, hscale, mul_sub, hcancel] at ht
  exact ht

/-- Apply the boundary estimate to the single normalized adjoint flux,
then return the gradient and mass to physical volume. -/
theorem native_soliton_divergence_estimate (g : Met) :
    nativeSolitonDivergenceEstimateContract g := by
  unfold nativeSolitonDivergenceEstimateContract
  intro μ ρ hp k he hc ν hν W q hq X d A S hu hd ha hs
  have hw := fisher_reweight μ k he hp
  have hA : Integrable A ν := (hw A).1.mpr ha
  let m := fun x => g.inner x (X x) (X x)
  have hm : Integrable m ν := by
    refine (integrable_const (μ := ν) (1 : ℝ)).mono'
      (contMDiff_g_inner_of_smooth_sections g X X).continuous.aestronglyMeasurable ?_
    filter_upwards [] with x
    unfold m
    rw [Real.norm_eq_abs, abs_of_nonneg (metric_inner_self_nonneg g x _)]
    exact hu x
  obtain ⟨F, _, hF, hr⟩ := native_soliton_flux_bounds g ρ hp W hu
  have hi : Integrable (fun x => g.inner x (F x) (F x)) ν := by
    refine ((hd.add hA).const_mul 2).mono'
      (contMDiff_g_inner_of_smooth_sections g F F).continuous.aestronglyMeasurable ?_
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (metric_inner_self_nonneg g x _)]
    exact hF x
  have hb := (native_flux_integration g ρ k hp he hc hν F
    (fun x => d x ^ 2 - m x / (2 * q)) A S hi (hd.sub' (hm.div_const (2 * q)))
    hA hs (fun x => tensorSq_nonneg g (nativeSolitonDefect g ρ q) x) (hr q hq)).2.2
  have ht := scale_mass ν m d A S q hq hm hd hb
  have hma : (∫ x, m x ∂ν) = ∫ x, ρ x * m x ∂μ := (hw m).2
  have haa : (∫ x, A x ∂ν) = ∫ x, ρ x * A x ∂μ := (hw A).2
  rw [hma, haa] at ht
  exact ht

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms
  native_soliton_divergence_estimate))

end DifferentialGeometry.PDE.RicciFlow
end
