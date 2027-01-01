/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeScoreGreen
import OriginalDivergenceMassSources

/-! # The score estimate for a sampled coordinate -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Geometry.Riemannian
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

open Tensor0SBundle

local notation "Met" => SmoothRiemannianMetric II M

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- Retain the same vector and arbitrary (possibly misaligned)
unscaled coordinate. Use the Poincaré inequality only after Green. -/
def nativeCoordinateScoreContract (g : Met) : Prop :=
  let μ := riemannianVolumeMeasure II M g
  ∀ (ρ : Sc) (k : Lp ℝ 2 μ), (∀ x, 0 < ρ x) → ⇑ρ =ᵐ[μ] k → hasRowCutoffs g ρ →
    let ν := nativeRowMeasure μ k
    IsProbabilityMeasure ν →
    Integrable (normGradSqFun g (fun x => Real.log (ρ x))) ν →
    ∀ (V : Vec) (q : ℝ), 0 < q →
      let d := nativeRowDiv g ρ V
      let A := frobeniusSqGradVector g V
      let S := nativeSolitonSquare g ρ q
      let m := fun x => g.inner x (V x) (V x)
      (∀ x, m x ≤ 1) → Integrable A ν → Integrable S ν →
      ∀ f : Sc, let Y := fun x => gradFun g f x - V x
        let E₀ := fun x => g.inner x (Y x) (Y x)
        let R := fun x => Real.sqrt q * d x + (f x / Real.sqrt q) / 2
        Integrable (fun x => f x ^ 2) ν → Integrable (normGradSqFun g f) ν →
        (∫ x, f x ^ 2 ∂ν) ≤ 2 * q * (∫ x, normGradSqFun g f x ∂ν) →
        Integrable E₀ ν ∧ Integrable (fun x => R x ^ 2) ν ∧
          (∫ x, R x ^ 2 ∂ν) ≤ q * ((∫ x, A x ∂ν) + Real.sqrt (∫ x, S x ∂ν)) +
            (∫ x, E₀ x ∂ν) / 2

private lemma score_expansion {q : ℝ} (hq : 0 < q) (d f : ℝ) :
    (Real.sqrt q * d + f / Real.sqrt q / 2) ^ 2 =
      q * d ^ 2 + f * d + f ^ 2 / (4 * q) := by
  have hs := Real.sqrt_pos.mpr hq
  rw [add_sq, mul_pow, Real.sq_sqrt hq.le, div_pow, div_pow, Real.sq_sqrt hq.le]
  field_simp
  ring

private lemma score_numbers {q d f G A M E : ℝ} (hq : 0 < q)
    (hm : |2 * q * d - M| ≤ 2 * q * A) (hp : f ≤ 2 * q * G) :
    q * d + -E + f / (4 * q) ≤ q * A + (G + M - 2 * E) / 2 := by
  have hh : f / (4 * q) ≤ G / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * q)).mpr
    linarith only [hp]
  linarith only [(abs_le.mp hm).2, hh]

/-- The unscaled mismatch is retained, with coefficient one half,
before applying this estimate to the longitudinal and rotated fields. -/
theorem native_coordinate_score (g : Met) : nativeCoordinateScoreContract g := by
  unfold nativeCoordinateScoreContract
  intro μ ρ k hp he hc ν hν hF V q hq d A S m hu ha hs f Y E₀ R hf hg hv
  obtain ⟨hm, hd, hmass⟩ := native_divergence_mass g ρ k hp he hc hν hF V q hq hu ha hs
  obtain ⟨hi, hG, hgreen⟩ := native_score_green g ρ k hp he hc hν V f hu hd hf hg
  let G := fun x => g.inner x (V x) (gradFun g f x)
  have hmis : E₀ = fun x => normGradSqFun g f x + m x - 2 * G x := by
    funext x
    unfold E₀ Y m G
    simp only [map_sub, sub_apply, normGradSqFun_def]
    rw [g.symm x (gradFun g f x) (V x)]
    ring
  have hsq : (fun x => R x ^ 2) = fun x =>
      q * d x ^ 2 + f x * d x + f x ^ 2 / (4 * q) :=
    funext fun x => score_expansion hq (d x) (f x)
  rw [hmis, hsq]
  refine ⟨(hg.add hm).sub (hG.const_mul 2),
    ((hd.const_mul q).add hi).add (hf.div_const (4 * q)), ?_⟩
  have h₁ : Integrable (fun x => q * d x ^ 2 + f x * d x) ν := (hd.const_mul q).add hi
  have h₂ : Integrable (fun x => normGradSqFun g f x + m x) ν := hg.add hm
  rw [integral_add h₁ (hf.div_const (4 * q)),
    integral_add (hd.const_mul q) hi, integral_const_mul, hgreen, integral_div,
    integral_sub h₂ (hG.const_mul 2), integral_add hg hm, integral_const_mul]
  exact score_numbers hq hmass hv

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_coordinate_score))

end DifferentialGeometry.PDE.RicciFlow
end
