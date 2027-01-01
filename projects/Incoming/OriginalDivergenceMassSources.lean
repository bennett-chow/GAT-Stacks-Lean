/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeRowDivergence
import OriginalLateSmoothingSources

/-! # Mass control for sampled vector fields -/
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

/-- Transfer the integrated flux estimate back to the actual unweighted
vector V and the sampled covariant energy in the probability row. -/
def nativeDivergenceMassContract (g : Met) : Prop :=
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
      Integrable m ν ∧ Integrable (fun x => d x ^ 2) ν ∧
        |2 * q * (∫ x, d x ^ 2 ∂ν) - ∫ x, m x ∂ν| ≤
          2 * q * ((∫ x, A x ∂ν) + Real.sqrt (∫ x, S x ∂ν))

open private fisher_reweight from RicciFlow.Geometry.Flow.RicciFlow.NativeFisherAction
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- Use the normalized flux of precisely ρV and undo the reweighting
on the mass and covariant gradient terms. -/
theorem native_divergence_mass (g : Met) : nativeDivergenceMassContract g := by
  unfold nativeDivergenceMassContract
  intro μ ρ k hp he hc ν hν hf V q hq d A S m hu ha hs
  obtain ⟨hA, _, _, _, hi⟩ := native_row_divergence g ρ V hp hu
  have hd := hi ν ha hf
  have hm : Integrable m ν := by
    refine (integrable_const (μ := ν) (1 : ℝ)).mono'
      (contMDiff_g_inner_of_smooth_sections g V V).continuous.aestronglyMeasurable ?_
    exact ae_of_all _ fun x =>
      (Real.norm_of_nonneg (metric_inner_self_nonneg g x (V x))).trans_le (hu x)
  refine ⟨hm, hd, ?_⟩
  let W := smoothSmul ρ ρ.contMDiff V
  have hX : smoothSmul (fun y => (ρ y)⁻¹) (ρ.contMDiff.inv₀ fun y => (hp y).ne') W = V := by
    apply ContMDiffSection.ext
    intro y
    exact inv_smul_smul₀ (hp y).ne' (V y)
  have H := native_soliton_divergence_estimate g ρ hp k he hc hν W q hq
  have hw := fisher_reweight μ k he hp
  have hA' : ambientGradientSquare g V = A := funext hA
  dsimp only at H
  rw [hX, hA'] at H
  have hb := H hu hd ((hw A).1.mp ha) hs
  rw [(hw m).2, (hw A).2]
  exact hb

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_divergence_mass))

end DifferentialGeometry.PDE.RicciFlow
end
