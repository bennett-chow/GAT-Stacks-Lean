/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSpatialCutoff
import OriginalProfileIntegralSources

/-! # Cutoffs compatible with a prescribed sequence of shrinking rows -/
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

/-- Add the scaled cutoff energy to any vanishing sequence of physical
integrals, in particular the profile energy. The lags are fixed first. -/
def nativeSampledCutoffsContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  ∀ (a T : ℝ) (W : TopologicalSpace.Opens M), nativeUniformOpenLog S a T W →
    ∀ (q : ℕ → ℝ) (ν : ℕ → Measure M) (B : ℕ → M → ℝ),
      let t := fun i => T - q i
      let g := fun i => S.family.metric (t i)
      let μ := fun i => riemannianVolumeMeasure II M (g i)
      (∀ i, t i ∈ Ioo a T ∧ IsProbabilityMeasure (ν i) ∧
        (∀ᵐ x ∂ν i, x ∈ (W : Set M)) ∧ ∃ K : ℝ, ν i ≤ ENNReal.ofReal K • μ i) →
      (∀ i, Integrable (B i) (ν i)) →
      Tendsto (fun i => ∫ x, B i x ∂ν i) atTop (𝓝 0) →
      ∃ χ : ℕ → Sc,
        let C := fun i x => B i x + q i * normGradSqFun (g i) (χ i) x
        (∀ i, HasCompactSupport (χ i) ∧ tsupport (χ i : M → ℝ) ⊆ (W : Set M) ∧
          (∀ x, χ i x ∈ Icc 0 1) ∧
          (∀ x ∉ tsupport (χ i : M → ℝ), χ i x = 0 ∧ mvfderiv II (χ i) x = 0) ∧
          Integrable (fun x => 1 - χ i x) (ν i) ∧
          (∫ x, 1 - χ i x ∂ν i) ≤ 1 / ((i : ℝ) + 1) ∧
          Integrable (C i) (ν i)) ∧
        Tendsto (fun i => ∫ x, 1 - χ i x ∂ν i) atTop (𝓝 0) ∧
        Tendsto (fun i => ∫ x, C i x ∂ν i) atTop (𝓝 0)

/-- The tolerance is chosen by index. No estimate uniform in the
density ceiling or in the exhaustion index is required. -/
theorem native_sampled_cutoffs {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeSampledCutoffsContract S := by
  intro a T W ho q ν B t g μ hrow hi hlim
  let δ := fun i : ℕ => 1 / ((i : ℝ) + 1)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hd (i) : 0 < δ i := by unfold δ; positivity
  choose K hK using fun i => (hrow i).2.2.2
  choose χ hc ht hu hz hi' ha hg hb using fun i =>
    native_spatial_cutoff S a T W ho (t i) (hrow i).1 (ν i) (K i) (hrow i).2.1
      (hrow i).2.2.1 (hK i) (δ i) (hd i)
  refine ⟨χ, fun i => ⟨hc i, ht i, hu i, hz i, hi' i, ha i, (hi i).add ((hg i).const_mul _)⟩,
    squeeze_zero (fun i => integral_nonneg fun x => sub_nonneg.mpr (hu i x).2) ha hδ, ?_⟩
  have he (i) : T - t i = q i := sub_sub_cancel _ _
  have hq (i) : 0 ≤ q i := (he i) ▸ sub_nonneg.mpr (hrow i).1.2.le
  have hsmall : Tendsto (fun i => q i * ∫ x, normGradSqFun (g i) (χ i) x ∂ν i)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun i => mul_nonneg (hq i)
      (integral_nonneg (normGradSqFun_nonneg _ _))) ?_ hδ
    intro i
    have h := hb i
    rw [he] at h
    exact h
  have h := hlim.add hsmall
  rw [add_zero] at h
  apply h.congr'
  filter_upwards with i
  rw [integral_add (hi i) ((hg i).const_mul _), integral_const_mul]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_sampled_cutoffs))

end DifferentialGeometry.PDE.RicciFlow
end
