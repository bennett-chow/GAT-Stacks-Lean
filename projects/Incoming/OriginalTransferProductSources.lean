/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeTransferProduct
import OriginalSpatialCutoffSources

/-! # Uniform error control before the late comparison time is fixed -/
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

/-- The tail depends on the fixed truncation but works simultaneously
for all admissible late comparison weights on that physical slice. -/
def nativeUniformProductContract (g : ℕ → Met) : Prop :=
  ∀ (ν : ℕ → Measure M) (ρ : ℕ → Sc) (q : ℕ → ℝ) (C : ℕ → M → ℝ) (N : ℝ),
    let L := fun i => normGradSqFun (g i) (fun x => Real.log (ρ i x))
    (∀ i, IsProbabilityMeasure (ν i) ∧ 0 < q i ∧ Integrable (C i) (ν i) ∧
      (∀ x, 0 ≤ C i x) ∧ Integrable (L i) (ν i) ∧ q i * (∫ x, L i x ∂ν i) ≤ N) →
    Tendsto (fun i => ∫ x, C i x ∂ν i) atTop (𝓝 0) →
    ∀ K δ : ℝ, 0 < δ → ∀ᶠ i in atTop, ∀ θ τ : Sc,
      let A := normGradSqFun (g i) θ
      let B := normGradSqFun (g i) τ
      Integrable A (ν i) → Integrable B (ν i) →
      q i * (∫ x, A x ∂ν i) ≤ 4 * N →
      q i * (∫ x, B x ∂ν i) ≤ (2 * K) ^ 2 * (4 * N) →
      let e := fun x => Real.sqrt (C i x)
      let F := fun x => Real.sqrt (1 + e x ^ 2 + q i * L i x + q i * A x + q i * B x)
      Integrable e (ν i) ∧ Integrable (fun x => e x * F x) (ν i) ∧
        (∫ x, e x ∂ν i) ≤ δ ∧ (∫ x, e x * F x ∂ν i) ≤ δ

omit [T2Space M] [SigmaCompactSpace M] in
/-- Fix the truncation, then the common tail, then choose admissible
weights. Only the integral of C varies in the upper bound. -/
theorem native_uniform_product (g : ℕ → Met) : nativeUniformProductContract g := by
  intro ν ρ q C N L hd hlim K δ hδ
  let c := fun i => ∫ x, C i x ∂ν i
  have hc : Tendsto c atTop (𝓝 0) := hlim
  have ht : Tendsto (fun i => Real.sqrt (c i *
      (1 + c i + 5 * N + (2 * K) ^ 2 * (4 * N)))) atTop (𝓝 0) := by
    have hf := ((hc.const_add 1).add_const (5 * N)).add_const ((2 * K) ^ 2 * (4 * N))
    simpa only [zero_mul, Real.sqrt_zero] using (hc.mul hf).sqrt
  filter_upwards [ht.eventually_lt_const hδ] with i hi
  intro θ τ A B ha hb hA hB
  obtain ⟨hν, hq, hC, hp, hl, hL⟩ := hd i
  obtain ⟨he, hf, hv, hw⟩ := native_transfer_product (ν i) hν (q i) N K (C i) (L i)
    A B hq hC hl ha hb hp (normGradSqFun_nonneg _ _) (normGradSqFun_nonneg _ _)
    (normGradSqFun_nonneg _ _) hL hA hB
  exact ⟨he, hf, hv.trans (hw.trans hi.le), hw.trans hi.le⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_uniform_product))

end DifferentialGeometry.PDE.RicciFlow
end
