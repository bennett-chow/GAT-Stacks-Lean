/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeFluxBounds
import OriginalWeightedFluxSources

/-! # The two pointwise bounds for the singular cutoff -/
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

/-- Control one flux and its divergence residual before the boundary limit. -/
def nativeSolitonFluxBoundsContract (g : Met) : Prop :=
  ∀ (ρ : Sc) (hp : ∀ x, 0 < ρ x) (W : Vec),
    let X := smoothSmul (fun y => (ρ y)⁻¹) (ρ.contMDiff.inv₀ fun y => (hp y).ne') W
    let d := rowAdjointDivergence g ρ W
    let A := ambientGradientSquare g X
    (∀ x, g.inner x (X x) (X x) ≤ 1) →
    ∃ F : Vec, (∀ x, F x = d x • X x - LeviCivita g X x (X x)) ∧
      (∀ x, g.inner x (F x) (F x) ≤ 2 * (d x ^ 2 + A x)) ∧
      ∀ q : ℝ, 0 < q → ∀ x,
        |d x ^ 2 - g.inner x (X x) (X x) / (2 * q) -
          (ρ x)⁻¹ * divergenceG g (smoothSmul ρ ρ.contMDiff F) x| ≤
          A x + Real.sqrt (nativeSolitonSquare g ρ q x)

omit [FiniteDimensional ℂ E] [T2Space M] [SigmaCompactSpace M] in
private lemma flux_length (g : Met) (x : M) (v u : TangentSpace II x)
    (d H : ℝ) (hv : g.inner x v v ≤ 1) (hu : g.inner x u u ≤ H) :
    g.inner x (d • v - u) (d • v - u) ≤ 2 * (d ^ 2 + H) := by
  have hp := metric_inner_self_nonneg g x (d • v + u)
  have ht := mul_le_of_le_one_right (sq_nonneg d) hv
  simp only [map_add, add_apply, map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul] at hp ⊢
  linarith only [hu, hp, ht]

omit [SigmaCompactSpace M] in
/-- Divide the same smooth density flux by ρ and bound the combined
error. The derivative of d is absent from both majorants. -/
theorem native_soliton_flux_bounds (g : Met) : nativeSolitonFluxBoundsContract g := by
  intro ρ hp W X d A hu
  obtain ⟨R, hr, hs⟩ := native_soliton_divergence_square g ρ hp W
  let F := smoothSmul (fun y => (ρ y)⁻¹) (ρ.contMDiff.inv₀ fun y => (hp y).ne') R
  have hf (x) : F x = d x • X x - LeviCivita g X x (X x) := by
    change (ρ x)⁻¹ • R x = _
    rw [hr, smul_sub, inv_smul_smul₀ (hp x).ne', smul_comm]
    rfl
  have he : smoothSmul ρ ρ.contMDiff F = R := by
    apply ContMDiffSection.ext
    intro y
    exact smul_inv_smul₀ (hp y).ne' (R y)
  refine ⟨F, hf, ?_, ?_⟩
  · intro x
    rw [hf]
    exact flux_length g x _ _ _ _ (hu x) (native_flux_bounds g X x (hu x)).2.1
  intro q hq x
  have h : d x ^ 2 = (ρ x)⁻¹ * divergenceG g R x + nativeSignedTrace g X x +
      nativeSolitonDefect g ρ q x (X x) (X x) + g.inner x (X x) (X x) / (2 * q) :=
    hs q hq x
  rw [he, h, add_sub_cancel_right, add_assoc, add_sub_cancel_left]
  have hb := native_flux_bounds g X x (hu x)
  exact (abs_add_le _ _).trans (add_le_add hb.1 (hb.2.2 (nativeSolitonDefect g ρ q)))

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_soliton_flux_bounds))

end DifferentialGeometry.PDE.RicciFlow
end
