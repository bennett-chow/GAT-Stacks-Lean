/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeWeightedFlux
import OriginalDivergenceDifferentialSources

/-! # The weighted divergence square with the original soliton defect -/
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

/-- The smooth flux is fixed before the positive soliton lag is supplied. -/
def nativeSolitonDivergenceSquareContract (g : Met) : Prop :=
  ∀ (ρ : Sc) (hp : ∀ x, 0 < ρ x) (W : Vec),
    let X := smoothSmul (fun y => (ρ y)⁻¹) (ρ.contMDiff.inv₀ fun y => (hp y).ne') W
    let d := rowAdjointDivergence g ρ W
    ∃ R : Vec, (∀ x, R x = d x • W x - ρ x • LeviCivita g X x (X x)) ∧
      ∀ q : ℝ, 0 < q → ∀ x, d x ^ 2 = (ρ x)⁻¹ * divergenceG g R x +
        nativeSignedTrace g X x + nativeSolitonDefect g ρ q x (X x) (X x) +
        g.inner x (X x) (X x) / (2 * q)

omit [SigmaCompactSpace M] in
/-- Use the actual acceleration from the unweighted curvature identity.
The lag is arbitrary and the field and flux are both independent of it. -/
theorem native_soliton_divergence_square (g : Met) :
    nativeSolitonDivergenceSquareContract g := by
  intro ρ hp W X d
  obtain ⟨U, hu, ha⟩ := native_acceleration_trace g X
  obtain ⟨R, hR, hr⟩ := native_weighted_flux g ρ hp W U hu
  refine ⟨R, fun x => (hR x).trans (by rw [hu]), ?_⟩
  intro q hq x
  have hs : nativeSolitonDefect g ρ q x (X x) (X x) =
      ricciTensor g x (X x) (X x) -
      hessFun g (fun y => Real.log (ρ y)) x (X x) (X x) -
      (1 / (2 * q)) * g.inner x (X x) (X x) := by
    simp only [nativeSolitonDefect, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rfl
  have hflux : divergenceG g R x = ρ x * (d x ^ 2 +
      mvfderiv II (divergenceG g X) x (X x) +
      hessFun g (fun y => Real.log (ρ y)) x (X x) (X x) - divergenceG g U x) := hr x
  rw [hflux, inv_mul_cancel_left₀ (hp x).ne', ha, hs]
  field_simp
  ring

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_soliton_divergence_square))

end DifferentialGeometry.PDE.RicciFlow
end
