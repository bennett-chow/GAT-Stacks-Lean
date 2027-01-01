/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativePlaneLift
import OriginalTransferProductSources

/-! # The two signed profile errors on the original fields -/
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

/-- Use the same test and the same measured coordinates for both fluxes. -/
def nativeLiftedScoresContract (g : Met) : Prop :=
  CanonicalKahler.Hermitian g →
  DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) = 0 →
  ∀ (ρ u v : Sc) (q w : ℝ), 0 < q → ∀ (f h : ℝ → ℝ),
    ContDiff ℝ ∞ f → ContDiff ℝ ∞ h →
    let X := fun x => (u x - w) / Real.sqrt q
    let Y := fun x => v x / Real.sqrt q
    let V := gradG g u
    let H := nativeQuarterTurn V
    ∃ W : Sc, (∀ x, W x = f (X x) * h (Y x)) ∧ ∀ x,
      let Z := gradFun g v x - H x
      let m := g.inner x (V x) (V x)
      let r := Real.sqrt q * nativeRowDiv g ρ V x + X x / 2
      let t := Real.sqrt q * nativeRowDiv g ρ H x + Y x / 2
      let a := deriv f (X x) * h (Y x)
      let b := f (X x) * deriv h (Y x)
      let P := nativePlaneDerivative f (X x) * h (Y x)
      let R := f (X x) * nativePlaneDerivative h (Y x)
      nativeScaledFlux g ρ V (Real.sqrt q) W x - P =
        W x * r + a * (m - 1) + b * g.inner x (V x) Z ∧
      nativeScaledFlux g ρ H (Real.sqrt q) W x - R =
        W x * t + b * (m - 1 + g.inner x (H x) Z)

omit [SigmaCompactSpace M] in
/-- Keep the actual transverse gradient in the lift until both inner
products with the rotated field have been evaluated. -/
theorem native_lifted_scores (g : Met) : nativeLiftedScoresContract g := by
  intro hg hc ρ u v q w hq f h hf hh X Y V H
  obtain ⟨W, hW, dW⟩ := native_plane_lift g u v q w hq f h hf hh
  obtain ⟨hJ, _⟩ := native_score_pair g hg hc V
  refine ⟨W, hW, ?_⟩
  intro x Z m r t a b P R
  have h₁ : g.inner x (H x) (H x) = m := (hJ x).1
  have h₂ : g.inner x (V x) (H x) = 0 := (hJ x).2
  have h₃ : g.inner x (H x) (V x) = 0 := (g.symm x _ _).trans h₂
  have h₄ : gradFun g v x = Z + H x := (sub_add_cancel _ _).symm
  have hd (A : Vec) : nativeScaledFlux g ρ A (Real.sqrt q) W x =
      a * g.inner x (A x) (V x) + b * g.inner x (A x) (Z + H x) +
        Real.sqrt q * W x * nativeRowDiv g ρ A x := by
    unfold nativeScaledFlux
    rw [dW, h₄]
    rfl
  rw [hd V, hd H, map_add, map_add, h₁, h₂, h₃, hW]
  unfold P R nativePlaneDerivative a b r t m X Y
  constructor <;> ring

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_lifted_scores))

end DifferentialGeometry.PDE.RicciFlow
end
