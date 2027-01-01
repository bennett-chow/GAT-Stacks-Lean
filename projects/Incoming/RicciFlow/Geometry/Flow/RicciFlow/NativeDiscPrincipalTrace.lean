/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscSpatialRate

/-! # Fixed principal directions and the physical trace -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

open FCapacityCanonicalApproximation

/-- An autonomous system on an open cylinder. The compact
range clause is local in space with an arbitrary positive time
margin. The principal derivative is the total spatial derivative. -/
def nativeDiscJetSystem {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : Module.Basis (Fin (Module.finrank ℝ X)) ℝ X)
    (A : Fin (Module.finrank ℝ X) → F → X) (f : F × (X →L[ℝ] F) → F)
    (w : ℝ → X → F) (g : ℝ → X → X →L[ℝ] X →L[ℝ] ℝ)
    (s T : ℝ) (Ω : Set X) (U : Set F) : Prop :=
  let D := fun t => fderiv ℝ (w t)
  IsOpen Ω ∧ IsOpen U ∧ (∀ i, ContDiffOn ℝ ∞ (A i) U) ∧
  ContDiffOn ℝ ∞ f (U ×ˢ univ) ∧
  ContDiffOn ℝ ∞ (Function.uncurry w) (Ioo s T ×ˢ Ω) ∧
  (∀ t ∈ Ioo s T, ∀ z ∈ Ω, w t z ∈ U ∧
    (∀ i u, g t z u (A i (w t z)) = b.repr u i) ∧
    HasDerivAt (fun r => w r z)
      ((∑ i, fderiv ℝ (D t) z (b i) (A i (w t z))) + f (w t z, D t z)) t) ∧
  ∀ L : Set X, IsCompact L → L ⊆ Ω → ∀ σ ∈ Ioo s T,
    ∃ K : Set F, IsCompact K ∧ K ⊆ U ∧ ∃ R : ℝ, 1 ≤ R ∧
      ∀ t ∈ Ico σ T, ∀ z ∈ L, w t z ∈ K ∧
        (∀ u, ‖u‖ ^ 2 ≤ R * g t z u u ∧ g t z u u ≤ R * ‖u‖ ^ 2) ∧
        (∃ e : Module.Basis (Fin (Module.finrank ℝ X)) ℝ X,
          Matrix.of (fun i j => g t z (e i) (e j)) = 1) ∧
        ∀ i, ‖fderiv ℝ (fun y => A i (w t y)) z‖ ≤ R

/-- The growth constant on a compact state set precedes both
derivative arguments. No compactness is required of those arguments. -/
def nativeDiscJetGrowth {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set F)
    (f : F × (X →L[ℝ] F) → F) : Prop :=
  ∀ K : Set F, IsCompact K → K ⊆ U → ∃ C : ℝ, 0 ≤ C ∧
    ∀ x ∈ K, ∀ (d : X →L[ℝ] F) (h : X →L[ℝ] X →L[ℝ] F),
      ‖f (x, d)‖ ≤ C * (1 + ‖d‖) ∧
      ‖(fderiv ℝ f (x, d)).comp (d.prod h)‖ ≤ C * (1 + ‖d‖ ^ 2 + ‖h‖)

/-- Trace equality holds for every vector-valued bilinear
form, including Hessians of fields valued in linear maps. -/
def nativeDiscPrincipalTraceContract : Prop :=
  ∀ {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b e : Module.Basis (Fin (Module.finrank ℝ X)) ℝ X) (g : X →L[ℝ] X →L[ℝ] ℝ)
    (d : Fin (Module.finrank ℝ X) → X), Matrix.of (fun i j => g (e i) (e j)) = 1 →
    (∀ i u, g u (d i) = b.repr u i) → ∀ Q : X →L[ℝ] X →L[ℝ] F,
      ∑ i, Q (b i) (d i) = ∑ i, Q (e i) (e i)

/-- Expand first in the moving orthonormal frame and then in
the fixed basis. The sum order changes before the second expansion. -/
theorem native_disc_principal_trace : nativeDiscPrincipalTraceContract := by
  intro X F _ _ _ _ b e g d he hd Q
  have h₁ (i) : Q (b i) (d i) = ∑ j, b.repr (e j) i • Q (b i) (e j) := by
    have h := congrArg (Q (b i)) (native_frame_resolve g e he (d i))
    simpa only [_root_.map_sum, _root_.map_smul, hd] using h.symm
  simp_rw [h₁]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := congrArg (Q.flip (e j)) (b.sum_repr (e j))
  simpa only [_root_.map_sum, _root_.map_smul, ContinuousLinearMap.flip_apply] using h

end DifferentialGeometry.PDE.RicciFlow
end
