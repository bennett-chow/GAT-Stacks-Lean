/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDivergenceDifferential
import OriginalTransverseSquaresSources

/-! # The signed divergence identity before weighting -/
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

/-- The divergence of acceleration with the curvature sign and the signed
quadratic term separated before introducing any density. -/
def nativeAccelerationTraceContract (g : SmoothRiemannianMetric II M) : Prop :=
  ∀ Z : Vec, ∃ U : Vec, (∀ x, U x = LeviCivita g Z x (Z x)) ∧
    ∀ x, divergenceG g U x = mvfderiv II (divergenceG g Z) x (Z x) +
      nativeSignedTrace g Z x + ricciTensor g x (Z x) (Z x)

open private divergence_eq_sum frame_orthonormal from
  RicciFlow.Geometry.Operator.KahlerDirichletHessian
local notation "Met" => SmoothRiemannianMetric II M

omit [SigmaCompactSpace M] in
private lemma commute_acceleration (g : Met) (Y Z : Vec) (x : M) :
    LeviCivita g (fun p => LeviCivita g Z p (Z p)) x (Y x) =
      (LeviCivita g (fun p => LeviCivita g Z p (Y p)) x (Z x) -
        LeviCivita g Z x (LeviCivita g Y x (Z x))) +
      LeviCivita g Z x (LeviCivita g Z x (Y x)) +
      riemannOp (LeviCivita g) x (Y x) (Z x) (Z x) := by
  have hbr : LeviCivita g Z x (Y x) - LeviCivita g Y x (Z x) =
      VectorField.mlieBracket II Y Z x :=
    (CovariantDerivative.torsion_eq_zero_iff (cov := LeviCivita g)).mp
      (LeviCivita_torsion_eq_zero g)
      ((Y.contMDiff x).mdifferentiableAt (by simp))
      ((Z.contMDiff x).mdifferentiableAt (by simp))
  rw [riemannOp_apply_smooth (cov := LeviCivita g) Y.contMDiff Z.contMDiff Z.contMDiff,
    riemannSec_def, ← hbr, map_sub]
  unfold covApply
  abel

omit [SigmaCompactSpace M] in
/-- The derivative of the frame cancels by the torsion identity. The
remaining curvature contraction enters with a plus sign. -/
theorem native_acceleration_trace (g : Met) : nativeAccelerationTraceContract g := by
  intro Z
  let U : Vec := ⟨_, covApply_contMDiff (LeviCivita g) Z.contMDiff Z.contMDiff⟩
  refine ⟨U, fun _ => rfl, ?_⟩
  intro x
  let e := smoothOrthoFrameBasis g x
  let Y : Fin (Module.finrank ℝ E) → Vec := fun i =>
    ⟨smoothExtensionTangent x (e i), smoothExtensionTangent_contMDiff x (e i)⟩
  have he (i) : Y i x = e i := smoothExtensionTangent_eq x (e i)
  have hd := native_divergence_differential g Z Z x Y he
  have hr := ricciTensor_eq_orthonormal_trace g x (Z x) (Z x) e (frame_orthonormal g x)
  rw [← divergence_levi_eq, divergence_eq_sum, hd, hr]
  unfold nativeSignedTrace
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := congrArg (fun v => g.inner x v (Y i x)) (commute_acceleration g (Y i) Z x)
  simp only [map_add, add_apply] at h
  rw [he] at h ⊢
  exact h

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_acceleration_trace))

end DifferentialGeometry.PDE.RicciFlow
end
