/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeTransverseSquares
import DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.TriangularJets
import DifferentialGeometry.Geometry.Curvature.Bochner.OrthonormalFrameTrace

/-! # Differentiate the trace of the covariant derivative -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

open DifferentialGeometry.Geometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.DivergenceTheorem
local notation "Met" => SmoothRiemannianMetric II M
local notation "Vec" => Cₛ^∞⟮II; E, (fun p : M => TangentSpace II p)⟯
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- The trace of the square of the derivative, without a transpose. -/
def nativeSignedTrace (g : Met) (Z : Vec) (x : M) : ℝ :=
  let e := smoothOrthoFrameBasis g x
  let D := LeviCivita g Z x
  ∑ i, g.inner x (D (D (e i))) (e i)

/-- Trace the second derivative of Z in the direction X. The frame
extensions need only match the prescribed basis at the given point. -/
def nativeDivergenceDifferentialContract (g : Met) : Prop :=
  ∀ (Z X : Vec) (x : M) (Y : Fin (Module.finrank ℝ E) → Vec),
    (∀ i, Y i x = smoothOrthoFrameBasis g x i) →
    mvfderiv II (divergenceG g Z) x (X x) =
      ∑ i, g.inner x (LeviCivita g (fun p => LeviCivita g Z p (Y i p)) x (X x) -
        LeviCivita g Z x (LeviCivita g (Y i) x (X x))) (Y i x)

open DifferentialGeometry.Tensor.RSTensor
open private metricDualField metricDualField_totalNabla_apply from
  DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.TriangularJets
open private totalNabla_eval_two frame_orthonormal divergence_eq_sum trace_tensor_eq_sum from
  RicciFlow.Geometry.Operator.KahlerDirichletHessian

local notation "Two" => Tensor0SField (I := II) (M := M) (n := ∞) 2
private local instance : IsManifold II 1 M := IsManifold.of_le (n := ∞) (by decide)

omit [SigmaCompactSpace M] in
private lemma lowered_gradient (g : Met) (Z : Vec) :
    ∃ A : Two, ∀ x Y U, A x ![Y, U] = g.inner x (LeviCivita g Z x Y) U := by
  let β := metricDualField (I := II) g Z
  let A : Two := totalNabla0S 1 (LeviCivita g) β
    (totalNabla0S_regularity 1 (LeviCivita g) (metricCov_smooth g) β)
  exact ⟨A, fun x Y U =>
    metricDualField_totalNabla_apply (LeviCivita g) g (LeviCivita_isMetricCompatible g) Z x Y U⟩

omit [SigmaCompactSpace M] in
private lemma gradient_slot (g : Met) (Z X Y : Vec) (A : Two)
    (hA : ∀ x V U, A x ![V, U] = g.inner x (LeviCivita g Z x V) U) (x : M) :
    totalNabla0SFun 2 (LeviCivita g) A x ![X x, Y x, Y x] =
      g.inner x (LeviCivita g (fun p => LeviCivita g Z p (Y p)) x (X x) -
        LeviCivita g Z x (LeviCivita g Y x (X x))) (Y x) := by
  have h := totalNabla_eval_two g A X Y Y x
  have hi := covApply_contMDiff (LeviCivita g) Y.contMDiff Z.contMDiff
  have hm := (LeviCivita_isMetricCompatible g).mvfderiv_inner (X x)
    (hi.mdifferentiable (by simp) x) (Y.contMDiff.mdifferentiable (by simp) x)
  simp only [hA] at h
  unfold covApply at hm
  rw [h, hm, map_sub, sub_apply]
  ring

omit [SigmaCompactSpace M] in
/-- Express divergence as a smooth metric trace before differentiating
it. Smooth extensions of single vectors suffice at the final point. -/
theorem native_divergence_differential (g : Met) :
    nativeDivergenceDifferentialContract g := by
  intro Z X x Y hY
  obtain ⟨A, hA⟩ := lowered_gradient g Z
  have ht : (fun p => metricTracePair0SAt g (A p)) = divergenceG g Z := by
    funext p
    rw [trace_tensor_eq_sum g p (A p) _ (frame_orthonormal g p),
      ← divergence_levi_eq, divergence_eq_sum]
    simp only [hA]
    rfl
  let e := smoothOrthoFrameBasis g x
  have hi := metricInverseInBasis_of_orthonormal g e (frame_orthonormal g x)
  have h := differential_metricTrace_eq_trace_totalNabla_inBasis (LeviCivita g) g
    (LeviCivita_isMetricCompatible g) A e identityInvMetric hi (X x)
  simp only [differential1FormFun_apply_eq_mvfderiv, ht] at h
  have hsum : mvfderiv II (divergenceG g Z) x (X x) =
      ∑ i, totalNabla0SFun 2 (LeviCivita g) A x ![X x, e i, e i] := by
    have hv (V U : TangentSpace II x) : vec3 (X x) V U = ![X x, V, U] := by
      ext i
      fin_cases i <;> rfl
    simpa [identityInvMetric, diagonalInvMetric, hv] using h
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show e i = Y i x from (hY i).symm]
  exact gradient_slot g Z X (Y i) A hA x

end DifferentialGeometry.PDE.RicciFlow
end
