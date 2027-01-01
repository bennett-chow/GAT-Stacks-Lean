/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeProjectedSmooth
import OriginalShiftedActionSources

/-! # The Hermitian action input to scalar gradient control -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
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
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace


/-- The projected norm and its time-integrated action use the same limiting heat. -/
def nativeHeatHermitianActionContract {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) : Prop :=
  IsSolutionOn S →
  ∀ (f : ℝ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (s c K V B : ℝ), s < c → 0 ≤ K → 0 ≤ V →
    Ioo s c ⊆ D.regular →
    let g := S.family.metric
    let J := fun x : M => (ComplexManifold.canonicalRealTangentJ x).toLinearMap
    (∀ t ∈ Ioo s c, IsKahler (g t)) →
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => f p.1 p.2) (Ioo s c ×ˢ (univ : Set M)) →
    nativeHeatExhaustion g f s c K V B →
    ∀ b ∈ Ioo s c, ∀ a ∈ Ioo s b,
      slabAction S a (b - a) (fun t x => rowHermitianSquare (g t) (f t) x (J x))

/-- Supply joint continuity directly from Kähler geometry and joint smoothness of f. -/
theorem native_heat_hermitian_action {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) : nativeHeatHermitianActionContract S := by
  intro hS f s c K V B hsc hk hv hr g J hg hf he b hb a ha
  have h := native_projected_smooth S hS f (Ioo s c) isOpen_Ioo hr hg hf
  exact (native_hermitian_slabs S hS f s c K V B hsc hk hv hr he h.continuousOn b hb a ha).1

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_heat_hermitian_action))

end DifferentialGeometry.PDE.RicciFlow
end
