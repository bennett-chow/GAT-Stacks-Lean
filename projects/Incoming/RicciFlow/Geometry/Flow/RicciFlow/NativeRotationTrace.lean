/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeRotationLaplacian

/-! # Rotated local covector tests -/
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

/-- Rotate both the field on the proper times and its terminal trace.
All restriction measures, compact carriers and clocks are unchanged. -/
def nativeRotationTraceContract (g : ℝ → Met) : Prop :=
  ∀ (ρ : ℝ → Sc) (c : ℝ) (X : ℝ → ∀ x : M, TangentSpace II x)
    (Z : ∀ x : M, TangentSpace II x),
    nativeLocalCovectorTrace g ρ c X Z →
    nativeLocalCovectorTrace g ρ c
      (fun t x => ComplexManifold.canonicalRealTangentJ x (X t x))
      (fun x => ComplexManifold.canonicalRealTangentJ x (Z x))

open ComplexManifold
open private rawJ_eq_modelJ from RicciFlow.Analysis.Complex.CanonicalRealTangentJ

/-- Pull the test back by the restricted complex structure. Its support
stays inside the original compact support. -/
theorem native_rotation_trace (g : ℝ → Met) : nativeRotationTraceContract g := by
  intro ρ c X Z ht
  unfold nativeLocalCovectorTrace
  intro hσ V μ β hb hc
  let R := fun x : V.val => canonicalRealTangentJ (E := E) (x : M)
  have he : R = fun x : V.val => canonicalRealTangentJ (E := E) x := by
    funext x
    exact (rawJ_eq_modelJ (E := E) (x : M)).trans (rawJ_eq_modelJ (E := E) x).symm
  let γ : Yuan.MovingSourceTrace.CovectorField II V.val := fun x => (β x).comp (R x)
  have hγ : Pro.MovingMass.CovSmooth γ := by
    unfold γ
    rw [he]
    unfold Pro.MovingMass.CovSmooth at hb
    exact hb.clm_bundle_comp (canonicalRealTangentJ (E := E) (M := V.val)).contMDiff_toFun
  have hs : IsCompact (closure {x : V.val | γ x ≠ 0}) := by
    refine hc.of_isClosed_subset isClosed_closure (closure_mono ?_)
    intro x hx h
    apply hx
    change β x = 0 at h
    unfold γ
    rw [h]
    rfl
  exact ht V γ hγ hs

end DifferentialGeometry.PDE.RicciFlow
end
