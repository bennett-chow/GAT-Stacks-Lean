/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeAdjointPinching
import RicciFlow.Analysis.Complex.CanonicalKahlerRicciCompatibility

/-! # Canonical rotation of the physical connection Laplacian -/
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

/-- The canonical complex structure acts on the original tangent fibers.
Both spatial operators commute pointwise. -/
def nativeRotationLaplacianContract (g : Met) : Prop :=
  CanonicalKahlerPotential.IsKahler g →
  let J := fun x : M => ComplexManifold.canonicalRealTangentJ x
  let L := rawBundleConnLap g (LeviCivita g)
  ∀ V : ∀ x : M, TangentSpace II x,
    ContMDiff II (ModelWithCorners.prod II II) ∞ (fun x => (⟨x, V x⟩ : TangentBundle II M)) →
    ∀ x : M, L (fun y => J y (V y)) x = J x (L V x) ∧
      ricciSharp g x (J x (V x)) = J x (ricciSharp g x (V x))

open CovariantDerivative

omit [SigmaCompactSpace M] in
/-- Parallelism applies first to V, then to its derivative along a
smooth frame member. The frame correction rotates as well. -/
theorem native_rotation_laplacian (g : Met) : nativeRotationLaplacianContract g := by
  intro hg J L V hv x
  refine ⟨?_, congrArg (fun f => f (V x))
    (CanonicalKahlerRicciCompatibility.ricciSharp_canonicalJ g hg.1 hg.2 x)⟩
  let D := LeviCivita g
  let : ContMDiffCovariantDerivative D ∞ :=
    leviCivitaConnectionOfMetric_contMDiffCovariantDerivative g
  have hp := CanonicalKahler.localParallel_of_closed g hg.1 hg.2
  unfold L
  rw [rawBundleConnLap_def, rawBundleConnLap_def, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  let B := smoothOrthoFrame g x i
  have hb : ContMDiff II (ModelWithCorners.prod II II) ∞ (T% B) := smoothOrthoFrame_smooth g x i
  have he : covApply D B (fun y => J y (V y)) =
      fun y => J y (covApply D B V y) := funext fun y => hp V y (hv y) (B y)
  change D (covApply D B (fun y => J y (V y))) x (B x) -
      D (fun y => J y (V y)) x (D B x (B x)) =
    J x (D (covApply D B V) x (B x) - D V x (D B x (B x)))
  rw [he, map_sub]
  exact congrArg₂ (· - ·) (hp _ x (covApply_contMDiff D hb hv x) (B x))
    (hp V x (hv x) _)

end DifferentialGeometry.PDE.RicciFlow
end
