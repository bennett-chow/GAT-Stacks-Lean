/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeInteriorEndpoint

/-! # Measurable rotated tests and the differential sign -/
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

/-- Moving the rotation from the test to the gradient introduces a minus
sign. The measurable test lives on the actual tangent bundle. -/
def nativeRotationTestContract (g : Met) : Prop :=
  CanonicalKahlerPotential.IsKahler g →
    let J := fun x : M => ComplexManifold.canonicalRealTangentJ x
    (∀ Z : ∀ x : M, TangentSpace II x,
      @Measurable M (TangentBundle II M) (borel M) (borel (TangentBundle II M))
        (fun x => (⟨x, Z x⟩ : TangentBundle II M)) →
      @Measurable M (TangentBundle II M) (borel M) (borel (TangentBundle II M))
        (fun x => (⟨x, J x (Z x)⟩ : TangentBundle II M))) ∧
    ∀ u : Sc, ∀ x : M, ∀ w : TangentSpace II x,
      mfderiv II 𝓘(ℝ) u x (J x w) = -g.inner x (J x (gradFun g u x)) w ∧
      g.inner x (J x w) (gradFun g u x) = -g.inner x (J x (gradFun g u x)) w

omit [T2Space M] [SigmaCompactSpace M] in
/-- The canonical rotation acts continuously on total space. Skew
symmetry moves it off the vector density at each endpoint. -/
theorem native_rotation_test (g : Met) : nativeRotationTestContract g := by
  intro hg J
  constructor
  · intro Z hz
    let R : TangentBundle II M → TangentBundle II M := fun z => ⟨z.1, J z.1 z.2⟩
    have hR : Continuous R := by
      have hp : ContMDiff (ModelWithCorners.prod II II) II ∞
          (fun z : TangentBundle II M => z.1) := contMDiff_proj (TangentSpace II : M → Type _)
      have hj := (ComplexManifold.canonicalRealTangentJ (E := E) (M := M)).contMDiff_toFun
      have hi : ContMDiff (ModelWithCorners.prod II II) (ModelWithCorners.prod II II) ∞
          (id : TangentBundle II M → TangentBundle II M) := contMDiff_id
      exact ((hj.comp hp).clm_bundle_apply hi).continuous
    let : MeasurableSpace (TangentBundle II M) := borel _
    let : BorelSpace (TangentBundle II M) := ⟨rfl⟩
    exact hR.measurable.comp hz
  intro u x w
  let v := gradFun g u x
  have he := hg.1 x v (J x w)
  change g.inner x (J x v) (ComplexManifold.canonicalRealTangentJ x
    (ComplexManifold.canonicalRealTangentJ x w)) = g.inner x v (J x w) at he
  rw [ComplexManifold.canonicalRealTangentJ_sq, map_neg] at he
  exact ⟨(inner_gradFun g u x (J x w)).symm.trans he.symm, (g.symm x (J x w) v).trans he.symm⟩

end DifferentialGeometry.PDE.RicciFlow
end
