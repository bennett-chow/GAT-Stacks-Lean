/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.Codifferential
import DifferentialGeometry.Geometry.Curvature.RicciSharpSmooth
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Defs

/-!
# The Ricci covector action as a smooth bundle coefficient

The zero-order term in the one-form Hodge Laplacian acts by precomposition
with the Ricci endomorphism. We construct its actual bundle homomorphism,
prove its smoothness, and identify the induced smooth tensor field with
the curvature term in the Weitzenböck formula.
-/

noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.DifferentialForm DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Connection.Realization
open DifferentialGeometry.Integral.L2
open RicciFlow.Geometry.Manifold
open scoped Manifold ContDiff BigOperators

namespace RicciFlow.Geometry.Hodge

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

private local instance : FiberBundle E (TangentSpace I : M → Type _) :=
  TangentSpace.fiberBundle (I := I) (M := M)
private local instance : VectorBundle ℝ E (TangentSpace I : M → Type _) :=
  TangentSpace.vectorBundle (I := I) (M := M)

/-- The Ricci endomorphism acting on a covector, as an actual fiberwise
continuous linear map. The sign in the Hodge equation is its negative. -/
def ricciCovectorFib (g : SmoothRiemannianMetric I M) (x : M) :
    Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => covariantEndomorphismAction0S A (ricciSharp g x)
      map_add' := by
        intro A B
        apply tensor0SSpace_ext
        intro slots
        simp only [covariantEndomorphismAction0S_apply, Tensor0SSpace.add_apply,
          Finset.sum_add_distrib]
      map_smul' := by
        intro c A
        apply tensor0SSpace_ext
        intro slots
        simp only [covariantEndomorphismAction0S_apply, Tensor0SSpace.smul_apply,
          RingHom.id_apply, Finset.smul_sum] }

/-- The Ricci action on smooth covectors, viewed as a smooth covariant tensor field. -/
def ricciCovectorField (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (I := I) (M := M) ∞ 1) : Tensor0SField (I := I) (M := M) ∞ 1 :=
  AlternatingSection.toMultilinearSection (F := E) (E := (TangentSpace I : M → Type _))
    (ofCotangent (fun x => (cotangentToCLM (A x)).comp (ricciSharp g x))
      (ContMDiff.clm_bundle_comp (F₃ := ℝ) (V₃ := Bundle.Trivial M ℝ)
        (cotangentToCLM_contMDiff A) (ricciSharp_contMDiff g)))

/-- The smooth field and the fiberwise curvature action agree pointwise. -/
theorem ricciCovectorField_apply (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (I := I) (M := M) ∞ 1) (x : M) :
    ricciCovectorField g A x = covariantEndomorphismAction0S (A x) (ricciSharp g x) := by
  apply tensor0SSpace_ext
  intro slots
  change (cotangentToCLM (A x)) (ricciSharp g x (slots 0)) = _
  rw [covariantEndomorphismAction0S_apply]
  simp only [Fin.sum_univ_one]
  change A x (fun _ => ricciSharp g x (slots 0)) =
    A x (Function.update slots 0 (ricciSharp g x (slots 0)))
  congr 1
  funext i
  fin_cases i
  simp

/-- The actual Ricci covector action is a smooth bundle homomorphism. -/
theorem ricciCovectorFib_contMDiff (g : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 1 1 ℝ E)) ∞
      (fun x => TotalSpace.mk' (TensorRSModel 1 1 ℝ E)
        (E := fun y : M => TensorRSSpace 1 1 I y) x (ricciCovectorFib g x)) := by
  apply contMDiff_clm_section_of_pointwise
  intro A
  have h := (ricciCovectorField g A).contMDiff
  change ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E)) ∞
    (fun x => TotalSpace.mk' (Tensor0SModel 1 ℝ E)
      (E := fun y : M => Tensor0SSpace 1 I y) x
      (covariantEndomorphismAction0S (A x) (ricciSharp g x)))
  simpa only [ricciCovectorField_apply] using h

/-- The curvature coefficient in the fixed-background compact tensor API. -/
def ricciCovectorCoefficient [CompactSpace M] (g0 g1 : SmoothRiemannianMetric I M) :
    SmoothCcTensor g0 1 1 :=
  ⟨⟨ricciCovectorFib g1, ricciCovectorFib_contMDiff g1⟩,
    HasCompactSupport.of_compactSpace _⟩

/-- Weitzenböck's formula as an equality of actual smooth tensor sections,
with the constructed smooth zero-order coefficient. -/
theorem hodgeLaplacianOne_tensor_eq_rough_sub_ricciCovectorField
    (g : SmoothRiemannianMetric I M) (alpha : DifferentialForm I M 1) :
    AlternatingSection.toMultilinearSection (F := E) (E := (TangentSpace I : M → Type _))
        (hodgeLaplacianOne g alpha) =
      roughLap0SField g (AlternatingSection.toMultilinearSection
        (F := E) (E := (TangentSpace I : M → Type _)) alpha) -
      ricciCovectorField g (AlternatingSection.toMultilinearSection
        (F := E) (E := (TangentSpace I : M → Type _)) alpha) := by
  let A : Tensor0SField (I := I) (M := M) ∞ 1 :=
    AlternatingSection.toMultilinearSection
      (F := E) (E := (TangentSpace I : M → Type _)) alpha
  change _ = roughLap0SField g A - ricciCovectorField g A
  apply ContMDiffSection.ext
  intro x
  change _ = roughLap0SField g A x - ricciCovectorField g A x
  rw [ricciCovectorField_apply g A x]
  exact hodgeLaplacianOne_eq_rough_sub_ricci g alpha x

end RicciFlow.Geometry.Hodge
