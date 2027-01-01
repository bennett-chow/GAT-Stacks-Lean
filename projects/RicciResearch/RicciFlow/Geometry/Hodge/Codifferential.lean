/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.OneFormWeitzenbock
import RicciFlow.Geometry.Hodge.ZeroFormAdjoint
import RicciFlow.Geometry.Hodge.TwoFormAdjoint
import RicciFlow.Geometry.Manifold.OneFormRepresentations

/-!
# Low-degree codifferentials and the one-form Hodge Laplacian

The operators here are maps between actual smooth differential forms.
Their formal-adjoint identities use the Riemannian volume and the standard
exterior-form inner products. The one-form Hodge Laplacian is defined by
`-(d delta + delta d)`, and its Weitzenböck identity is proved geometrically.
-/

noncomputable section
open Bundle MeasureTheory DifferentialGeometry DifferentialGeometry.DifferentialForm
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Manifold
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.Hodge

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

private local instance : FiberBundle E (TangentSpace I : M → Type _) :=
  TangentSpace.fiberBundle (I := I) (M := M)
private local instance : VectorBundle ℝ E (TangentSpace I : M → Type _) :=
  TangentSpace.vectorBundle (I := I) (M := M)

local notation "𝕋" => (AlternatingSection.toMultilinearSection
  (F := E) (E := (TangentSpace I : M → Type _)))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private theorem tensor_neg {k : ℕ} (alpha : DifferentialForm I M k) :
    (𝕋 (-alpha) : Tensor0SField (I := I) (M := M) ∞ k) = -𝕋 alpha := by
  rw [← neg_one_smul ℝ alpha, ← neg_one_smul ℝ (𝕋 alpha)]
  apply ContMDiffSection.ext
  intro x
  apply ContinuousMultilinearMap.ext
  intro z
  rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private theorem tensor_add {k : ℕ} (alpha beta : DifferentialForm I M k) :
    (𝕋 (alpha + beta) : Tensor0SField (I := I) (M := M) ∞ k) = 𝕋 alpha + 𝕋 beta := by
  apply ContMDiffSection.ext
  intro x
  apply ContinuousMultilinearMap.ext
  intro z
  rfl

omit [I.Boundaryless] [T2Space M] in
private theorem tensor_alternatization_subsingleton {k : ℕ} [Subsingleton (Fin k)]
    (A : Tensor0SField (I := I) (M := M) ∞ k) :
    𝕋 (MultilinearSection.alternatization
      (F := E) (E := (TangentSpace I : M → Type _)) A) = A := by
  apply ContMDiffSection.ext
  intro x
  let B : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ :=
    ⟨A x, fun _ i j _ hij => (hij (Subsingleton.elim i j)).elim⟩
  exact congrArg ContinuousAlternatingMap.toContinuousMultilinearMap
    (ContinuousMultilinearMap.alternatizationCLM_apply_toContinuousMultilinearMap B)

/-- The codifferential from smooth one-forms to smooth zero-forms. -/
def codifferentialOne (g : SmoothRiemannianMetric I M)
    (alpha : DifferentialForm I M 1) : DifferentialForm I M 0 :=
  MultilinearSection.alternatization (F := E) (E := (TangentSpace I : M → Type _))
    (-covDiv0SField g (𝕋 alpha))

/-- The codifferential from smooth two-forms to smooth one-forms. -/
def codifferentialTwo (g : SmoothRiemannianMetric I M)
    (beta : DifferentialForm I M 2) : DifferentialForm I M 1 :=
  MultilinearSection.alternatization (F := E) (E := (TangentSpace I : M → Type _))
    (-covDiv0SField g (𝕋 beta))

omit [I.Boundaryless] in
/-- The constructed degree-one codifferential is minus covariant divergence. -/
theorem codifferentialOne_tensor (g : SmoothRiemannianMetric I M)
    (alpha : DifferentialForm I M 1) :
    𝕋 (codifferentialOne g alpha) = -covDiv0SField g (𝕋 alpha) :=
  tensor_alternatization_subsingleton _

omit [I.Boundaryless] in
/-- The constructed degree-two codifferential is minus covariant divergence. -/
theorem codifferentialTwo_tensor (g : SmoothRiemannianMetric I M)
    (beta : DifferentialForm I M 2) :
    𝕋 (codifferentialTwo g beta) = -covDiv0SField g (𝕋 beta) :=
  tensor_alternatization_subsingleton _

/-- The nonpositive exterior Hodge Laplacian on smooth one-forms. -/
def hodgeLaplacianOne (g : SmoothRiemannianMetric I M)
    (alpha : DifferentialForm I M 1) : DifferentialForm I M 1 :=
  -(exteriorDerivative (codifferentialOne g alpha) +
    codifferentialTwo g (exteriorDerivative alpha))

/-- Weitzenböck's formula for the nonpositive Hodge Laplacian defined by
the actual exterior derivative and the constructed codifferentials. -/
theorem hodgeLaplacianOne_eq_rough_sub_ricci (g : SmoothRiemannianMetric I M)
    (alpha : DifferentialForm I M 1) (x : M) :
    𝕋 (hodgeLaplacianOne g alpha) x = roughLap0SField g (𝕋 alpha) x -
      covariantEndomorphismAction0S (𝕋 alpha x) (ricciSharp g x) := by
  let A : Tensor0SField (I := I) (M := M) ∞ 1 := 𝕋 alpha
  have ha := ofCotangent_cotangentToCLM_toMultilinear alpha
  have hw := oneForm_exterior_divergence_identity g
    (fun y => cotangentToCLM (A y)) (cotangentToCLM_contMDiff A) x
  rw [ha] at hw
  have hz := exteriorDerivative_zeroForm_tensor g
    (toFunction (codifferentialOne g alpha))
    (contMDiff_toFunction (codifferentialOne g alpha))
  rw [ofFunction_toFunction, codifferentialOne_tensor] at hz
  have hn : metricNabla0S g (-covDiv0SField g (𝕋 alpha)) =
      -metricNabla0S g (covDiv0SField g (𝕋 alpha)) := by
    simpa only [neg_one_smul] using metricNabla0S_smul g (-1)
      (covDiv0SField g (𝕋 alpha))
  rw [hodgeLaplacianOne, tensor_neg, tensor_add, hz, hn, codifferentialTwo_tensor]
  let B : Tensor0SField (I := I) (M := M) ∞ 2 := 𝕋 (exteriorDerivative alpha)
  change (-(-metricNabla0S g (covDiv0SField g A) + -covDiv0SField g B)) x =
    roughLap0SField g A x - covariantEndomorphismAction0S (A x) (ricciSharp g x)
  rw [neg_add_rev, neg_neg, neg_neg]
  exact hw

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] [T2Space M] in
private theorem inner0S_neg_right (g : SmoothRiemannianMetric I M)
    (x : M) (k : ℕ) (A B : Tensor0SSpace k I x) :
    inner0S g x k A (-B) = -inner0S g x k A B := by
  simpa only [neg_one_smul, neg_one_mul] using inner0S_smul_right g x k (-1) A B

/-- The degree-two codifferential satisfies the defining formal-adjoint
identity for all smooth one-form and two-form data on a closed manifold. -/
theorem codifferentialTwo_formalAdjoint [CompactSpace M]
    (g : SmoothRiemannianMetric I M)
    (alpha : DifferentialForm I M 1) (beta : DifferentialForm I M 2) :
    (∫ x, (1 / 2 : ℝ) * inner0S g x 2 (𝕋 (exteriorDerivative alpha) x) (𝕋 beta x)
      ∂riemannianVolumeMeasure (I := I) (M := M) g) =
    ∫ x, inner0S g x 1 (𝕋 alpha x) (𝕋 (codifferentialTwo g beta) x)
      ∂riemannianVolumeMeasure (I := I) (M := M) g := by
  let A : Tensor0SField (I := I) (M := M) ∞ 1 := 𝕋 alpha
  let B : Tensor0SField (I := I) (M := M) ∞ 2 := 𝕋 beta
  let C : Tensor0SField (I := I) (M := M) ∞ 2 := 𝕋 (exteriorDerivative alpha)
  have ha := ofCotangent_cotangentToCLM_toMultilinear alpha
  have h := integral_exteriorDerivative_oneForm_pairing g
    (fun x => cotangentToCLM (A x)) (cotangentToCLM_contMDiff A) beta
  rw [ha] at h
  change (∫ x, (1 / 2 : ℝ) * inner0S g x 2 (C x) (B x)
    ∂riemannianVolumeMeasure (I := I) (M := M) g) =
    ∫ x, inner0S g x 1 (A x) (𝕋 (codifferentialTwo g beta) x)
    ∂riemannianVolumeMeasure (I := I) (M := M) g
  refine h.trans ?_
  rw [codifferentialTwo_tensor]
  change -(∫ x, inner0S g x 1 (A x) (covDiv0SField g B x)
    ∂riemannianVolumeMeasure (I := I) (M := M) g) =
    ∫ x, inner0S g x 1 (A x) (-covDiv0SField g B x)
      ∂riemannianVolumeMeasure (I := I) (M := M) g
  simp_rw [inner0S_neg_right]
  rw [integral_neg]

/-- The degree-one codifferential satisfies the defining formal-adjoint
identity for all smooth zero-form and one-form data on a closed manifold. -/
theorem codifferentialOne_formalAdjoint [CompactSpace M]
    (g : SmoothRiemannianMetric I M)
    (f : DifferentialForm I M 0) (alpha : DifferentialForm I M 1) :
    (∫ x, inner0S g x 1 (𝕋 (exteriorDerivative f) x) (𝕋 alpha x)
      ∂riemannianVolumeMeasure (I := I) (M := M) g) =
    ∫ x, inner0S g x 0 (𝕋 f x) (𝕋 (codifferentialOne g alpha) x)
      ∂riemannianVolumeMeasure (I := I) (M := M) g := by
  have h := integral_exteriorDerivative_zeroForm_pairing g
    (toFunction f) (contMDiff_toFunction f) alpha
  rw [ofFunction_toFunction] at h
  let F : Tensor0SField (I := I) (M := M) ∞ 0 := 𝕋 f
  let A : Tensor0SField (I := I) (M := M) ∞ 1 := 𝕋 alpha
  refine h.trans ?_
  rw [codifferentialOne_tensor]
  change -(∫ x, inner0S g x 0 (F x) (covDiv0SField g A x)
    ∂riemannianVolumeMeasure (I := I) (M := M) g) =
    ∫ x, inner0S g x 0 (F x) (-covDiv0SField g A x)
    ∂riemannianVolumeMeasure (I := I) (M := M) g
  simp_rw [inner0S_neg_right]
  rw [integral_neg]

end RicciFlow.Geometry.Hodge
