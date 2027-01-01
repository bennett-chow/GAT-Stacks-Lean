/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.HarmonicMapSingularScale
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.InnerProductSpace.ExteriorMatrixRows

/-!
# The measure used in slicing

The density is the full original wedge norm. Equation (1.36) uses its mass
on the radius-three-halves reference ball as the common normalizer for the
original and corrected measures in (4.4).
-/

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry

open Geometry.Operator Geometry.Riemannian Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- At each point where the original coordinates are differentiable, an
arbitrary constant square matrix multiplies the full wedge norm by its
absolute determinant. This includes singular matrices and rank loss. -/
theorem differentialWedgeNorm_matrix_rows (g : SmoothRiemannianMetric I M) {k : ℕ}
    (u : Fin k → M → ℝ) (A : Matrix (Fin k) (Fin k) ℝ) (x : M)
    (hu : ∀ a, MDifferentiableAt I 𝓘(ℝ, ℝ) (u a) x) :
    differentialWedgeNorm g (fun i y => ∑ a, A i a * u a y) x =
      |A.det| * differentialWedgeNorm g u x := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : NormedSpace ℝ (TangentSpace I x) := inferInstance
  let : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
  have hrow (i) : mfderiv I 𝓘(ℝ, ℝ) (fun y => ∑ a, A i a * u a y) x =
      ∑ a, A i a • mfderiv I 𝓘(ℝ, ℝ) (u a) x := by
    have he : (fun y => ∑ a, A i a * u a y) = ∑ a, A i a • u a := by
      funext y
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [he]
    exact (HasMFDerivAt.sum (t := Finset.univ)
      (fun a _ => (hu a).hasMFDerivAt.const_smul (A i a))).mfderiv
  let F := fun v : Fin k → TangentSpace I x →L[ℝ] ℝ => ‖exteriorPower.ιMulti ℝ k v‖
  change F (fun i => mfderiv I 𝓘(ℝ, ℝ) (fun y => ∑ a, A i a * u a y) x) =
    |A.det| * F (fun a => mfderiv I 𝓘(ℝ, ℝ) (u a) x)
  exact (congrArg F (funext hrow)).trans
    (exteriorPower.norm_ιMulti_matrix_rows (E := TangentSpace I x →L[ℝ] ℝ)
      A (fun a => mfderiv I 𝓘(ℝ, ℝ) (u a) x))

variable [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Riemannian volume weighted by the norm of the full differential wedge. -/
def differentialWedgeMeasure (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ) :
    Measure M :=
  (riemannianVolumeMeasure I M g).withDensity
    (fun x => ENNReal.ofReal (differentialWedgeNorm g u x))

/-- The measure of (1.36), normalized on the radius-three-halves reference ball. -/
def slicingMeasure (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ) (p : M) :
    Measure M :=
  ((differentialWedgeMeasure g u) (riemannianBallOf g p (3 / 2)))⁻¹ • differentialWedgeMeasure g u

/-- The original and transformed wedge masses obey the determinant identity
on each measurable set of differentiability inside the original domain. -/
theorem differentialWedgeMeasure_matrix_rows_apply (g : SmoothRiemannianMetric I M) {k : ℕ}
    (u : Fin k → M → ℝ) (A : Matrix (Fin k) (Fin k) ℝ) {S : Set M} (hS : MeasurableSet S)
    (hu : ∀ x ∈ S, ∀ a, MDifferentiableAt I 𝓘(ℝ, ℝ) (u a) x) :
    differentialWedgeMeasure g (fun i y => ∑ a, A i a * u a y) S =
      ENNReal.ofReal |A.det| * differentialWedgeMeasure g u S := by
  rw [differentialWedgeMeasure, withDensity_apply _ hS, differentialWedgeMeasure,
    withDensity_apply _ hS, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun hS
  intro x hx
  dsimp only
  rw [differentialWedgeNorm_matrix_rows g u A x (hu x hx), ENNReal.ofReal_mul (abs_nonneg _)]

/-- The common original normalization in (4.4) preserves the determinant law. -/
theorem normalized_differentialWedgeMeasure_matrix_rows_apply
    (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ) (p : M)
    (A : Matrix (Fin k) (Fin k) ℝ) {S : Set M} (hS : MeasurableSet S)
    (hu : ∀ x ∈ S, ∀ a, MDifferentiableAt I 𝓘(ℝ, ℝ) (u a) x) :
    ((differentialWedgeMeasure g u) (riemannianBallOf g p (3 / 2)))⁻¹ *
      differentialWedgeMeasure g (fun i y => ∑ a, A i a * u a y) S =
        ENNReal.ofReal |A.det| * slicingMeasure g u p S := by
  rw [differentialWedgeMeasure_matrix_rows_apply g u A hS hu, slicingMeasure,
    Measure.smul_apply, smul_eq_mul, mul_left_comm]

end DifferentialGeometry
