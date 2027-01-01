/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/

import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.CommutatorBound
import DifferentialGeometry.Geometry.Metric.Tensor.TraceDerivativeBounds
import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Product

/-! # All derivatives of a doubly contracted product

Both the curvature reaction and the curvature action in the commutator have
this form. We use Qin's metric-trace derivative estimate, permutation isometry,
and binomial covariant product estimate with the same Levi-Civita connection. -/

noncomputable section
open Manifold Bundle
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Tensor BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M]
local notation "Field" => Tensor0SField (𝕜 := ℝ) (E := Euc 4) (H := Euc 4) (I := I₄) (M := M) ∞

/-- Intrinsic Hilbert--Schmidt norm of one iterated covariant derivative. -/
def covariantJetSize (g : SmoothRiemannianMetric I₄ M) {k : ℕ} (A : Field k) (j : ℕ) (x : M) :
    ℝ := √(normSq0S g x (k + j) (iterCov g k A j x))

theorem covariantJetSize_nonneg (g : SmoothRiemannianMetric I₄ M) {k : ℕ}
    (A : Field k) (j : ℕ) (x : M) : 0 ≤ covariantJetSize g A j x := Real.sqrt_nonneg _

/-- Reordering slots and tracing twice contracts four slots of a tensor product. -/
def doubleContract (g : SmoothRiemannianMetric I₄ M) {a b r : ℕ}
    (σ : Fin (a + b) ≃ Fin ((r + 2) + 2)) (A : Field a) (B : Field b) : Field r :=
  metricTraceFirstTwoField g (metricTraceFirstTwoField g
    (Tensor0SField.domDomCongr ∞ σ (tensor0SFieldProduct ∞ A B)))

/-- An iterated covariant derivative commutes with a metric trace up to slot reordering. -/
theorem covariantJetSize_trace (g : SmoothRiemannianMetric I₄ M) {r : ℕ}
    (A : Field (r + 2)) (j : ℕ) (x : M) :
    covariantJetSize g (metricTraceFirstTwoField g A) j x ≤
      √((4 : ℝ) ^ (r + j + 2)) * covariantJetSize g A j x := by
  have h := norm_sq_iter_cov_metric_trace_first_two_le g A j x
  have hdim : Module.finrank ℝ (Euc 4) = 4 := finrank_euclideanSpace_fin
  rw [hdim, Nat.cast_ofNat] at h
  exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_mul (by positivity) _)

/-- Binomial derivative bound for any contraction of this type, with constants
independent of the point and the two input fields. -/
theorem doubleContract_jet_bound (g : SmoothRiemannianMetric I₄ M) {a b r : ℕ}
    (σ : Fin (a + b) ≃ Fin ((r + 2) + 2)) (A : Field a) (B : Field b) (j : ℕ) (x : M) :
    covariantJetSize g (doubleContract g σ A B) j x ≤
      (√((4 : ℝ) ^ (r + j + 2)) * √((4 : ℝ) ^ ((r + 2)+j + 2))) *
        ∑ c ∈ Finset.range (j + 1), (j.choose c : ℝ) *
          covariantJetSize g A c x * covariantJetSize g B (j - c) x := by
  obtain ⟨e,he⟩ := BryantComparison.exists_frame g x finrank_euclideanSpace_fin
  have hi := metricInverseInBasis_of_orthonormal g e he
  let P := tensor0SFieldProduct ∞ A B
  let V := Tensor0SField.domDomCongr ∞ σ P
  have h := covariantJetSize_trace g (metricTraceFirstTwoField g V) j x
  have h' := covariantJetSize_trace g V j x
  have hp : covariantJetSize g V j x = covariantJetSize g P j x :=
    congrArg Real.sqrt (normSq0S_iterCov_domDomCongr g σ P j x e hi)
  have hb := iterCov_product_sqrtNormSq_le g x e hi j A B
  rw [hp] at h'
  refine h.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h'.trans (mul_le_mul_of_nonneg_left hb
    (Real.sqrt_nonneg _))) (Real.sqrt_nonneg _)

omit [T3Space M] in
/-- Evaluation of a metric trace in an orthonormal basis. -/
theorem traceField_frame (g : SmoothRiemannianMetric I₄ M) {r : ℕ}
    (A : Field (r + 2)) (x : M) (e : Module.Basis (Fin 4) ℝ (TangentSpace I₄ x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (vs : Fin r → TangentSpace I₄ x) :
    metricTraceFirstTwoField g A x vs = ∑ i, A x (metricTraceInput (I := I₄) (e i) (e i) vs) := by
  rw [metricTraceFirstTwoField_apply, metricTraceFirstTwo0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis g e _ (metricInverseInBasis_of_orthonormal g e he)]
  simp [metricTrace0S2InBasis, identityInvMetric, diagonalInvMetric]

omit [T3Space M] in
/-- Frame expansion of the actual smooth doubly contracted product. -/
theorem doubleContract_frame (g : SmoothRiemannianMetric I₄ M) {a b r : ℕ}
    (σ : Fin (a + b) ≃ Fin ((r + 2) + 2)) (A : Field a) (B : Field b) (x : M)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace I₄ x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (vs : Fin r → TangentSpace I₄ x) :
    let V i j := (metricTraceInput (I := I₄) (e j) (e j)
      (metricTraceInput (I := I₄) (e i) (e i) vs)) ∘ σ
    doubleContract g σ A B x vs = ∑ i, ∑ j,
      A x (V i j ∘ Fin.castAdd b) * B x (V i j ∘ Fin.natAdd a) := by
  unfold doubleContract
  rw [traceField_frame g _ x e he]
  simp only [traceField_frame g _ x e he, Tensor0SField.domDomCongr_apply,
    Tensor0SSpace.domDomCongr_apply, tensor0SField_product_apply]
  rfl

end BryantLaw
