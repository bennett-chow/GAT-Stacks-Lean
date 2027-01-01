/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.OneFormNormEvolution
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricIneq

/-! Pointwise evolution of covector pairings, including the true backward
adjoint of Hodge heat for the evolving Riemannian measure. -/

noncomputable section
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.Flow

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

/-- Under Ricci flow, differentiating a covector pairing contributes
plus twice Ricci evaluated on the two sharp vectors. -/
theorem oneForm_pairing_hasDerivAt
    (g : ℝ → SmoothRiemannianMetric I M) {t : ℝ} {x : M}
    (A B : ℝ → Tensor0SSpace 1 I x) (Adot Bdot : Tensor0SSpace 1 I x)
    (hg : ∀ v w : TangentSpace I x,
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (hA : ∀ v : TangentSpace I x,
      HasDerivAt (fun r => A r (fun _ : Fin 1 => v)) (Adot (fun _ : Fin 1 => v)) t)
    (hB : ∀ v : TangentSpace I x,
      HasDerivAt (fun r => B r (fun _ : Fin 1 => v)) (Bdot (fun _ : Fin 1 => v)) t) :
    HasDerivAt (fun r => inner0S (g r) x 1 (A r) (B r))
      (inner0S (g t) x 1 Adot (B t) + inner0S (g t) x 1 (A t) Bdot +
        2 * ricciTensor (g t) x (cotangentSharp (g t) x (A t))
          (cotangentSharp (g t) x (B t))) t := by
  have hmetric : ∀ v w : TangentSpace I x,
      HasDerivAt (fun r => (g r).inner x v w)
        (-2 * metricRicciAt (g t) x (fun a : Fin 2 => if a = 0 then v else w)) t := by
    intro v w
    change HasDerivAt _ (-2 * metricRicciAt (g t) x (vec2 v w)) t
    rw [metricRicciAt_apply_eq_ricciTensor]
    exact hg v w
  have hA' (v : Fin 1 → TangentSpace I x) : HasDerivAt (fun r => A r v) (Adot v) t := by
    have hv : v = fun _ : Fin 1 => v 0 := funext fun i => congrArg v (Subsingleton.elim i 0)
    rw [hv]
    exact hA (v 0)
  have hB' (v : Fin 1 → TangentSpace I x) : HasDerivAt (fun r => B r v) (Bdot v) t := by
    have hv : v = fun _ : Fin 1 => v 0 := funext fun i => congrArg v (Subsingleton.elim i 0)
    rw [hv]
    exact hB (v 0)
  have h := hasDerivAt_inner0S_of_metric_variation_in_basis g (metricRicciAt (g t) x)
    A B Adot Bdot (Module.finBasis ℝ (TangentSpace I x)) hmetric hA' hB'
  apply h.congr_deriv
  rw [metricVariationContract_one]
  change 2 * metricRicciAt (g t) x
    (vec2 (cotangentSharp (g t) x (A t)) (cotangentSharp (g t) x (B t))) + _ + _ = _
  rw [metricRicciAt_apply_eq_ricciTensor]
  ring

/-- Forward Hodge heat and its evolving-measure backward adjoint have a
pointwise pairing derivative equal to a rough-Laplacian commutator plus
the scalar-curvature term cancelled by the volume variation. -/
theorem oneForm_heat_adjoint_pairing_time_derivative
    (g : ℝ → SmoothRiemannianMetric I M)
    (alpha beta : ℝ → Tensor0SField (I := I) (M := M) ∞ 1) {t : ℝ} {x : M}
    (hg : ∀ v w : TangentSpace I x,
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (ha : ∀ v : TangentSpace I x, HasDerivAt
      (fun r => alpha r x (fun _ : Fin 1 => v))
      ((roughLap0SField (g t) (alpha t) x -
        covariantEndomorphismAction0S (alpha t x) (ricciSharp (g t) x))
          (fun _ : Fin 1 => v)) t)
    (hb : ∀ v : TangentSpace I x, HasDerivAt
      (fun r => beta r x (fun _ : Fin 1 => v))
      ((-roughLap0SField (g t) (beta t) x -
        covariantEndomorphismAction0S (beta t x) (ricciSharp (g t) x) +
        metricScalarAt (g t) x • beta t x) (fun _ : Fin 1 => v)) t) :
    HasDerivAt (fun r => inner0S (g r) x 1 (alpha r x) (beta r x))
      (inner0S (g t) x 1 (roughLap0SField (g t) (alpha t) x) (beta t x) -
        inner0S (g t) x 1 (alpha t x) (roughLap0SField (g t) (beta t) x) +
        metricScalarAt (g t) x * inner0S (g t) x 1 (alpha t x) (beta t x)) t := by
  apply (oneForm_pairing_hasDerivAt g (fun r => alpha r x) (fun r => beta r x)
    _ _ hg ha hb).congr_deriv
  rw [inner0S_sub_left, inner0S_add_right, inner0S_sub_right,
    inner0S_smul_right, oneForm_ricci_action_pairing]
  rw [inner0S_comm (g t) x 1 (alpha t x)
    (covariantEndomorphismAction0S (beta t x) (ricciSharp (g t) x)),
    oneForm_ricci_action_pairing, ricciTensor_symm (g t) x
      (cotangentSharp (g t) x (beta t x)) (cotangentSharp (g t) x (alpha t x))]
  have hn : inner0S (g t) x 1 (alpha t x) (-roughLap0SField (g t) (beta t) x) =
      -inner0S (g t) x 1 (alpha t x) (roughLap0SField (g t) (beta t) x) := by
    simpa only [neg_one_smul, neg_one_mul] using
      inner0S_smul_right (g t) x 1 (-1) (alpha t x) (roughLap0SField (g t) (beta t) x)
  rw [hn]
  ring

end RicciFlow.Geometry.Flow
