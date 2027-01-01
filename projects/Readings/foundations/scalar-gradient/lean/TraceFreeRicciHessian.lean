/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Curvature.Metric.Defs
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Algebra
import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Product
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Scaling
import DifferentialGeometry.Geometry.Connection.MetricTrace.Iterated
import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.Curvature.Trace
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.MetricShift
import DifferentialGeometry.Geometry.Metric.Tensor.Scaling

section
/-! # Contracted Bianchi and the gradient of the trace-free Ricci tensor -/

open Bundle DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open Curvature Connection Operator
open scoped Manifold ContDiff

namespace RicciFlow.TraceFreeRicci

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- In an orthonormal basis, tracing the first two slots sums their diagonal. -/
theorem trace_eq_sum_diagonal {s : ℕ} (g : SmoothRiemannianMetric I M)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {x : M}
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (S : Tensor0SSpace (s + 2) I x) (v : Fin s → TangentSpace I x) :
    metricTraceFirstTwo0SAt g S v = ∑ i, S (metricTraceInput (b i) (b i) v) := by
  rw [metricTraceFirstTwo0SAt_eq_sum_basis g b _ (metricInverseInBasis_of_orthonormal g b hb)]
  unfold metricTrace0S2InBasis
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i, identityInvMetric_apply_self, one_mul]
  · intro j _ hji
    rw [identityInvMetric, diagonalInvMetric_eq_zero_of_ne hji.symm, zero_mul]
  · simp

/-- The Hilbert–Schmidt norm squared of a trace costs at most the dimension,
independently of the rank of the remaining tensor. -/
theorem normSq_trace_le_finrank_mul {s : ℕ} (g : SmoothRiemannianMetric I M) (x : M)
    (S : Tensor0SSpace (s + 2) I x) :
    normSq0S g x s (metricTraceFirstTwo0STensor g S) ≤
      (Module.finrank ℝ E : ℝ) * normSq0S g x (s + 2) S := by
  classical
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  let ι := Fin (Module.finrank ℝ (TangentSpace I x))
  let d : ℝ := Module.finrank ℝ E
  let c := fun (i j : ι) (a : Fin s → ι) => S (metricTraceInput (b i) (b j) (fun k => b (a k)))
  have hs : normSq0S g x (s + 2) S = ∑ i : ι, ∑ j : ι, ∑ a : Fin s → ι, c i j a ^ 2 := by
    rw [normSq0S_identity_eq_sum_sq g x _ b (metricInverseInBasis_of_orthonormal g b hb),
      sum_fin_succ_fun (s + 1)]
    apply Finset.sum_congr rfl
    intro i _
    rw [sum_fin_succ_fun s]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro a _
    congr 2
    rw [component0S_apply]
    dsimp only [c]
    congr 1
    funext k
    exact Fin.cases rfl (fun m => Fin.cases rfl (fun _ => rfl) m) k
  have hcs (a : Fin s → ι) : (∑ i : ι, c i i a) ^ 2 ≤ d * ∑ i : ι, c i i a ^ 2 := by
    have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1 : ℝ)) (fun i => c i i a)
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, d, ι] using! hh
  rw [hs, normSq0S_identity_eq_sum_sq g x s b (metricInverseInBasis_of_orthonormal g b hb)]
  calc
    _ = ∑ a : Fin s → ι, (∑ i : ι, c i i a) ^ 2 := by
      apply Finset.sum_congr rfl
      intro a _
      rw [component0S_apply, metricTraceFirstTwo0STensor_apply, trace_eq_sum_diagonal g b hb]
    _ ≤ ∑ a : Fin s → ι, d * ∑ i : ι, c i i a ^ 2 := Finset.sum_le_sum fun a _ => hcs a
    _ = d * ∑ i : ι, ∑ a : Fin s → ι, c i i a ^ 2 := by rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply Finset.sum_le_sum
      intro i _
      exact Finset.single_le_sum (f := fun j : ι => ∑ a : Fin s → ι, c i j a ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
-- End of normSq_trace_le_finrank_mul

variable [CompleteSpace E] [T2Space M]

/-- The trace-free Ricci tensor in dimension three as a smooth covariant
two-tensor field. The factor is fixed at one third. -/
noncomputable def field (g : SmoothRiemannianMetric I M) :
    Tensor0SField (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2 :=
  metricRicci g - (1 / 3 : ℝ) •
    tensor0SFieldSmulByFun (n := (∞ : WithTop ℕ∞)) (s := 2) (metricScalarAt g)
      (metricScalar_smooth g) (metricTensorField g)

theorem field_apply (g : SmoothRiemannianMetric I M) (x : M) :
    field g x = metricRicciAt g x - (metricScalarAt g x / 3) • metricTensorField g x := by
  simp only [field, ContMDiffSection.coe_sub, Pi.sub_apply, ContMDiffSection.coe_smul,
    Pi.smul_apply, metricRicci_apply, tensor0SField_smulByFun_apply, smul_smul]
  ring_nf

private theorem derivative_scalar_metric (g : SmoothRiemannianMetric I M) :
    covStep g 2 (tensor0SFieldSmulByFun (n := (∞ : WithTop ℕ∞)) (s := 2) (metricScalarAt g)
      (metricScalar_smooth g) (metricTensorField g)) =
      MultilinearSection.product (n := (∞ : WithTop ℕ∞)) (s := 1) (q := 2)
        (duSec (metricScalarAt g) (metricScalar_smooth g)) (metricTensorField g) := by
  apply Tensor0SBundle.totalNabla0SRealizes_unique
    (PDE.RicciFlow.iterCov_realizes g _ 0)
  apply nabla_smul_metric (leviCivitaConnectionOfMetric g) g
    (leviCivitaConnectionOfMetric_isMetricCompatible g) (metricScalarAt g) (metricScalar_smooth g)
  intro p v
  rw [duSec_apply, differential1FormFun_apply_eq_mvfderiv]

private theorem derivative_scalar_metric_component (g : SmoothRiemannianMetric I M) (x : M)
    (u v w : TangentSpace I x) :
    covStep g 2 (tensor0SFieldSmulByFun (n := (∞ : WithTop ℕ∞)) (s := 2) (metricScalarAt g)
      (metricScalar_smooth g) (metricTensorField g))
      x (vec3 u v w) =
    differential1FormFun (I := I) (metricScalarAt g) x (fun _ : Fin 1 => u) * g.inner x v w := by
  rw [derivative_scalar_metric]
  change Bundle.continuousMultilinearMap.productFun
    (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 1 x
      ((duSec (metricScalarAt g) (metricScalar_smooth g)) x))
    (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x (metricTensorField g x)) (vec3 u v w) = _
  rw [Bundle.continuousMultilinearMap.product_fun_apply]
  congr 1

/-- Contracted Bianchi in the trace-free form used on a three-dimensional
record slice. The Ricci differential and metric compatibility are derived for
the given metric. The formula with the fixed one-third coefficient in fact
holds independently of its dimension. -/
theorem differential_eq_six_trace (g : SmoothRiemannianMetric I M) (x : M) :
    differential1FormFun (I := I) (metricScalarAt g) x =
      (6 : ℝ) • metricTraceFirstTwo0STensor g (covStep g 2 (field g) x) := by
  classical
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  apply ContinuousMultilinearMap.ext
  intro v
  let dR := differential1FormFun (I := I) (metricScalarAt g) x
  have hals (i) : metricTraceFirstTwo0SAt g (covStep g 2 (field g) x) (fun _ : Fin 1 => b i) =
      (1 / 6 : ℝ) * dR (fun _ : Fin 1 => b i) := by
    have hRic := metricRicci_divergence g x (b i)
    rw [trace_eq_sum_diagonal g b hb] at hRic
    rw [field, covStep_sub, covStep_smul, ContMDiffSection.coe_sub, Pi.sub_apply,
      ContMDiffSection.coe_smul, Pi.smul_apply, trace_eq_sum_diagonal g b hb]
    simp only [Tensor.RicciIdentity.metricTraceInput_one_eq_vec3] at hRic ⊢
    simp only [_root_.sub_apply, _root_.smul_apply,
      smul_eq_mul, derivative_scalar_metric_component g, hb, Finset.sum_sub_distrib]
    have hdiag : (∑ j, (1 / 3 : ℝ) *
        (dR (fun _ : Fin 1 => b j) * (if j = i then 1 else 0))) =
        (1 / 3 : ℝ) * dR (fun _ : Fin 1 => b i) := by simp
    change (∑ j, metricNablaRic g x (vec3 (b j) (b j) (b i))) - _ = _
    rw [hdiag, hRic]
    dsimp only [dR]
    ring
  have hlin (w : TangentSpace I x) :
      metricTraceFirstTwo0SAt g (covStep g 2 (field g) x) (fun _ : Fin 1 => w) =
        (1 / 6 : ℝ) * dR (fun _ : Fin 1 => w) := by
    let e := continuousMultilinearCurryFin1 ℝ (TangentSpace I x) ℝ
    have he := b.ext (f₂ := ((1 / 6 : ℝ) • e dR).toLinearMap)
      (f₁ := (e (metricTraceFirstTwo0STensor g (covStep g 2 (field g) x))).toLinearMap)
      (fun i => by
        change metricTraceFirstTwo0STensor _ _ _ = (1 / 6 : ℝ) * dR _
        rw [metricTraceFirstTwo0STensor_apply]
        exact hals i)
    rw [← metricTraceFirstTwo0STensor_apply]
    exact LinearMap.congr_fun he w
  have hv : v = fun _ : Fin 1 => v 0 := by funext i; fin_cases i; rfl
  rw [hv]
  change dR (fun _ : Fin 1 => v 0) =
    6 * metricTraceFirstTwo0STensor g (covStep g 2 (field g) x) (fun _ : Fin 1 => v 0)
  rw [metricTraceFirstTwo0STensor_apply, hlin]
  ring
-- End of differential_eq_six_trace

/-- The pointwise scalar-gradient estimate obtained by tracing the first two
slots of the derivative of the trace-free Ricci tensor. -/
theorem differential_norm_le (g : SmoothRiemannianMetric I M) (x : M) :
    √(normSq0S g x 1 (differential1FormFun (I := I) (metricScalarAt g) x)) ≤
      6 * √(Module.finrank ℝ E : ℝ) * √(normSq0S g x 3 (covStep g 2 (field g) x)) := by
  rw [differential_eq_six_trace, normSq0S_smul]
  have hh := Real.sqrt_le_sqrt (normSq_trace_le_finrank_mul g x (covStep g 2 (field g) x))
  rw [Real.sqrt_mul (Nat.cast_nonneg _)] at hh
  rw [Real.sqrt_mul (by norm_num)]
  rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6), mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (by norm_num)
-- End of differential_norm_le

end RicciFlow.TraceFreeRicci
end

section
/-! # Tracing the curvature Hessian on a three-dimensional slice -/

open Bundle DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor
open Curvature Connection Operator
open scoped Manifold ContDiff

noncomputable section

namespace RicciFlow.TraceFreeRicci

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompleteSpace E] [T2Space M]

/-- The sharp trace bound persists after covariant differentiation to any order. -/
theorem normSq_iterCov_trace_le {s : ℕ} (g : SmoothRiemannianMetric I M)
    (S : Tensor0SField (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (s + 2)) (k : ℕ) (x : M) :
    normSq0S g x (s + k) (iterCov g s (metricTraceFirstTwoField g S) k x) ≤
      (Module.finrank ℝ E : ℝ) * normSq0S g x (s + 2 + k) (iterCov g (s + 2) S k x) := by
  obtain ⟨e, he⟩ := PDE.RicciFlow.Perelman.CanonicalNeighborhood.exists_iterCov_metricTrace g S k
  rw [he, metricTraceFirstTwoField_apply, Tensor0SField.domDomCongr_apply]
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  have h := normSq_trace_le_finrank_mul g x ((iterCov g (s + 2) S k x).domDomCongr e)
  rw [normSq0S_domDomCongr g x b (metricInverseInBasis_of_orthonormal g b hb)] at h
  exact h
-- End of normSq_iterCov_trace_le

/-- Ricci is one contraction of the four-covariant curvature tensor. With all
derivative indices included in the Hilbert–Schmidt norm, this costs at most
the square root of the dimension at every order. -/
theorem normSq_iterCov_ricci_le {k : ℕ} (g : SmoothRiemannianMetric I M) (x : M) :
    normSq0S g x (2 + k) (iterCov g 2 (metricRicci g) k x) ≤
      (Module.finrank ℝ E : ℝ) * normSq0S g x (4 + k) (iterCov g 4 (metricRm04 g) k x) := by
  classical
  let S := Tensor0SField.domDomCongr (∞ : WithTop ℕ∞)
    PDE.RicciFlow.rm04TraceSlots (metricRm04 g)
  have heq : metricRicci g = metricTraceFirstTwoField g S := by
    apply DFunLike.ext
    intro y
    rw [metricRicci_apply, metricTraceFirstTwoField_apply]
    exact PDE.RicciFlow.metricRicci_eq_trace g y
  rw [heq]
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  have h := normSq_iterCov_trace_le g S k x
  rw [show normSq0S g x (4 + k) (iterCov g 4 S k x) = _ from
    normSq0S_iterCov_domDomCongr g PDE.RicciFlow.rm04TraceSlots (metricRm04 g) k x b
      (metricInverseInBasis_of_orthonormal g b hb)] at h
  exact h
-- End of normSq_iterCov_ricci_le

private theorem covStep_trace {s : ℕ} (g : SmoothRiemannianMetric I M)
    (S : Tensor0SField (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (s + 2)) :
    covStep g s (metricTraceFirstTwoField g S) =
      metricTraceFirstTwoField g (Tensor0SField.domDomCongr (∞ : WithTop ℕ∞)
        (traceNablaShuffle s) (covStep g (s + 2) S)) := by
  apply Tensor0SBundle.totalNabla0SRealizes_unique (PDE.RicciFlow.iterCov_realizes g _ 0)
  exact nablaRealizes_metricTraceFirstTwo _ g (leviCivitaConnectionOfMetric_isMetricCompatible g)
    S _ (PDE.RicciFlow.iterCov_realizes g S 0)

private theorem covStep_product_metric {s : ℕ} (g : SmoothRiemannianMetric I M)
    (S : Tensor0SField (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s) :
    covStep g (s + 2) (tensor0SFieldProduct ∞ S (metricTensorField g)) =
      Tensor0SField.domDomCongr ∞ (leibnizLeftEquiv s 2)
        (tensor0SFieldProduct ∞ (covStep g s S) (metricTensorField g)) := by
  have h := iterCov_product_one g S (metricTensorField g)
  rw [iterCov_metric_zero g 0] at h
  simpa only [tensor0SField_product_zero, Tensor0SField.domDomCongr_zero, add_zero] using! h

private abbrev scalarTrace (g : SmoothRiemannianMetric I M) :=
  metricTraceFirstTwoField (s := 0) g (metricRicci g)

private theorem scalarTrace_apply (g : SmoothRiemannianMetric I M) (x : M)
    (v : Fin 0 → TangentSpace I x) : scalarTrace g x v = metricScalarAt g x := by
  have hv : v = Fin.elim0 := Subsingleton.elim _ _
  rw [hv, scalarTrace, metricTraceFirstTwoField_apply,
    metricTraceFirstTwo0STensor_apply, traceFirstTwo_elim0, metricRicci_apply]
  rfl

private theorem scalar_metric_eq_product (g : SmoothRiemannianMetric I M) :
    tensor0SFieldSmulByFun (n := (∞ : WithTop ℕ∞)) (s := 2) (metricScalarAt g)
      (metricScalar_smooth g) (metricTensorField g) =
    tensor0SFieldProduct ∞ (scalarTrace g) (metricTensorField g) := by
  apply DFunLike.ext
  intro x
  apply ContinuousMultilinearMap.ext
  intro v
  rw [tensor0SField_smulByFun_apply]
  change (metricScalarAt g x) * metricTensorField g x v = _
  simpa only [scalarTrace_apply] using!
    (tensor0SField_product_apply (scalarTrace g) (metricTensorField g) x v).symm

private abbrev leftPair (x : M) (S : Tensor0SSpace 4 I x) (u v : TangentSpace I x) :=
  tensor0SCurry 2 x (tensor0SCurry 3 x S u) v

private theorem trace_hessian (g : SmoothRiemannianMetric I M) (x : M)
    (u v : TangentSpace I x) :
    covStep g 1 (covStep g 0 (scalarTrace g)) x (vec2 u v) =
      metricTracePair0SAt g (leftPair x (iterCov g 2 (metricRicci g) 2 x) u v) := by
  classical
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  rw [scalarTrace, covStep_trace, covStep_trace, covStep_domDomCongr,
    metricTraceFirstTwoField_apply, metricTraceFirstTwo0STensor_apply,
    trace_eq_sum_diagonal g b hb, ← traceFirstTwo_elim0,
    trace_eq_sum_diagonal g b hb]
  apply Finset.sum_congr rfl
  intro i _
  rw [Tensor0SField.domDomCongr_apply, Tensor0SField.domDomCongr_apply,
    Tensor0SSpace.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply]
  unfold leftPair
  rw [tensor0S_curry_apply_cons, tensor0S_curry_apply_cons]
  apply congrArg ((iterCov g 2 (metricRicci g) 2) x)
  funext j
  fin_cases j <;> rfl


private theorem scalar_metric_hessian (g : SmoothRiemannianMetric I M) :
    iterCov g 2 (tensor0SFieldProduct ∞ (scalarTrace g) (metricTensorField g)) 2 =
      tensor0SFieldProduct ∞ (covStep g 1 (covStep g 0 (scalarTrace g))) (metricTensorField g) := by
  change covStep g 3 (covStep g 2 _) = _
  have he0 : leibnizLeftEquiv 0 2 = Equiv.refl _ := rfl
  have he1 : leibnizLeftEquiv 1 2 = Equiv.refl _ := rfl
  rw [covStep_product_metric, he0, Tensor0SField.domDomCongr_refl,
    covStep_product_metric, he1, Tensor0SField.domDomCongr_refl]

/-- Fix the two derivative directions. The remaining two-tensor in the Hessian
of the trace-free Ricci tensor is the trace-free part of the Ricci Hessian. -/
private theorem hessian_component_trace_free (g : SmoothRiemannianMetric I M) (x : M)
    (u v : TangentSpace I x) :
    leftPair x (iterCov g 2 (field g) 2 x) u v =
      leftPair x (iterCov g 2 (metricRicci g) 2 x) u v -
        (metricTracePair0SAt g (leftPair x (iterCov g 2 (metricRicci g) 2 x) u v) / 3) •
          metricTensorField g x := by
  have hsplit : iterCov g 2 (field g) 2 = iterCov g 2 (metricRicci g) 2 -
      (1 / 3 : ℝ) • tensor0SFieldProduct ∞ (covStep g 1 (covStep g 0 (scalarTrace g)))
        (metricTensorField g) := by
    rw [field, scalar_metric_eq_product, iterCov_sub, Geometry.Tensor.iterCov_smul,
      scalar_metric_hessian]
  apply ContinuousMultilinearMap.ext
  intro w
  let slots : Fin 4 → TangentSpace I x := Fin.cons u (Fin.cons v w)
  let R := covStep g 1 (covStep g 0 (scalarTrace g))
  have hprod : tensor0SFieldProduct ∞ R (metricTensorField g) x slots =
      R x (vec2 u v) * metricTensorField g x w := by
    have hi : (slots ∘ Fin.castAdd 2) = vec2 u v := by funext a; fin_cases a <;> rfl
    have hj : (slots ∘ Fin.natAdd 2) = w := by funext a; fin_cases a <;> rfl
    simpa only [hi, hj] using! tensor0SField_product_apply R (metricTensorField g) x slots
  change (leftPair x (iterCov g 2 (field g) 2 x) u v) w =
    (leftPair x (iterCov g 2 (metricRicci g) 2 x) u v) w -
      (metricTracePair0SAt g (leftPair x (iterCov g 2 (metricRicci g) 2 x) u v) / 3) *
        (metricTensorField g x) w
  rw [hsplit]
  unfold leftPair
  rw [tensor0S_curry_apply_cons, tensor0S_curry_apply_cons,
    tensor0S_curry_apply_cons, tensor0S_curry_apply_cons]
  change (iterCov g 2 (metricRicci g) 2 x) slots -
    (1 / 3 : ℝ) * tensor0SFieldProduct ∞ R (metricTensorField g) x slots =
    (iterCov g 2 (metricRicci g) 2 x) slots -
      (metricTracePair0SAt g (leftPair x (iterCov g 2 (metricRicci g) 2 x) u v) / 3) *
        (metricTensorField g x) w
  rw [hprod, ← trace_hessian g x u v]
  dsimp only [R]
  ring

/-- In dimension three the orthogonal projection removing the metric trace can
only decrease the size of the covariant Hessian. -/
theorem normSq_hessian_le_ricci (g : SmoothRiemannianMetric I M)
    (hdim : Module.finrank ℝ E = 3) (x : M) :
    normSq0S g x 4 (iterCov g 2 (field g) 2 x) ≤
      normSq0S g x 4 (iterCov g 2 (metricRicci g) 2 x) := by
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  have hinv := metricInverseInBasis_of_orthonormal g b hb
  rw [← normSq0S_curry_sum g x 3 b hinv, ← normSq0S_curry_sum g x 3 b hinv]
  apply Finset.sum_le_sum
  intro i _
  rw [← normSq0S_curry_sum g x 2 b hinv, ← normSq0S_curry_sum g x 2 b hinv]
  apply Finset.sum_le_sum
  intro j _
  change normSq0S g x 2 (leftPair x (iterCov g 2 (field g) 2 x) (b i) (b j)) ≤ _
  rw [hessian_component_trace_free]
  change normSq0S g x 2 (_ - _ • metricTensor0S g x) ≤ _
  rw [normSq0S_sub_smul_metricTensor0S, hdim]
  push_cast
  nlinarith [sq_nonneg (metricTracePair0SAt g
    (leftPair x (iterCov g 2 (metricRicci g) 2 x) (b i) (b j)))]
-- End of normSq_hessian_le_ricci

/-- Shi measures derivatives of the full four-covariant Riemann tensor. The
squared norm of the Hessian of the trace-free Ricci tensor costs at most three
times that quantity on a three-dimensional slice. -/
theorem normSq_hessian_le_three_curvature (g : SmoothRiemannianMetric I M)
    (hdim : Module.finrank ℝ E = 3) (x : M) :
    normSq0S g x 4 (iterCov g 2 (field g) 2 x) ≤
      3 * normSq0S g x 6 (iterCov g 4 (metricRm04 g) 2 x) := by
  apply (normSq_hessian_le_ricci g hdim x).trans
  simpa only [hdim, Nat.cast_ofNat] using normSq_iterCov_ricci_le (k := 2) g x
-- End of normSq_hessian_le_three_curvature

end RicciFlow.TraceFreeRicci

end
end
