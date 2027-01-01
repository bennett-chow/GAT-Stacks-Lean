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
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import DifferentialGeometry.Analysis.Elliptic.Poisson
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.WeightedDivergence
import DifferentialGeometry.Geometry.Curvature.Bochner.Scalar.TensorFormula
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.MetricShift
import DifferentialGeometry.Geometry.Operator.Laplacian.TensorInner
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import DifferentialGeometry.Geometry.Operator.Hessian.Trace.Realization
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Laplacian
import DifferentialGeometry.Topology.Manifold.LocalExtrema

section
/-! # Contracted Bianchi and the gradient of the trace-free Ricci tensor -/

open Bundle DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open Curvature Connection Operator
open scoped _root_.Manifold ContDiff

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
/-! # Matching a smooth metric to a prescribed volume -/

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.VolumeNormalization
open Set MeasureTheory DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped _root_.Manifold ContDiff ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Total Riemannian volume, as a real number. -/
def volume (g : SmoothRiemannianMetric I M) : ℝ :=
  (riemannianVolumeMeasure I M g).real univ

/-- The spatially averaged scalar curvature of the metric. -/
def averageScalar (g : SmoothRiemannianMetric I M) : ℝ :=
  (∫ x, metricScalarAt g x ∂riemannianVolumeMeasure I M g) / volume g

/-- The constant multiplying the metric to prescribe its total volume. -/
def factor (V₀ : ℝ) (g : SmoothRiemannianMetric I M) : ℝ :=
  (V₀ / volume g) ^ (2 / (Module.finrank ℝ E : ℝ))

theorem volume_pos [Nonempty M] (g : SmoothRiemannianMetric I M) : 0 < volume g := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  exact measureReal_univ_pos

theorem factor_pos [Nonempty M] {V₀ : ℝ} (hV : 0 < V₀) (g : SmoothRiemannianMetric I M) :
    0 < factor V₀ g :=
  Real.rpow_pos_of_pos (div_pos hV (volume_pos g)) _

/-- The homothetic metric with the prescribed total volume in positive dimension. -/
def metric [Nonempty M] (V₀ : ℝ) (hV : 0 < V₀) (g : SmoothRiemannianMetric I M) :
    SmoothRiemannianMetric I M :=
  scaleMetric (factor V₀ g) (factor_pos hV g) g

theorem volume_scale (g : SmoothRiemannianMetric I M) {c : ℝ} (hc : 0 < c) :
    volume (scaleMetric c hc g) = (Real.sqrt c) ^ Module.finrank ℝ E * volume g := by
  simp only [volume, Measure.real, volume_scale_apply c hc g, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

/-- Prescribing the volume by a single constant gives that exact volume. -/
theorem volume_metric [Nonempty M] (hdim : 0 < Module.finrank ℝ E)
    {V₀ : ℝ} (hV : 0 < V₀) (g : SmoothRiemannianMetric I M) : volume (metric V₀ hV g) = V₀ := by
  let n : ℝ := Module.finrank ℝ E
  have hn : n ≠ 0 := (Nat.cast_pos.mpr hdim).ne'
  have hq : 0 < V₀ / volume g := div_pos hV (volume_pos g)
  rw [metric, volume_scale, factor, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul hq.le, ← Real.rpow_mul hq.le]
  rw [show 2 / n * (1 / 2) * n = 1 by field_simp, Real.rpow_one]
  exact div_mul_cancel₀ _ (volume_pos g).ne'
-- End of volume_metric

/-- The volume factors in an average cancel, leaving the inverse metric scale. -/
theorem averageScalar_scale (g : SmoothRiemannianMetric I M) {c : ℝ} (hc : 0 < c) :
    averageScalar (scaleMetric c hc g) = c⁻¹ * averageScalar g := by
  let d := Module.finrank ℝ E
  have hf : (Real.sqrt c) ^ d ≠ 0 := (pow_pos (Real.sqrt_pos.mpr hc) _).ne'
  simp only [averageScalar, metricScalarAt_scaleMetric, volume_scale, volume_scaleMetric,
    integral_smul_measure, ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    smul_eq_mul, integral_const_mul]
  field_simp [hf, d]
-- End of averageScalar_scale

end DifferentialGeometry.PDE.RicciFlow.VolumeNormalization

end
end

section
/-! # The three-dimensional almost-Schur inequality of De Lellis and Topping -/

noncomputable section

open Bundle Filter MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Elliptic DifferentialGeometry.PDE.RicciFlow.VolumeNormalization
open DifferentialGeometry.PDE.RicciFlow
open _root_.RicciFlow.TraceFreeRicci
open scoped _root_.Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Curvature.AlmostSchur

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [NeZero (Module.finrank ℝ E)]

/-- The scalar oscillation has a unique mean-zero smooth Poisson potential. -/
theorem existsUnique_scalar_poisson (g : SmoothRiemannianMetric I M) :
    ∃! f : C^∞⟮I, M; ℝ⟯, (∫ x, f x ∂riemannianVolumeMeasure I M g) = 0 ∧
      ∀ x : M, ΔG g f x = metricScalarAt g x - averageScalar g := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let q : C^∞⟮I, M; ℝ⟯ := ⟨fun x => metricScalarAt g x - averageScalar g,
    (metricScalar_smooth g).sub contMDiff_const⟩
  change ∃! f : C^∞⟮I, M; ℝ⟯, (∫ x, f x ∂μ) = 0 ∧ ∀ x : M, ΔG g f x = q x
  apply Analysis.Laplacian.existsUnique_meanZero_smooth_poisson
  change (∫ x, metricScalarAt g x - averageScalar g ∂μ) = 0
  have hri : Integrable (metricScalarAt g) μ :=
    (metricScalar_smooth g).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_sub hri (integrable_const _), integral_const, smul_eq_mul]
  change _ - volume g * ((∫ x, metricScalarAt g x ∂μ) / volume g) = 0
  field_simp [(volume_pos g).ne']
  ring
-- End of existsUnique_scalar_poisson

omit [CompleteSpace E] [ConnectedSpace M] in
private theorem closed_tensor_green (g : SmoothRiemannianMetric I M) {s : ℕ}
    (U : Tensor0SField (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s)
    (V : Tensor0SField (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (s + 1)) :
    (∫ x, inner0S g x s (covDiv0SField g V x) (U x) ∂riemannianVolumeMeasure I M g) =
      -(∫ x, inner0S g x (s + 1) (metricNabla0S g U x) (V x) ∂riemannianVolumeMeasure I M g) := by
  let χ : C^∞⟮I, M; ℝ⟯ := ⟨fun _ => 1, contMDiff_const⟩
  have h := integral_weighted_covDiv0SField_eq_neg_metricNabla0S_of_hasCompactSupport g s χ
    (HasCompactSupport.of_compactSpace _) U V
  have hz (x : M) : mvfderiv (I := I) (χ : M → ℝ) x = 0 := by
    simp [χ, mvfderiv]
  simpa [χ, hz, mvfderiv, inner0S, MetricFiberData.inner] using h

omit [ConnectedSpace M] in
/-- For every smooth test potential, the two integrations by parts convert
the Ricci-defect/Hessian pairing to a scalar/Laplacian pairing. -/
theorem integrated_bianchi_hessian (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) :
    (∫ x, metricScalarAt g x * ΔG g f x ∂riemannianVolumeMeasure I M g) =
      6 * ∫ x, inner0S g x 2
        (hessianSec (metricCov g) (metricCov_smooth g) f f.contMDiff x) (field g x)
        ∂riemannianVolumeMeasure I M g := by
  have hd (x : M) : differential1FormFun (I := I) (metricScalarAt g) x =
      (6 : ℝ) • covDiv0SField g (field g) x := by
    exact differential_eq_six_trace g x
  have hp (x : M) : g.inner x (gradG g ⟨_, metricScalar_smooth g⟩ x) (gradG g f x) =
      6 * inner0S g x 1 (covDiv0SField g (field g) x) (duSec (I := I) f f.contMDiff x) := by
    change g.inner x (gradientFun g (metricScalarAt g) x) (gradientFun g f x) = _
    rw [← inner0S_differential1FormFun_pair_eq_grad_inner g (metricScalarAt g) f x,
      hd, inner0S_smul_left]
    rfl
  have h1 := green_first_integral_inner_grad_eq_neg_integral_smul_laplacian g
    (metricScalar_smooth g) f.contMDiff (HasCompactSupport.of_compactSpace _)
  have hpp := integral_congr_ae (μ := riemannianVolumeMeasure I M g) (Eventually.of_forall hp)
  rw [integral_const_mul, closed_tensor_green] at hpp
  change (∫ x, g.inner x (gradG g ⟨_, metricScalar_smooth g⟩ x) (gradG g f x)
    ∂riemannianVolumeMeasure I M g) = -(∫ x, metricScalarAt g x * ΔG g f x
      ∂riemannianVolumeMeasure I M g) at h1
  rw [h1] at hpp
  change -_ = 6 * -(∫ x, inner0S g x 2
    (hessianSec (metricCov g) (metricCov_smooth g) f f.contMDiff x) (field g x)
    ∂riemannianVolumeMeasure I M g) at hpp
  linarith
-- End of integrated_bianchi_hessian

omit [NeZero (Module.finrank ℝ E)] [ConnectedSpace M] in
/-- Integrated Bochner on a closed slice. Each term uses the metric Hessian,
the scalar Laplacian and the Ricci curvature evaluated on the actual gradient. -/
theorem integrated_bochner (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) :
    let μ := riemannianVolumeMeasure I M g
    (∫ x, normSq0S g x 2 (hessianSec (metricCov g) (metricCov_smooth g) f f.contMDiff x) ∂μ) +
      (∫ x, metricRicciAt g x (vec2 (gradG g f x) (gradG g f x)) ∂μ) =
        ∫ x, (ΔG g f x) ^ 2 ∂μ := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let n : C^∞⟮I, M; ℝ⟯ := ⟨normGradSqFun g f, normGradSqFun_contMDiff g f.contMDiff⟩
  let d : C^∞⟮I, M; ℝ⟯ := ⟨ΔG g f, Δ_g_contMDiff g f⟩
  let Hf := hessianSec (metricCov g) (metricCov_smooth g) f f.contMDiff
  let h := fun x => normSq0S g x 2 (Hf x)
  let b := fun x => metricRicciAt g x (vec2 (gradG g f x) (gradG g f x))
  let p := fun x => g.inner x (gradG g d x) (gradG g f x)
  have hl : (∫ x, ΔG g n x ∂μ) = 0 := laplacian_integral_eq_zero g n.contMDiff
  have hp : (∫ x, p x ∂μ) = -(∫ x, (ΔG g f x) ^ 2 ∂μ) := by
    have h := green_first_integral_inner_grad_eq_neg_integral_smul_laplacian
      g d.contMDiff f.contMDiff (HasCompactSupport.of_compactSpace _)
    change (∫ x, p x ∂μ) = -(∫ x, ΔG g f x * ΔG g f x ∂μ) at h
    simpa only [pow_two] using h
  have hΔ : laplacian (metricCov g) g f = (d : M → ℝ) :=
    funext (laplacian_levi_eq g f.contMDiff)
  have hb (x : M) : h x + b x = (1 / 2 : ℝ) * ΔG g n x - p x := by
    have hbo := laplacian_gradient_norm_sq_eq g f.contMDiff x
    rw [hΔ] at hbo
    change laplacian (metricCov g) g n x = 2 * h x + 2 * b x +
      2 * g.inner x (gradG g f x) (gradG g d x) at hbo
    have hn : laplacian (metricCov g) g n x = ΔG g n x := laplacian_levi_eq g n.contMDiff x
    rw [hn, g.symm x (gradG g f x) (gradG g d x)] at hbo
    dsimp only [p]
    linarith
  have hh : Integrable h μ := (inner0S_contMDiff g Hf Hf).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hL : Integrable (fun x => ΔG g n x) μ :=
    (Δ_g_contMDiff g n).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpi : Integrable p μ := by
    have hsame (x : M) : inner0S g x 1 (duSec (I := I) d d.contMDiff x)
        (duSec (I := I) f f.contMDiff x) = p x :=
      inner0S_differential1FormFun_pair_eq_grad_inner g d f x
    have hc := (inner0S_contMDiff g (duSec d d.contMDiff) (duSec f f.contMDiff)).continuous
    exact (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).congr
      (Eventually.of_forall hsame)
  have hbi : Integrable b μ := by
    apply (((hL.const_mul (1 / 2 : ℝ)).sub hpi).sub hh).congr
    exact Eventually.of_forall fun x => (eq_sub_of_add_eq' (hb x)).symm
  have he := integral_congr_ae (μ := μ) (Eventually.of_forall hb)
  rw [integral_add hh hbi, integral_sub (hL.const_mul _) hpi, integral_const_mul, hl, hp] at he
  change (∫ x, h x ∂μ) + (∫ x, b x ∂μ) = ∫ x, (ΔG g f x) ^ 2 ∂μ
  linarith
-- End of integrated_bochner

omit [NeZero (Module.finrank ℝ E)] [ConnectedSpace M] [CompactSpace M] in
private theorem metric_trace_hessian (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    metricTracePair0SAt g (hessianSec (metricCov g) (metricCov_smooth g) f f.contMDiff x) =
      ΔG g f x := by
  have h := (scalarLap_smooth (metricCov g) (metricCov_smooth g) g
    (leviCivitaConnectionOfMetric_isMetricCompatible g) (x := x) f f.contMDiff).eq_trace
  exact h.symm.trans (laplacian_levi_eq g f.contMDiff x)

omit [NeZero (Module.finrank ℝ E)] [ConnectedSpace M] in
/-- The integrated Bochner identity with the trace removed from the Hessian.
In dimension n the exact coefficient is 1−1/n. -/
theorem integrated_traceFree_hessian (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (hn : 0 < Module.finrank ℝ E) :
    let n : ℝ := Module.finrank ℝ E
    let μ := riemannianVolumeMeasure I M g
    (∫ x, normSq0S g x 2 (hessianSec (metricCov g) (metricCov_smooth g) f f.contMDiff x -
        ((ΔG g f x) / n) • metricTensor0S g x) ∂μ) +
      (∫ x, metricRicciAt g x (vec2 (gradG g f x) (gradG g f x)) ∂μ) =
        (1 - 1/n) * ∫ x, (ΔG g f x) ^ 2 ∂μ := by
  let n : ℝ := Module.finrank ℝ E
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let Hf := hessianSec (metricCov g) (metricCov_smooth g) f f.contMDiff
  have hn' : n ≠ 0 := by dsimp only [n]; exact_mod_cast hn.ne'
  have he (x : M) : normSq0S g x 2 (Hf x - (ΔG g f x / n) • metricTensor0S g x) =
      normSq0S g x 2 (Hf x) - (ΔG g f x) ^ 2 / n := by
    rw [normSq0S_sub_smul_metricTensor0S, metric_trace_hessian]
    change _ - 2 * (_ / n) * _ + (_ / n) ^ 2 * n = _
    field_simp
    ring
  have hh : Integrable (fun x => normSq0S g x 2 (Hf x)) μ :=
    (inner0S_contMDiff g Hf Hf).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hd : Integrable (fun x => (ΔG g f x) ^ 2) μ :=
    ((Δ_g_contMDiff g f).continuous.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hI := integral_congr_ae (μ := μ) (Eventually.of_forall he)
  rw [integral_sub hh (hd.div_const n), integral_div] at hI
  have hb := integrated_bochner g f
  change (∫ x, normSq0S g x 2 (Hf x) ∂μ) + _ = ∫ x, (ΔG g f x) ^ 2 ∂μ at hb
  dsimp only
  change (∫ x, normSq0S g x 2 (Hf x - (ΔG g f x / n) • metricTensor0S g x) ∂μ) + _ = _
  rw [hI]
  calc
    _ = (∫ x, (ΔG g f x) ^ 2 ∂μ) - (∫ x, (ΔG g f x) ^ 2 ∂μ) / n := by linarith [hb]
    _ = _ := by ring
-- End of integrated_traceFree_hessian

omit [NeZero (Module.finrank ℝ E)] [ConnectedSpace M] [CompactSpace M] in
private theorem tracefree_square_bound (g : SmoothRiemannianMetric I M)
    (hdim : Module.finrank ℝ E = 3) (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    let Hf := hessianSec (metricCov g) (metricCov_smooth g) f f.contMDiff x
    (ΔG g f x) ^ 2 / 3 + 8 * inner0S g x 2 Hf (field g x) ≤
      normSq0S g x 2 Hf + 16 * normSq0S g x 2 (field g x) := by
  let Hf := hessianSec (metricCov g) (metricCov_smooth g) f f.contMDiff x
  let G := metricTensor0S g x
  let E₀ := field g x
  let d := ΔG g f x
  have hH : metricTracePair0SAt g Hf = d := by
    exact metric_trace_hessian g f x
  have hG : inner0S g x 2 G G = 3 := by
    change metricTracePair0SAt g (metricTensor0S g x) = 3
    rw [metricTracePair0SAt_metric, hdim]
    norm_num
  have hE : inner0S g x 2 G E₀ = 0 := by
    change inner0S g x 2 G (field g x) = 0
    rw [field_apply, inner0S_sub_right, inner0S_smul_right]
    change metricScalarAt g x - (metricScalarAt g x / 3) * inner0S g x 2 G G = 0
    rw [hG]
    ring
  have hs := normSq0S_nonneg g x 2 (Hf - (d / 3) • G - (4 : ℝ) • E₀)
  rw [normSq0S_sub, normSq0S_sub_smul_metricTensor0S, hH, hdim, inner0S_smul_right,
    inner0S_sub_left, inner0S_smul_left, hE, Tensor0SBundle.normSq0S_smul] at hs
  change d ^ 2 / 3 + 8 * inner0S g x 2 Hf E₀ ≤ normSq0S g x 2 Hf + 16 * normSq0S g x 2 E₀
  norm_num at hs
  simp only [normSq0S_eq_inner]
  linarith only [hs]

omit [NeZero (Module.finrank ℝ E)] in
/-- De Lellis–Topping almost-Schur inequality, in dimension three, for the
Riemannian volume and the actual trace-free Ricci tensor on a closed metric. -/
theorem scalar_variance_le_twenty_four (g : SmoothRiemannianMetric I M)
    (hdim : Module.finrank ℝ E = 3)
    (hRic : ∀ (x : M) (v : TangentSpace I x), 0 ≤ metricRicciAt g x (vec2 v v)) :
    (∫ x, (metricScalarAt g x - averageScalar g) ^ 2 ∂riemannianVolumeMeasure I M g) ≤
      24 * ∫ x, normSq0S g x 2 (field g x) ∂riemannianVolumeMeasure I M g := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; decide⟩
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  obtain ⟨f, ⟨_, hf⟩, _⟩ := existsUnique_scalar_poisson g
  let Hf := hessianSec (metricCov g) (metricCov_smooth g) f f.contMDiff
  let E₀ := field g
  let d := ΔG g f
  have hd : Integrable d μ := (Δ_g_contMDiff g f).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hd₂ : Integrable (fun x => d x ^ 2) μ :=
    ((Δ_g_contMDiff g f).continuous.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he (U V : Tensor0SField (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2) :
      Integrable (fun x => inner0S g x 2 (U x) (V x)) μ :=
    (inner0S_contMDiff g U V).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hμd : (∫ x, d x ∂μ) = 0 := laplacian_integral_eq_zero g f.contMDiff
  have hm (x : M) : metricScalarAt g x * d x = d x ^ 2 + averageScalar g * d x := by
    have hx : d x = metricScalarAt g x - averageScalar g := hf x
    rw [hx]
    ring
  have hR := integral_congr_ae (μ := μ) (Eventually.of_forall hm)
  rw [integral_add hd₂ (hd.const_mul _), integral_const_mul, hμd, mul_zero, add_zero] at hR
  have hpair := integrated_bianchi_hessian g f
  change (∫ x, metricScalarAt g x * d x ∂μ) =
    6 * ∫ x, inner0S g x 2 (Hf x) (E₀ x) ∂μ at hpair
  rw [hR] at hpair
  have hB := integrated_bochner g f
  have hsign : 0 ≤ ∫ x, metricRicciAt g x (vec2 (gradG g f x) (gradG g f x)) ∂μ :=
    integral_nonneg (fun x => hRic x _)
  have hnorm : (∫ x, normSq0S g x 2 (Hf x) ∂μ) ≤ ∫ x, d x ^ 2 ∂μ := by
    change (∫ x, normSq0S g x 2 (Hf x) ∂μ) + _ = ∫ x, d x ^ 2 ∂μ at hB
    linarith
  have hi := integral_mono ((hd₂.div_const 3).add ((he Hf E₀).const_mul 8))
    ((he Hf Hf).add ((he E₀ E₀).const_mul 16)) (tracefree_square_bound g hdim f)
  simp only [Pi.add_apply] at hi
  rw [integral_add (hd₂.div_const 3) ((he Hf E₀).const_mul _), integral_div,
    integral_const_mul, integral_add (he Hf Hf) ((he E₀ E₀).const_mul _), integral_const_mul] at hi
  change (∫ x, d x ^ 2 ∂μ) / 3 + 8 * (∫ x, inner0S g x 2 (Hf x) (E₀ x) ∂μ) ≤
    (∫ x, normSq0S g x 2 (Hf x) ∂μ) + 16 * ∫ x, normSq0S g x 2 (E₀ x) ∂μ at hi
  have hvariance : (∫ x, (metricScalarAt g x - averageScalar g) ^ 2 ∂μ) = ∫ x, d x ^ 2 ∂μ :=
    integral_congr_ae (Eventually.of_forall fun x => congrArg (fun z : ℝ => z ^ 2) (hf x).symm)
  change (∫ x, (metricScalarAt g x - averageScalar g) ^ 2 ∂μ) ≤
    24 * ∫ x, normSq0S g x 2 (E₀ x) ∂μ
  rw [hvariance]
  linarith
-- End of scalar_variance_le_twenty_four

end DifferentialGeometry.Geometry.Curvature.AlmostSchur

end
end

section
/-! # The sharp dimensional almost-Schur inequality and its square remainder -/

noncomputable section

open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.VolumeNormalization
open _root_.RicciFlow.TraceFreeRicci
open scoped _root_.Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Curvature.AlmostSchur

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Subtract the pure-trace part of a smooth covariant two-tensor. -/
def traceFreePart (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2) :
    Tensor0SField (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2 :=
  A - ((Module.finrank ℝ E : ℝ)⁻¹) • tensor0SFieldSmulByFun (n := (∞ : WithTop ℕ∞)) (s := 2)
    (fun x => metricTracePair0SAt g (A x)) (inner0S_contMDiff g (metricTensorField g) A)
    (metricTensorField g)

omit [CompleteSpace E] [T2Space M] in
theorem traceFreePart_apply (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2) (x : M) :
    traceFreePart g A x = A x -
      (metricTracePair0SAt g (A x) / (Module.finrank ℝ E : ℝ)) • metricTensor0S g x := by
  change A x - (Module.finrank ℝ E : ℝ)⁻¹ •
      ((metricTracePair0SAt g (A x)) • metricTensor0S g x) = _
  rw [smul_smul, div_eq_inv_mul]

omit [CompleteSpace E] [T2Space M] in
theorem trace_traceFreePart (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2) (x : M)
    (hn : 0 < Module.finrank ℝ E) : metricTracePair0SAt g (traceFreePart g A x) = 0 := by
  rw [traceFreePart_apply, metricTracePair0SAt_sub, metricTracePair0SAt_smul,
    metricTracePair0SAt_metric]
  field_simp [show (Module.finrank ℝ E : ℝ) ≠ 0 by exact_mod_cast hn.ne']
  ring

variable [I.Boundaryless] [CompactSpace M]

omit [CompactSpace M] in
private theorem hessian_trace_eq_delta (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    metricTracePair0SAt g (hessianSec (metricCov g) (metricCov_smooth g) f f.contMDiff x) =
      ΔG g f x := by
  have h := (scalarLap_smooth (metricCov g) (metricCov_smooth g) g
    (leviCivitaConnectionOfMetric_isMetricCompatible g) (x := x) f f.contMDiff).eq_trace
  exact h.symm.trans (laplacian_levi_eq g f.contMDiff x)

/-- In dimension n, the pairing of the two trace-free parts of Ricci and
the Hessian is (1/2−1/n) times the integrated scalar/Laplacian pairing. -/
theorem integrated_traceFree_ricci_hessian (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (hn : 0 < Module.finrank ℝ E) :
    let n : ℝ := Module.finrank ℝ E
    let μ := riemannianVolumeMeasure I M g
    let Hf := hessianSec (metricCov g) (metricCov_smooth g) f f.contMDiff
    (∫ x, inner0S g x 2 (traceFreePart g Hf x) (traceFreePart g (metricRicci g) x) ∂μ) =
      (1 / 2 - 1 / n) * ∫ x, metricScalarAt g x * ΔG g f x ∂μ := by
  let n : ℝ := Module.finrank ℝ E
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let : NeZero (Module.finrank ℝ E) := ⟨hn.ne'⟩
  let Hf := hessianSec (metricCov g) (metricCov_smooth g) f f.contMDiff
  let E₀ := traceFreePart g (metricRicci g)
  let RD := fun x => metricScalarAt g x * ΔG g f x
  let p := fun x => inner0S g x 2 (Hf x) (field g x)
  have horth (x : M) : inner0S g x 2 (metricTensor0S g x) (E₀ x) = 0 :=
    trace_traceFreePart g (metricRicci g) x hn
  have hHG (x : M) : inner0S g x 2 (Hf x) (metricTensor0S g x) = ΔG g f x :=
    (inner0S_symm g x _ _).trans (hessian_trace_eq_delta g f x)
  have he (x : M) : inner0S g x 2 (traceFreePart g Hf x) (E₀ x) =
      p x + (1 / 3 - 1 / n) * RD x := by
    rw [traceFreePart_apply, inner0S_sub_left, inner0S_smul_left, horth, mul_zero, sub_zero]
    dsimp only [E₀, p, RD]
    rw [traceFreePart_apply, field_apply, inner0S_sub_right, inner0S_smul_right,
      inner0S_sub_right, inner0S_smul_right]
    change _ - (metricScalarAt g x / n) * inner0S g x 2 (Hf x) (metricTensor0S g x) =
      _ - (metricScalarAt g x / 3) * inner0S g x 2 (Hf x) (metricTensor0S g x) + _
    rw [hHG]
    change inner0S g x 2 (Hf x) (metricRicciAt g x) - _ =
      inner0S g x 2 (Hf x) (metricRicciAt g x) - _ + _
    ring
  have hp : Integrable p μ :=
    (inner0S_contMDiff g Hf (field g)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hRD : Integrable RD μ :=
    ((metricScalar_smooth g).continuous.mul (Δ_g_contMDiff g f).continuous
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hI := integral_congr_ae (μ := μ) (Eventually.of_forall he)
  rw [integral_add hp (hRD.const_mul _), integral_const_mul] at hI
  have hBI := integrated_bianchi_hessian g f
  change (∫ x, RD x ∂μ) = 6 * ∫ x, p x ∂μ at hBI
  dsimp only
  change (∫ x, inner0S g x 2 (traceFreePart g Hf x) (E₀ x) ∂μ) =
    (1 / 2 - 1 / n) * ∫ x, RD x ∂μ
  rw [hI, hBI]
  ring
-- End of integrated_traceFree_ricci_hessian

/-- Exact square remainder for the sharp almost-Schur inequality, for a
Poisson potential of the scalar fluctuation. No sign of Ricci is assumed. -/
theorem scalar_variance_remainder (g : SmoothRiemannianMetric I M)
    (hn : 3 ≤ Module.finrank ℝ E) (f : C^∞⟮I, M; ℝ⟯)
    (hP : ∀ x : M, ΔG g f x = metricScalarAt g x - averageScalar g) :
    let n : ℝ := Module.finrank ℝ E
    let μ := riemannianVolumeMeasure I M g
    let E₀ := traceFreePart g (metricRicci g)
    let H₀ := traceFreePart g (hessianSec (metricCov g) (metricCov_smooth g) f f.contMDiff)
    let c := 2 * (n - 1) / (n - 2)
    (4 * n * (n - 1) / (n - 2) ^ 2) * (∫ x, normSq0S g x 2 (E₀ x) ∂μ) -
        (∫ x, (metricScalarAt g x - averageScalar g) ^ 2 ∂μ) =
      (n / (n - 1)) * ((∫ x, normSq0S g x 2 (H₀ x - c • E₀ x) ∂μ) +
        ∫ x, metricRicciAt g x (vec2 (gradG g f x) (gradG g f x)) ∂μ) := by
  let n : ℝ := Module.finrank ℝ E
  have hn3 : 3 ≤ n := by dsimp only [n]; exact_mod_cast hn
  have hn' : 0 < Module.finrank ℝ E := by omega
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let c := 2 * (n - 1) / (n - 2)
  let m := 1 - 1/n
  let e := 1 / 2 - 1/n
  let w := n / (n - 1)
  let k := 4 * n * (n - 1) / (n - 2) ^ 2
  let Hf := hessianSec (metricCov g) (metricCov_smooth g) f f.contMDiff
  let H₀ := traceFreePart g Hf
  let E₀ := traceFreePart g (metricRicci g)
  let d := ΔG g f
  let A := ∫ x, d x ^ 2 ∂μ
  let B := ∫ x, normSq0S g x 2 (E₀ x) ∂μ
  let D := ∫ x, normSq0S g x 2 (H₀ x) ∂μ
  let J := ∫ x, metricRicciAt g x (vec2 (gradG g f x) (gradG g f x)) ∂μ
  let W := ∫ x, normSq0S g x 2 (H₀ x - c • E₀ x) ∂μ
  let P := ∫ x, inner0S g x 2 (H₀ x) (E₀ x) ∂μ
  have hcoeff : w * (m - 2*c*e) = -1 ∧ w * c^2 = k := by
    have hn0 : n ≠ 0 := by linarith
    have hn1 : n - 1 ≠ 0 := by linarith
    have hn2 : n - 2 ≠ 0 := by linarith
    dsimp only [w, c, e, m, k]
    constructor <;> field_simp <;> ring
  have hi (U V : Tensor0SField (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2) :
      Integrable (fun x => inner0S g x 2 (U x) (V x)) μ :=
    (inner0S_contMDiff g U V).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hwPoint (x : M) : normSq0S g x 2 (H₀ x - c • E₀ x) =
      normSq0S g x 2 (H₀ x) - (2*c) * inner0S g x 2 (H₀ x) (E₀ x) +
        c^2 * normSq0S g x 2 (E₀ x) := by
    rw [normSq0S_sub, inner0S_smul_right, Tensor0SBundle.normSq0S_smul]
    ring
  have hW : W = D - (2*c)*P + c^2*B := by
    have hh : Integrable (fun x => normSq0S g x 2 (H₀ x)) μ := hi H₀ H₀
    have hr : Integrable (fun x => normSq0S g x 2 (E₀ x)) μ := hi E₀ E₀
    have hsub : Integrable (fun x => normSq0S g x 2 (H₀ x) -
        (2*c) * inner0S g x 2 (H₀ x) (E₀ x)) μ := hh.sub ((hi H₀ E₀).const_mul (2*c))
    have hI := integral_congr_ae (μ := μ) (Eventually.of_forall hwPoint)
    rw [integral_add hsub (hr.const_mul _), integral_sub hh ((hi H₀ E₀).const_mul _),
      integral_const_mul, integral_const_mul] at hI
    exact hI
  have hH (x : M) : H₀ x = Hf x - (d x / n) • metricTensor0S g x := by
    rw [show H₀ = traceFreePart g Hf from rfl, traceFreePart_apply, hessian_trace_eq_delta]
  have hD : D + J = m * A := by
    have hI := integrated_traceFree_hessian g f hn'
    have he := integral_congr_ae (μ := μ) (Eventually.of_forall fun x =>
      congrArg (normSq0S g x 2) (hH x))
    change (∫ x, normSq0S g x 2 (Hf x - (d x / n) • metricTensor0S g x) ∂μ) + J = m * A at hI
    rw [← he] at hI
    exact hI
  have hμd : (∫ x, d x ∂μ) = 0 := laplacian_integral_eq_zero g f.contMDiff
  have hd : Integrable d μ := (Δ_g_contMDiff g f).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hd₂ : Integrable (fun x => d x ^ 2) μ :=
    ((Δ_g_contMDiff g f).continuous.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hRD : (∫ x, metricScalarAt g x * d x ∂μ) = A := by
    have hPoint (x : M) : metricScalarAt g x * d x = d x ^ 2 + averageScalar g * d x := by
      change metricScalarAt g x * ΔG g f x = (ΔG g f x) ^ 2 + averageScalar g * ΔG g f x
      rw [hP]
      ring
    have hI := integral_congr_ae (μ := μ) (Eventually.of_forall hPoint)
    rwa [integral_add hd₂ (hd.const_mul _), integral_const_mul, hμd, mul_zero, add_zero] at hI
  have hPA : P = e * A := by
    have hI := integrated_traceFree_ricci_hessian g f hn'
    change P = e * ∫ x, metricScalarAt g x * d x ∂μ at hI
    rwa [hRD] at hI
  have hvar : (∫ x, (metricScalarAt g x - averageScalar g) ^ 2 ∂μ) = A :=
    integral_congr_ae (Eventually.of_forall fun x => congrArg (fun z : ℝ => z ^ 2) (hP x).symm)
  change k * B - (∫ x, (metricScalarAt g x - averageScalar g) ^ 2 ∂μ) = w * (W + J)
  rw [hvar, hW, hPA, eq_sub_of_add_eq hD]
  calc
    k * B - A = (w * c^2) * B + (w * (m - 2*c*e)) * A := by rw [hcoeff.1, hcoeff.2]; ring
    _ = _ := by ring
-- End of scalar_variance_remainder

/-- De Lellis–Topping's sharp almost-Schur inequality in all dimensions
at least three, with actual Riemannian measure and nonnegative Ricci. -/
theorem scalar_variance_le_sharp [ConnectedSpace M] (g : SmoothRiemannianMetric I M)
    (hn : 3 ≤ Module.finrank ℝ E)
    (hRic : ∀ (x : M) (v : TangentSpace I x), 0 ≤ metricRicciAt g x (vec2 v v)) :
    let n : ℝ := Module.finrank ℝ E
    let μ := riemannianVolumeMeasure I M g
    (∫ x, (metricScalarAt g x - averageScalar g) ^ 2 ∂μ) ≤
      (4 * n * (n - 1) / (n - 2)^2) *
        (∫ x, normSq0S g x 2 (traceFreePart g (metricRicci g) x) ∂μ) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨f, ⟨_, hP⟩, _⟩ := existsUnique_scalar_poisson g
  have h := scalar_variance_remainder g hn f hP
  dsimp only at h ⊢
  apply sub_nonneg.mp
  rw [h]
  have hn' : 3 ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hn
  exact mul_nonneg (div_nonneg (by linarith) (by linarith)) (add_nonneg
    (integral_nonneg fun x => normSq0S_nonneg g x 2 _) (integral_nonneg fun x => hRic x _))
-- End of scalar_variance_le_sharp

end DifferentialGeometry.Geometry.Curvature.AlmostSchur

end
end

section
/-!
# Differential of the actual squared gradient norm

Metric compatibility and the actual Hessian give the differential of the
squared norm of the metric gradient.
-/

noncomputable section
open scoped _root_.Manifold ContDiff
open Bundle DifferentialGeometry DifferentialGeometry.Geometry.Connection

namespace DifferentialGeometry.Geometry.Operator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- Differentiate the actual squared gradient norm using the actual metric Hessian. -/
theorem mvfderiv_normGradSqFun (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (x : M) (v : TangentSpace I x) :
    mvfderiv I (normGradSqFun g f) x v =
      2 * hessFun g f x v (gradientFun g f x) := by
  let G := gradientFun g f
  have hG : MDifferentiableAt I I.tangent
      (fun y => TotalSpace.mk' E y (G y)) x :=
    (gradientFun_smooth g f.contMDiff).mdifferentiableAt (by simp)
  have h := (LeviCivita_isMetricCompatible g).mvfderiv_inner v hG hG
  have heq : (fun y => gradFun g f y) = G := by funext y; rfl
  rw [hessFun_eq_cov_grad g f.contMDiff, heq]
  change mvfderiv I (fun y => g.inner y (G y) (G y)) x v = _
  rw [h, g.symm x (G x)]
  change _ = 2 * g.inner x (LeviCivita g G x v) (G x)
  ring

end DifferentialGeometry.Geometry.Operator
end
end

section
/-!
# The canonical Hessian tensor and its smooth section

The unbundled tensor requires no global smoothness witness in its type. On
smooth functions it agrees with the actual Levi-Civita Hessian section. This
lets integral identities mention Hessians without prescribing values or
smooth extensions beyond the open time interval where the PDE is imposed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates
namespace DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The canonical unbundled Hessian equals the smooth Levi-Civita Hessian section. -/
theorem hessianSec_eq_hessTensorAt (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    hessianSec (metricCov g) (metricCov_smooth g) f hf x = hessTensorAt g f x := by
  ext V
  have hv : vec2 (V 0) (V 1) = V := by
    ext i
    fin_cases i <;> simp [vec2]
  rw [← hv, hessTensorAt_apply,
    hessSec_inner_cov (I := I) (cov := metricCov g) (metricCov_smooth g) g
      (leviCivitaConnectionOfMetric_isMetricCompatible g) f hf x (V 0) (V 1),
    hessFun_eq_cov_grad g hf x (V 0) (V 1)]
  rfl
end DifferentialGeometry.Geometry.Operator
end
end

section
/-! # Equality in the almost-Schur inequality -/

noncomputable section

open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.PDE.RicciFlow.VolumeNormalization
open scoped _root_.Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Curvature.AlmostSchur

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [I.Boundaryless] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [CompleteSpace E] [I.Boundaryless] in
private theorem everywhere_zero_of_integral_zero (g : SmoothRiemannianMetric I M)
    {u : M → ℝ} (hc : Continuous u) (h0 : ∀ x, 0 ≤ u x)
    (hI : (∫ x, u x ∂riemannianVolumeMeasure I M g) = 0) (x : M) : u x = 0 := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  have hi : Integrable u μ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hae : u =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall h0) hi).mp hI
  exact Measure.eqOn_open_of_ae_eq (μ := μ) (U := univ) (f := u) (g := fun _ => (0 : ℝ))
    (by rwa [Measure.restrict_univ]) isOpen_univ hc.continuousOn continuous_zero.continuousOn
    (mem_univ x)

omit [T2Space M] [I.Boundaryless] [CompactSpace M] in
private theorem scalar_nonnegative_of_ricci (g : SmoothRiemannianMetric I M)
    (x : M) (hRic : ∀ v : TangentSpace I x, 0 ≤ metricRicciAt g x (vec2 v v)) :
    0 ≤ metricScalarAt g x := by
  classical
  obtain ⟨B, hB⟩ := exists_orthonormal_basis g x
  have htr := metricTracePair0SAt_eq_sum_basis g B _ (metricInverseInBasis_of_orthonormal g B hB)
    (metricRicciAt g x)
  change 0 ≤ metricTracePair0SAt g (metricRicciAt g x)
  rw [htr]
  simpa [identityInvMetric, diagonalInvMetric] using Finset.sum_nonneg
    (s := Finset.univ) fun i _ => hRic (B i)

omit [CompactSpace M] in
private theorem ricci_gradient_continuous (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) :
    Continuous (fun x => metricRicciAt g x (vec2 (gradG g f x) (gradG g f x))) := by
  have h := (TensorMultilinear.contMDiff_tensor0SField_apply (metricRicci g)
    (fun _ => gradG g f)).continuous
  apply h.congr
  intro x
  apply congrArg (metricRicci g x)
  ext i
  fin_cases i <;> rfl

omit [CompactSpace M] in
private theorem trace_hessian_eq_laplacian (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    metricTracePair0SAt g (hessianSec (metricCov g) (metricCov_smooth g) f f.contMDiff x) =
      ΔG g f x := by
  have h := (scalarLap_smooth (metricCov g) (metricCov_smooth g) g
    (leviCivitaConnectionOfMetric_isMetricCompatible g) (x := x) f f.contMDiff).eq_trace
  exact h.symm.trans (laplacian_levi_eq g f.contMDiff x)

private theorem scalar_eq_average_of_maximum (g : SmoothRiemannianMetric I M)
    (hn : 3 ≤ Module.finrank ℝ E) (f : C^∞⟮I, M; ℝ⟯)
    (hP : ∀ x : M, ΔG g f x = metricScalarAt g x - averageScalar g)
    (hR : ∀ x, 0 ≤ metricScalarAt g x) (hr : 0 < averageScalar g)
    (hJ : ∀ x, metricRicciAt g x (vec2 (gradG g f x) (gradG g f x)) = 0)
    (hW : ∀ x, traceFreePart g (hessianSec (metricCov g) (metricCov_smooth g) f f.contMDiff) x =
      (2 * ((Module.finrank ℝ E : ℝ) - 1) / ((Module.finrank ℝ E : ℝ) - 2)) •
        traceFreePart g (metricRicci g) x) : ∀ x : M, metricScalarAt g x = averageScalar g := by
  intro y
  let n : ℝ := Module.finrank ℝ E
  have hn3 : 3 ≤ n := by dsimp only [n]; exact_mod_cast hn
  let G := gradG g f
  let S := normGradSqFun g f
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMaxOn
    (show (univ : Set M).Nonempty from ⟨y, trivial⟩)
    (normGradSqFun_contMDiff g f.contMDiff).continuous.continuousOn
  have hl : IsLocalMax S x := hx.isLocalMax (univ_mem)
  have hd := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (G x))
    (hl.mvfderiv_eq_zero (I := I) BoundarylessManifold.isInteriorPoint)
  have hH : hessFun g f x (G x) (G x) = 0 := by
    change mvfderiv I (normGradSqFun g f) x (G x) = 0 at hd
    rw [mvfderiv_normGradSqFun] at hd
    change 2 * hessFun g f x (G x) (G x) = 0 at hd
    linarith
  have hT := congrArg (fun T : Tensor0SSpace 2 I x => T (vec2 (G x) (G x))) (hW x)
  rw [traceFreePart_apply, traceFreePart_apply, trace_hessian_eq_laplacian,
    hessianSec_eq_hessTensorAt, hP] at hT
  simp only [Tensor0SSpace.sub_apply, Tensor0SSpace.smul_apply, smul_eq_mul,
    hessTensorAt_apply, metricTensor0S_apply] at hT
  change hessFun g f x (G x) (G x) - (metricScalarAt g x - averageScalar g) / n * S x =
    2 * (n - 1) / (n - 2) * (metricRicciAt g x (vec2 (G x) (G x)) -
      metricScalarAt g x / n * S x) at hT
  rw [hH, hJ] at hT
  have halg : averageScalar g / n + metricScalarAt g x / (n - 2) > 0 :=
    add_pos_of_pos_of_nonneg (div_pos hr (by linarith)) (div_nonneg (hR x) (by linarith))
  have hprod : (averageScalar g / n + metricScalarAt g x / (n - 2)) * S x = 0 := by
    field_simp [show n ≠ 0 by linarith, show n - 2 ≠ 0 by linarith] at hT ⊢
    nlinarith only [hT]
  have hmax0 := (mul_eq_zero.mp hprod).resolve_left halg.ne'
  have hz (z : M) : G z = 0 := by
    by_contra hne
    have hpos : 0 < S z := g.pos z _ hne
    have hle : S z ≤ S x := hx (mem_univ z)
    linarith
  have hgrad : gradG g f = 0 := by
    ext z
    exact hz z
  have hd0 : ΔG g f y = 0 := by
    rw [Δ_g_def, hgrad]
    exact divergence_g_zero g y
  exact sub_eq_zero.mp ((hP y).symm.trans hd0)

/-- Equality in the sharp almost-Schur inequality characterizes the
Einstein metric with constant Ricci factor equal to the mean scalar divided by n. -/
theorem scalar_variance_eq_iff_einstein [ConnectedSpace M] (g : SmoothRiemannianMetric I M)
    (hn : 3 ≤ Module.finrank ℝ E)
    (hRic : ∀ (x : M) (v : TangentSpace I x), 0 ≤ metricRicciAt g x (vec2 v v)) :
    let n : ℝ := Module.finrank ℝ E
    let μ := riemannianVolumeMeasure I M g
    ((∫ x, (metricScalarAt g x - averageScalar g) ^ 2 ∂μ) =
      (4 * n * (n - 1) / (n - 2) ^ 2) *
        (∫ x, normSq0S g x 2 (traceFreePart g (metricRicci g) x) ∂μ)) ↔
      ∀ x : M, metricRicciAt g x = (averageScalar g / n) • metricTensor0S g x := by
  let n : ℝ := Module.finrank ℝ E
  let μ := riemannianVolumeMeasure I M g
  let E₀ := traceFreePart g (metricRicci g)
  let k := 4*n*(n-1)/(n-2)^2
  let c := 2*(n-1)/(n-2)
  let A := ∫ x, (metricScalarAt g x - averageScalar g)^2 ∂μ
  let B := ∫ x, normSq0S g x 2 (E₀ x) ∂μ
  have hn3 : 3 ≤ n := by dsimp only [n]; exact_mod_cast hn
  have hn0 : 0 < n := by linarith
  have hk : 0 < k := div_pos (mul_pos (mul_pos (by norm_num) hn0) (by linarith))
    (sq_pos_of_pos (by linarith))
  have hscalar (x : M) : 0 ≤ metricScalarAt g x := scalar_nonnegative_of_ricci g x (hRic x)
  have hAvg : 0 ≤ averageScalar g := div_nonneg (integral_nonneg hscalar) (volume_pos g).le
  have hE (x : M) : E₀ x = metricRicciAt g x - (metricScalarAt g x / n) • metricTensor0S g x :=
    traceFreePart_apply g (metricRicci g) x
  change (A = k*B) ↔ _
  constructor
  · intro heq
    let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
    obtain ⟨f, ⟨_, hP⟩, _⟩ := existsUnique_scalar_poisson g
    let H₀ := traceFreePart g (hessianSec (metricCov g) (metricCov_smooth g) f f.contMDiff)
    let U := H₀ - c • E₀
    let W := ∫ x, normSq0S g x 2 (U x) ∂μ
    let J := ∫ x, metricRicciAt g x (vec2 (gradG g f x) (gradG g f x)) ∂μ
    have hr := scalar_variance_remainder g hn f hP
    change k*B-A = (n/(n-1))*(W+J) at hr
    have hW : 0 ≤ W := integral_nonneg fun x => normSq0S_nonneg g x 2 _
    have hJ : 0 ≤ J := integral_nonneg fun x => hRic x _
    have hjw : W+J = 0 := by
      rw [← heq, sub_self] at hr
      exact (mul_eq_zero.mp hr.symm).resolve_left (div_pos hn0 (by linarith)).ne'
    have huw (x : M) : H₀ x = c • E₀ x := by
      apply sub_eq_zero.mp
      apply (normSq0S_eq_zero_iff g x 2 _).mp
      exact everywhere_zero_of_integral_zero g (inner0S_contMDiff g U U).continuous
        (fun x => normSq0S_nonneg g x 2 (U x)) (show W = 0 by linarith) x
    have huj (x : M) : metricRicciAt g x (vec2 (gradG g f x) (gradG g f x)) = 0 :=
      everywhere_zero_of_integral_zero g (ricci_gradient_continuous g f) (fun z => hRic z _)
        (show J = 0 by linarith) x
    have hsame (x : M) : metricScalarAt g x = averageScalar g := by
      rcases eq_or_lt_of_le hAvg with ha | ha
      · rw [← ha]
        apply everywhere_zero_of_integral_zero g (metricScalar_smooth g).continuous hscalar _ x
        exact (div_eq_zero_iff.mp ha.symm).resolve_right (volume_pos g).ne'
      · exact scalar_eq_average_of_maximum g hn f hP hscalar ha huj huw x
    have hA : A = 0 := by simp [A, hsame]
    have hB : B = 0 := (mul_eq_zero.mp (heq.symm.trans hA)).resolve_left hk.ne'
    intro x
    have h0 := (normSq0S_eq_zero_iff g x 2 (E₀ x)).mp <|
      everywhere_zero_of_integral_zero g (inner0S_contMDiff g E₀ E₀).continuous
        (fun z => normSq0S_nonneg g z 2 (E₀ z)) hB x
    exact sub_eq_zero.mp (by rwa [hE, hsame] at h0)
  · intro h
    have hs (x : M) : metricScalarAt g x = averageScalar g := by
      change metricTracePair0SAt g (metricRicciAt g x) = _
      rw [h, metricTracePair0SAt_smul, metricTracePair0SAt_metric]
      change averageScalar g / n * n = averageScalar g
      field_simp
    have he (x : M) : E₀ x = 0 := by rw [hE, hs, h, sub_self]
    have hB : B = 0 := by
      have hz (x : M) : normSq0S g x 2 (E₀ x) = 0 := (normSq0S_eq_zero_iff g x 2 _).mpr (he x)
      calc B = ∫ _ : M, (0 : ℝ) ∂μ := integral_congr_ae (Eventually.of_forall hz)
           _ = 0 := integral_zero _ _
    rw [hB, mul_zero]
    simp [A, hs]
-- End of scalar_variance_eq_iff_einstein

end DifferentialGeometry.Geometry.Curvature.AlmostSchur
end
end
