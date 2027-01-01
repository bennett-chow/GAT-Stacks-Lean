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
import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.PositiveRicci.Blowup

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
/-! # The squared norm of trace-free Ricci in dimension three

Subtracting one third of the scalar curvature times the metric removes the trace.
The squared norm of the resulting covariant tensor is the scalar quantity controlled
by Hamilton's pinching estimate.
-/

namespace DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The orthogonal trace decomposition for the Ricci tensor of a three-dimensional metric. -/
theorem normSq_traceFreeRicci_three (hdim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (x : M) :
    normSq0S g x 2 (metricRicci g x - (metricScalarAt g x / 3) • metricTensor0S g x) =
      normSq0S g x 2 (metricRicci g x) - (metricScalarAt g x) ^ 2 / 3 := by
  rw [normSq0S_sub_smul_metricTensor0S, hdim]
  change _ - 2 * (_ / 3) * metricScalarAt g x + _ = _
  push_cast
  ring

/-- Zero scalar defect forces the trace-free Ricci tensor itself to vanish at the point. -/
theorem traceFreeRicci_eq_zero_of_defect_eq_zero (hdim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (x : M)
    (h : normSq0S g x 2 (metricRicci g x) - (metricScalarAt g x) ^ 2 / 3 = 0) :
    metricRicci g x - (metricScalarAt g x / 3) • metricTensor0S g x = 0 :=
  (normSq0S_eq_zero_iff g x 2 _).mp ((normSq_traceFreeRicci_three hdim g x).trans h)

end DifferentialGeometry.Geometry.Curvature
end

section
/-! # Mean-square scalar oscillation on Hamilton's actual scalar records -/

noncomputable section

open Bundle Filter MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.PDE.RicciFlow.VolumeNormalization
open _root_.RicciFlow.TraceFreeRicci
open scoped _root_.Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every chosen scalar record satisfies the almost-Schur mean-square error
bound before taking any limit. The average and volume are measured in that
record's own terminal metric. -/
theorem record_scalar_variance_rate {T : ℝ} (hT : 0 < T)
    (hM : isClosedThreeManifold (I := I) (M := M)) (g₀ : SmoothRiemannianMetric I M)
    (hpos : positiveRicciMetric g₀) (P : HamiltonFiniteTimeFlow (I := I) g₀)
    (hD : P.D = RealTimeInterval.closedOpen 0 T hT) (Q : HamiltonBlowup M)
    (hsel : hamiltonBlowupPointSelection P Q) :
    letI : CompactSpace M := hM.1
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 ≤ C ∧ ∀ i : ℕ,
      let g := (hamiltonRescaledSolution P Q hsel i).base.metric 0
      ((∫ x, (metricScalarAt g x - averageScalar g) ^ 2 ∂riemannianVolumeMeasure I M g) /
        volume g) ≤ 24 * C * (hamiltonBlowupScale P Q i) ^ (-δ) := by
  let : CompactSpace M := hM.1
  let : I.Boundaryless := hM.2.2.1
  let : ConnectedSpace M := hM.2.1
  have hscalar := hamilton_scalar_positive hT hM g₀ hpos P hD
  have hp := hamilton_pinching_implies_pinch_estimate hT hM g₀ hpos P hD
  obtain ⟨δ, C, hδ, hδ₁, hC, hbound⟩ :=
    hamilton_rescaled_tracefree_ricci_norm_sq_at_zero_bound P Q hsel hscalar hp
  have hnonneg := hamilton_rescaled_ricci_nonnegative hT hM g₀ hpos P hD Q hsel
  refine ⟨δ, C, hδ, hδ₁, hC, ?_⟩
  intro i
  let S := hamiltonRescaledSolution P Q hsel i
  let g := S.base.metric 0
  let μ := riemannianVolumeMeasure I M g
  let r := hamiltonBlowupScale P Q i
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hB (x : M) : normSq0S g x 2 (field g x) ≤ C * r ^ (-δ) := by
    rw [field_apply]
    change normSq0S g x 2 (metricRicci g x - (metricScalarAt g x / 3) • metricTensor0S g x) ≤ _
    rw [normSq_traceFreeRicci_three hM.2.2.2]
    exact hbound i x
  have hRic (x : M) (v : TangentSpace I x) : 0 ≤ metricRicciAt g x (vec2 v v) := by
    have hrs : 0 ≤ r * Q.time i := mul_nonneg (hsel.1 i).le (hsel.2.1 i).le
    have hg : g = scaleMetric r (hsel.1 i) (P.S.base.metric (Q.time i)) := by
      simp only [g, S, r, hamiltonRescaledSolution, parabolicSolution_metric, parabolicTime_zero]
    rw [hg, metricRicciAt_scaleMetric]
    have hy := hnonneg i 0 x v (neg_nonpos.mpr hrs) le_rfl
    simpa only [hamiltonRescaledTime, zero_div, add_zero, SolutionOn.ricciAt,
      SolutionFamily.ricciAt] using hy
  have hA := AlmostSchur.scalar_variance_le_twenty_four g hM.2.2.2 hRic
  have hbI : Integrable (fun x => normSq0S g x 2 (field g x)) μ :=
    (inner0S_contMDiff g (field g) (field g)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hI := integral_mono hbI (integrable_const (C * r ^ (-δ))) hB
  rw [integral_const, smul_eq_mul] at hI
  have hv := volume_pos g
  apply (div_le_iff₀ hv).mpr
  change (∫ x, (metricScalarAt g x - averageScalar g) ^ 2 ∂μ) ≤ 24 * C * r ^ (-δ) * volume g
  change (∫ x, normSq0S g x 2 (field g x) ∂μ) ≤ volume g * (C * r ^ (-δ)) at hI
  exact hA.trans (by linarith only [hI])
-- End of record_scalar_variance_rate

end DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

end
end
