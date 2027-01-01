/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorConnectionRegularization
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The bounded vector connection evolution and its physical dissipation

The exponential of the actual bounded Yosida operator produces a contraction
evolution. Its exact dissipation retains the native covariant-gradient energy.
-/

noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

/-- The actual native H¹ lift of the true-L² regularization. -/
def vectorConnectionRegularizationLift (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) : TensorL2 1 0 g →L[ℝ] TensorH1Compl g 1 0 :=
  r • vectorConnectionResolventH1 g r hr

/-- The produced bounded evolution is the exponential of the same actual Yosida operator. -/
def vectorConnectionBoundedEvolution (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (t : ℝ) : TensorL2 1 0 g →L[ℝ] TensorL2 1 0 g :=
  NormedSpace.exp (t • (-vectorConnectionYosida g r hr))

/-- Physical covariant energy plus the actual regularization defect. -/
def vectorConnectionDissipation (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (f : TensorL2 1 0 g) : ℝ :=
  ‖tensorCovGradL2Compl g 1 0 (vectorConnectionRegularizationLift g r hr f)‖ ^ 2 +
    r * ‖f-vectorConnectionRegularization g r hr f‖ ^ 2

/-- The native lift has exactly the produced true-L² regularization as its inclusion. -/
theorem vectorConnectionRegularizationLift_inclusion (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (f : TensorL2 1 0 g) :
    TensorH1ComplToTensorL2 g 1 0 (vectorConnectionRegularizationLift g r hr f) =
      vectorConnectionRegularization g r hr f :=
  map_smul (TensorH1ComplToTensorL2 g 1 0) r _

/-- The actual bounded quadratic form is exactly the physical covariant dissipation. -/
theorem vectorConnectionDissipation_eq_inner (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (f : TensorL2 1 0 g) :
    vectorConnectionDissipation g r hr f = ⟪vectorConnectionYosida g r hr f,f⟫_ℝ := by
  obtain ⟨a,ha,hb⟩ := (vectorWeakConnectionLaplacian_graph g _ _).mp
    (vectorConnectionRegularization_graph g r hr f)
  have he : a = vectorConnectionRegularizationLift g r hr f :=
    vectorH1ToTensorL2_injective g
      (ha.trans (vectorConnectionRegularizationLift_inclusion g r hr f).symm)
  subst a
  have hh := hb (vectorConnectionRegularizationLift g r hr f)
  rw [real_inner_self_eq_norm_sq, vectorConnectionRegularizationLift_inclusion] at hh
  have hd : ⟪vectorConnectionYosida g r hr f,f⟫_ℝ -
      ⟪vectorConnectionYosida g r hr f,vectorConnectionRegularization g r hr f⟫_ℝ =
      r * ‖f-vectorConnectionRegularization g r hr f‖ ^ 2 := by
    rw [← inner_sub_right]
    change ⟪r • (f-vectorConnectionRegularization g r hr f),
      f-vectorConnectionRegularization g r hr f⟫_ℝ = _
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
  unfold vectorConnectionDissipation
  linarith

/-- The physical dissipation is nonnegative for every actual vector L² input. -/
theorem vectorConnectionDissipation_nonneg (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (f : TensorL2 1 0 g) :
    0 ≤ vectorConnectionDissipation g r hr f := by
  rw [vectorConnectionDissipation_eq_inner]
  exact vectorConnectionYosida_nonneg g r hr f

/-- The bounded evolution starts at the actual identity map. -/
theorem vectorConnectionBoundedEvolution_zero (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) :
    vectorConnectionBoundedEvolution g r hr 0 = ContinuousLinearMap.id ℝ (TensorL2 1 0 g) := by
  simp only [vectorConnectionBoundedEvolution, zero_smul, NormedSpace.exp_zero]
  rfl

/-- The produced bounded evolution satisfies the same-operator semigroup law for all real times. -/
theorem vectorConnectionBoundedEvolution_add (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (s t : ℝ) :
    vectorConnectionBoundedEvolution g r hr (s+t) =
      (vectorConnectionBoundedEvolution g r hr s).comp
        (vectorConnectionBoundedEvolution g r hr t) := by
  let : NormedAlgebra ℚ (TensorL2 1 0 g →L[ℝ] TensorL2 1 0 g) :=
    .restrictScalars ℚ ℝ _
  unfold vectorConnectionBoundedEvolution
  rw [add_smul, NormedSpace.exp_add_of_commute
    (((Commute.refl (-vectorConnectionYosida g r hr)).smul_left s).smul_right t)]
  rfl

/-- The actual bounded generator commutes with its produced evolution. -/
theorem vectorConnectionBoundedEvolution_commute (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (f : TensorL2 1 0 g) (t : ℝ) :
    vectorConnectionYosida g r hr (vectorConnectionBoundedEvolution g r hr t f) =
      vectorConnectionBoundedEvolution g r hr t (vectorConnectionYosida g r hr f) := by
  have h := (((Commute.refl (vectorConnectionYosida g r hr)).neg_right).smul_right t).exp_right
  exact congrArg (fun F : TensorL2 1 0 g →L[ℝ] TensorL2 1 0 g => F f) h.eq

/-- The strong derivative is the negative actual bounded generator, with no supplied trajectory. -/
theorem vectorConnectionBoundedEvolution_hasDerivAt (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (f : TensorL2 1 0 g) (t : ℝ) :
    HasDerivAt (fun s => vectorConnectionBoundedEvolution g r hr s f)
      (-vectorConnectionYosida g r hr (vectorConnectionBoundedEvolution g r hr t f)) t := by
  have hd := (hasDerivAt_exp_smul_const' (-vectorConnectionYosida g r hr) t).clm_apply
    (hasDerivAt_const t f)
  simpa only [map_zero, add_zero, mul_apply_eq_comp, neg_apply,
    vectorConnectionBoundedEvolution] using hd

/-- Every produced true-L² trajectory is strongly continuous at every real time. -/
theorem vectorConnectionBoundedEvolution_continuous (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (f : TensorL2 1 0 g) :
    Continuous (fun t => vectorConnectionBoundedEvolution g r hr t f) :=
  continuous_iff_continuousAt.mpr fun t =>
    (vectorConnectionBoundedEvolution_hasDerivAt g r hr f t).continuousAt

/-- Pairing with any actual vector L² test gives the exact weak time derivative. -/
theorem vectorConnectionBoundedEvolution_pairing_hasDerivAt (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (f h : TensorL2 1 0 g) (t : ℝ) :
    HasDerivAt (fun s => ⟪vectorConnectionBoundedEvolution g r hr s f,h⟫_ℝ)
      (-⟪vectorConnectionYosida g r hr (vectorConnectionBoundedEvolution g r hr t f),h⟫_ℝ) t := by
  simpa only [inner_zero_right, zero_add, inner_neg_left] using
    (vectorConnectionBoundedEvolution_hasDerivAt g r hr f t).inner ℝ (hasDerivAt_const t h)

/-- The true-L² norm has the exact physical dissipation derivative with coefficient two. -/
theorem vectorConnectionBoundedEvolution_norm_sq_hasDerivAt (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (f : TensorL2 1 0 g) (t : ℝ) :
    HasDerivAt (fun s => ‖vectorConnectionBoundedEvolution g r hr s f‖ ^ 2)
      (-2 * vectorConnectionDissipation g r hr
        (vectorConnectionBoundedEvolution g r hr t f)) t := by
  have hd := (vectorConnectionBoundedEvolution_hasDerivAt g r hr f t).norm_sq
  rw [inner_neg_right, real_inner_comm, ← vectorConnectionDissipation_eq_inner] at hd
  convert hd using 1; ring

/-- Physical dissipation along a produced trajectory is integrable on finite intervals. -/
theorem vectorConnectionBoundedEvolution_intervalIntegrable (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (f : TensorL2 1 0 g) (T : ℝ) :
    IntervalIntegrable (fun t => vectorConnectionDissipation g r hr
      (vectorConnectionBoundedEvolution g r hr t f)) volume 0 T := by
  have hc := vectorConnectionBoundedEvolution_continuous g r hr f
  have hd : Continuous (fun t => vectorConnectionDissipation g r hr
      (vectorConnectionBoundedEvolution g r hr t f)) := by
    simp only [vectorConnectionDissipation_eq_inner]
    exact ((vectorConnectionYosida g r hr).continuous.comp hc).inner hc
  exact hd.intervalIntegrable _ _

/-- The finite-time mass and integrated physical dissipation satisfy an exact equality. -/
theorem vectorConnectionBoundedEvolution_energy (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (f : TensorL2 1 0 g) (T : ℝ) :
    ‖vectorConnectionBoundedEvolution g r hr T f‖ ^ 2 +
      2 * (∫ t in (0 : ℝ)..T, vectorConnectionDissipation g r hr
        (vectorConnectionBoundedEvolution g r hr t f)) = ‖f‖ ^ 2 := by
  have hi := vectorConnectionBoundedEvolution_intervalIntegrable g r hr f T
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => vectorConnectionBoundedEvolution_norm_sq_hasDerivAt g r hr f t)
    (hi.const_mul (-2))
  rw [intervalIntegral.integral_const_mul, vectorConnectionBoundedEvolution_zero,
    ContinuousLinearMap.id_apply] at he
  linarith

/-- Nonnegative time gives a contraction, derived from the actual physical energy equality. -/
theorem vectorConnectionBoundedEvolution_contract (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (t : ℝ) (ht : 0 ≤ t) (f : TensorL2 1 0 g) :
    ‖vectorConnectionBoundedEvolution g r hr t f‖ ≤ ‖f‖ := by
  have he := vectorConnectionBoundedEvolution_energy g r hr f t
  have hn := intervalIntegral.integral_nonneg_of_forall (μ := volume) ht
    (fun s => vectorConnectionDissipation_nonneg g r hr
      (vectorConnectionBoundedEvolution g r hr s f))
  nlinarith [norm_nonneg f, norm_nonneg (vectorConnectionBoundedEvolution g r hr t f)]

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
