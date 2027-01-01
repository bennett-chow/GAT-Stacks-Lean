/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarGlobalGradientEnergy
import RicciFlow.Analysis.Integration.L2.ScalarLift
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Smooth bounded-derivative composition on native scalar H¹

Smooth scalar composition fixing zero preserves the native compact-core H¹
completion and satisfies the actual metric gradient chain rule.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Integral.Measure

private lemma raw_norm_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private lemma eLpNorm_tendsto_of_integral_sq
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : ℕ → X → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ)
    (hlim : Tendsto (fun n => ∫ x, f n x ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 0) := by
  have hnorm : Tendsto (fun n => ‖(hf n).toLp (f n)‖) atTop (𝓝 0) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp hlim
    simpa only [Function.comp_def, ← raw_norm_sq (hf _), Real.sqrt_sq_eq_abs,
      abs_norm, Real.sqrt_zero] using h
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hnorm
  simpa only [Function.comp_def, Lp.norm_toLp,
    ENNReal.ofReal_toReal (hf _).eLpNorm_ne_top, ENNReal.ofReal_zero] using h

private lemma bounded_mul_memLp
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {c N : X → ℝ}
    (hc : AEStronglyMeasurable c μ) (hN : MemLp N 2 μ) (hNpos : ∀ x, 0 ≤ N x)
    (K : ℝ≥0) (hK : ∀ x, |c x| ≤ (K : ℝ)) :
    MemLp (fun x => c x * N x) 2 μ := by
  apply (hN.const_mul (K : ℝ)).mono' (hc.mul hN.aestronglyMeasurable)
  filter_upwards with x
  rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul, abs_of_nonneg (hNpos x)]
  exact mul_le_mul_of_nonneg_right (hK x) (hNpos x)

private lemma weighted_defect_memLp
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {v u N : X → ℝ}
    (hv : AEStronglyMeasurable v μ) (hu : AEStronglyMeasurable u μ)
    (hN : MemLp N 2 μ) (hNpos : ∀ x, 0 ≤ N x)
    (φ : ℝ → ℝ) (hφ : Continuous φ) (K : ℝ≥0) (hK : ∀ t, |φ t| ≤ (K : ℝ)) :
    MemLp (fun x => |φ (v x) - φ (u x)| * N x) 2 μ := by
  have hc : AEStronglyMeasurable (fun x => |φ (v x) - φ (u x)|) μ := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using
      ((hφ.comp_aestronglyMeasurable hv).sub (hφ.comp_aestronglyMeasurable hu)).norm
  apply bounded_mul_memLp hc hN hNpos (2 * K)
  intro x
  simp only [abs_abs, NNReal.coe_mul, NNReal.coe_ofNat]
  calc
    |φ (v x) - φ (u x)| ≤ |φ (v x)| + |φ (u x)| := abs_sub _ _
    _ ≤ (K : ℝ) + K := add_le_add (hK _) (hK _)
    _ = 2 * (K : ℝ) := by ring

private lemma bounded_continuous_weighted_tendsto_ae
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {v : ℕ → X → ℝ} {u N : X → ℝ}
    (hv : ∀ n, AEStronglyMeasurable (v n) μ) (hu : AEStronglyMeasurable u μ)
    (hN : MemLp N 2 μ) (hNpos : ∀ x, 0 ≤ N x)
    (φ : ℝ → ℝ) (hφ : Continuous φ) (K : ℝ≥0) (hK : ∀ t, |φ t| ≤ (K : ℝ))
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => v n x) atTop (𝓝 (u x))) :
    Tendsto (fun n => eLpNorm (fun x => |φ (v n x) - φ (u x)| * N x) 2 μ)
      atTop (𝓝 0) := by
  let D : ℕ → X → ℝ := fun n x => |φ (v n x) - φ (u x)| * N x
  have hm n : MemLp (D n) 2 μ :=
    weighted_defect_memLp (hv n) hu hN hNpos φ hφ K hK
  apply eLpNorm_tendsto_of_integral_sq hm
  have hbound : ∀ n, ∀ᵐ x ∂μ, ‖D n x ^ 2‖ ≤ (2 * (K : ℝ)) ^ 2 * N x ^ 2 := by
    intro n
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_pow]
    have hd : |φ (v n x) - φ (u x)| ≤ 2 * (K : ℝ) :=
      (abs_sub _ _).trans (by linarith [hK (v n x), hK (u x)])
    apply (sq_le_sq₀ (mul_nonneg (abs_nonneg _) (hNpos x))
      (mul_nonneg (by positivity) (hNpos x))).mpr
    exact mul_le_mul_of_nonneg_right hd (hNpos x)
  have hpoint : ∀ᵐ x ∂μ, Tendsto (fun n => D n x ^ 2) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hlim] with x hx
    have hh := (((hφ.continuousAt.tendsto.comp hx).sub
      (tendsto_const_nhds (x := φ (u x)))).abs.mul_const (N x)).pow 2
    simpa only [D, Function.comp_def, sub_self, abs_zero, zero_mul,
      zero_pow (by decide : 2 ≠ 0)] using hh
  have h := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n x => D n x ^ 2) (f := fun _ => (0 : ℝ))
    (fun x => (2 * (K : ℝ)) ^ 2 * N x ^ 2)
    (fun n => (hm n).aestronglyMeasurable.pow 2)
    (hN.integrable_sq.const_mul ((2 * (K : ℝ)) ^ 2)) hbound hpoint
  simpa only [integral_zero] using h

private lemma bounded_continuous_weighted_tendsto
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {v : ℕ → X → ℝ} {u N : X → ℝ}
    (hv : ∀ n, AEStronglyMeasurable (v n) μ) (hu : AEStronglyMeasurable u μ)
    (hN : MemLp N 2 μ) (hNpos : ∀ x, 0 ≤ N x)
    (φ : ℝ → ℝ) (hφ : Continuous φ) (K : ℝ≥0) (hK : ∀ t, |φ t| ≤ (K : ℝ))
    (hlim : Tendsto (fun n => eLpNorm (fun x => v n x - u x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => |φ (v n x) - φ (u x)| * N x) 2 μ)
      atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro ns hns
  have hs : TendstoInMeasure μ (fun n => v (ns n)) atTop u :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) (hlim.comp hns)
  obtain ⟨ms, _, hms⟩ := hs.exists_seq_tendsto_ae
  exact ⟨ms, bounded_continuous_weighted_tendsto_ae
    (fun n => hv (ns (ms n))) hu hN hNpos φ hφ K hK hms⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
/-- Actual scalar integration uses the native Borel structure. -/
private local instance : MeasurableSpace M := borel M
/-- The selected measurable structure is Borel by definition. -/
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] [SigmaCompactSpace M] in
private lemma scalar_compact (g : SmoothRiemannianMetric I M) (S : SmoothCcTensorH1 g 0 0) :
    HasCompactSupport (TensorRSField.scalar0 S.toCcTensor.toSection) := by
  apply HasCompactSupport.of_support_subset_isCompact S.toCcTensor.hasCompactSupport
  intro x hx
  apply subset_tsupport S.toCcTensor.toFun
  rw [Function.mem_support] at hx ⊢
  intro hzero
  apply hx
  unfold TensorRSField.scalar0 TensorRSField.rs0 Tensor0SField.toScalarField
  change (S.toCcTensor.toFun x)
    (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) (1 : ℝ)) Fin.elim0 = 0
  rw [hzero]
  rfl

/-- Compose the scalar component of an actual compact smooth rank-zero core.
The condition F(0)=0 retains compact support. -/
def SmoothCcTensorH1.compScalar (g : SmoothRiemannianMetric I M) (F : ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) (hF0 : F 0 = 0) (S : SmoothCcTensorH1 g 0 0) :
    SmoothCcTensorH1 g 0 0 :=
  ⟨SmoothCcTensor.ofScalar g (fun x => F (TensorRSField.scalar0 S.toCcTensor.toSection x))
    (hF.comp_contMDiff (TensorRSField.scalar0_smooth _))
    ((scalar_compact g S).comp_left hF0)⟩

omit [I.Boundaryless] [SigmaCompactSpace M] in
/-- The compact core composition has the exact supplied scalar representative. -/
@[simp] theorem SmoothCcTensorH1.scalar0_compScalar (g : SmoothRiemannianMetric I M)
    (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (hF0 : F 0 = 0) (S : SmoothCcTensorH1 g 0 0) :
    TensorRSField.scalar0 (S.compScalar g F hF hF0).toCcTensor.toSection =
      fun x => F (TensorRSField.scalar0 S.toCcTensor.toSection x) :=
  SmoothCcTensor.scalar0_ofScalar g _
    (hF.comp_contMDiff (TensorRSField.scalar0_smooth _))
    ((scalar_compact g S).comp_left hF0)

omit [I.Boundaryless] [SigmaCompactSpace M] in
private lemma compScalar_support (g : SmoothRiemannianMetric I M)
    (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (hF0 : F 0 = 0) (S : SmoothCcTensorH1 g 0 0) :
    tsupport (S.compScalar g F hF hF0).toCcTensor.toFun ⊆ tsupport S.toCcTensor.toFun := by
  change tsupport (SmoothCcTensor.ofScalar g
    (fun x => F (TensorRSField.scalar0 S.toCcTensor.toSection x))
    (hF.comp_contMDiff (TensorRSField.scalar0_smooth _))
    ((scalar_compact g S).comp_left hF0)).toFun ⊆ _
  rw [SmoothCcTensor.tsupport_ofScalar]
  apply closure_mono
  intro x hx
  rw [Function.mem_support] at hx ⊢
  intro hz
  apply hx
  have hs : TensorRSField.scalar0 S.toCcTensor.toSection x = 0 := by
    unfold TensorRSField.scalar0 TensorRSField.rs0 Tensor0SField.toScalarField
    change (S.toCcTensor.toFun x)
      (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) (1 : ℝ)) Fin.elim0 = 0
    rw [hz]
    rfl
  rw [hs, hF0]

private lemma weighted_error_memLp (g : SmoothRiemannianMetric I M)
    (a b : TensorH1Compl g 0 0) (c : M → ℝ)
    (hc : AEStronglyMeasurable c (riemannianVolumeMeasure I M g))
    (K : ℝ≥0) (hK : ∀ x, |c x| ≤ (K : ℝ)) :
    MemLp (fun x => Real.sqrt (g.inner x
      (scalarGlobalGradient g a x - c x • scalarGlobalGradient g b x)
      (scalarGlobalGradient g a x - c x • scalarGlobalGradient g b x)))
      2 (riemannianVolumeMeasure I M g) := by
  have ha := scalarGlobalGradient_energy g a
  have hb := scalarGlobalGradient_energy g b
  have hab := scalarGlobalGradient_pairing g a b
  have hq : AEStronglyMeasurable (fun x => g.inner x
      (scalarGlobalGradient g a x - c x • scalarGlobalGradient g b x)
      (scalarGlobalGradient g a x - c x • scalarGlobalGradient g b x))
      (riemannianVolumeMeasure I M g) := by
    refine ((ha.1.aestronglyMeasurable.add ((hc.pow 2).mul hb.1.aestronglyMeasurable)).sub
      ((hc.mul hab.1.aestronglyMeasurable).const_mul 2)).congr
      (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, map_sub, sub_apply,
      map_smul, smul_apply, smul_eq_mul]
    rw [g.symm x (scalarGlobalGradient g b x) (scalarGlobalGradient g a x)]
    ring
  apply (ha.2.1.add (hb.2.1.const_mul (K : ℝ))).mono'
    (Real.continuous_sqrt.comp_aestronglyMeasurable hq)
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have h := sqrt_inner_add_le g x (scalarGlobalGradient g a x)
    ((-c x) • scalarGlobalGradient g b x)
  rw [sqrt_inner_smul] at h
  simp only [abs_neg] at h
  have he : scalarGlobalGradient g a x - c x • scalarGlobalGradient g b x =
      scalarGlobalGradient g a x + (-c x) • scalarGlobalGradient g b x := by module
  rw [he]
  simpa only [Pi.add_apply] using
    h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hK x) (Real.sqrt_nonneg _)))

private lemma derivative_lipschitz (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (K : ℝ≥0) (hK : ∀ t, |deriv F t| ≤ (K : ℝ)) : LipschitzWith K F := by
  apply lipschitzWith_of_nnnorm_deriv_le (hF.differentiable (by simp))
  intro t
  change ‖deriv F t‖ ≤ (K : ℝ)
  simpa only [Real.norm_eq_abs] using hK t

private lemma composed_memLp (g : SmoothRiemannianMetric I M)
    (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (hF0 : F 0 = 0)
    (K : ℝ≥0) (hK : ∀ t, |deriv F t| ≤ (K : ℝ)) (a : TensorH1Compl g 0 0) :
    MemLp (fun x => F (scalarH1ToL2 g a x)) 2 (riemannianVolumeMeasure I M g) := by
  apply (((Lp.memLp (scalarH1ToL2 g a)).norm).const_mul (K : ℝ)).mono'
    (hF.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (scalarH1ToL2 g a)))
  filter_upwards with x
  have h := (derivative_lipschitz F hF K hK).dist_le_mul (scalarH1ToL2 g a x) 0
  simpa only [Real.dist_eq, hF0, sub_zero, Real.norm_eq_abs] using h

private lemma compCore_sequence (g : SmoothRiemannianMetric I M)
    (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (hF0 : F 0 = 0)
    (K : ℝ≥0) (hK : ∀ t, |deriv F t| ≤ (K : ℝ)) (a : TensorH1Compl g 0 0)
    (S : ℕ → SmoothCcTensorH1 g 0 0)
    (hS : Tendsto (fun n => smoothToTensorH1Compl g 0 0 (S n)) atTop (𝓝 a)) :
    let μ := riemannianVolumeMeasure I M g
    let u : M → ℝ := scalarH1ToL2 g a
    let W := fun x => deriv F (u x) • scalarGlobalGradient g a x
    let C := fun n => (S n).compScalar g F hF hF0
    let err := fun n x => Real.sqrt (g.inner x
      (gradFun g (fun y => F (TensorRSField.scalar0 (S n).toCcTensor.toSection y)) x - W x)
      (gradFun g (fun y => F (TensorRSField.scalar0 (S n).toCcTensor.toSection y)) x - W x))
    (∀ n, MemLp (err n) 2 μ) ∧
    Tendsto (fun n => eLpNorm (err n) 2 μ) atTop (𝓝 0) ∧
    Tendsto (fun n => scalarH1ToL2 g (smoothToTensorH1Compl g 0 0 (C n))) atTop
      (𝓝 ((composed_memLp g F hF hF0 K hK a).toLp (fun x => F (u x)))) := by
  let μ := riemannianVolumeMeasure I M g
  let u : M → ℝ := scalarH1ToL2 g a
  let v := fun n => TensorRSField.scalar0 (S n).toCcTensor.toSection
  let C := fun n => (S n).compScalar g F hF hF0
  let N := fun x => Real.sqrt (g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g a x))
  let A := fun n x => Real.sqrt (g.inner x
    (gradFun g (v n) x - scalarGlobalGradient g a x)
    (gradFun g (v n) x - scalarGlobalGradient g a x))
  let B := fun n x => |deriv F (v n x) - deriv F (u x)| * N x
  let D := fun n x => Real.sqrt (g.inner x
    (gradFun g (fun y => F (v n y)) x - deriv F (u x) • scalarGlobalGradient g a x)
    (gradFun g (fun y => F (v n y)) x - deriv F (u x) • scalarGlobalGradient g a x))
  have hv n : ContMDiff I 𝓘(ℝ) ∞ (v n) := TensorRSField.scalar0_smooth _
  have hseq := scalarGlobalGradient_core_tendsto g a S hS
  have hφ : Continuous (deriv F) := hF.continuous_deriv (by simp)
  have hcu : AEStronglyMeasurable (fun x => deriv F (u x)) μ :=
    hφ.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (scalarH1ToL2 g a))
  have hDm n : MemLp (D n) 2 μ := by
    have h := weighted_error_memLp g (smoothToTensorH1Compl g 0 0 (C n)) a
      (fun x => deriv F (u x)) hcu K (fun x => hK (u x))
    apply h.ae_eq
    filter_upwards [scalarGlobalGradient_apply_core g (C n)] with x hx
    dsimp only [D]
    rw [hx, SmoothCcTensorH1.scalar0_compScalar]
  have hdefect : Tendsto (fun n => eLpNorm (B n) 2 μ) atTop (𝓝 0) :=
    bounded_continuous_weighted_tendsto (fun n => (hv n).continuous.aestronglyMeasurable)
      (Lp.aestronglyMeasurable (scalarH1ToL2 g a)) (scalarGlobalGradient_energy g a).2.1
      (fun x => Real.sqrt_nonneg _) (deriv F) hφ K hK hseq.2.2.2
  have hbound n : eLpNorm (D n) 2 μ ≤
      ‖(K : ℝ)‖ₑ * eLpNorm (A n) 2 μ + eLpNorm (B n) 2 μ := by
    rw [← eLpNorm_const_smul]
    apply le_trans (b := eLpNorm ((K : ℝ) • A n + B n) 2 μ) _ (eLpNorm_add_le (by norm_num))
    apply eLpNorm_mono_ae_real (hDm n).aestronglyMeasurable
    filter_upwards with x
    simp only [Real.norm_eq_abs, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    have hchain : gradFun g (fun y => F (v n y)) x = deriv F (v n x) • gradFun g (v n) x :=
      gradFun_comp g ((hF.differentiable (by simp)) _) ((hv n).mdifferentiableAt (by simp))
    have heq : gradFun g (fun y => F (v n y)) x -
        deriv F (u x) • scalarGlobalGradient g a x =
        deriv F (v n x) • (gradFun g (v n) x - scalarGlobalGradient g a x) +
        (deriv F (v n x) - deriv F (u x)) • scalarGlobalGradient g a x := by
      rw [hchain]
      module
    dsimp only [D, A, B, N]
    rw [heq]
    have ht := sqrt_inner_add_le g x
      (deriv F (v n x) • (gradFun g (v n) x - scalarGlobalGradient g a x))
      ((deriv F (v n x) - deriv F (u x)) • scalarGlobalGradient g a x)
    rw [sqrt_inner_smul, sqrt_inner_smul] at ht
    exact ht.trans (add_le_add (mul_le_mul_of_nonneg_right (hK _) (Real.sqrt_nonneg _)) le_rfl)
  have hmetric : Tendsto (fun n => eLpNorm (D n) 2 μ) atTop (𝓝 0) := by
    have hzero := (ENNReal.Tendsto.const_mul hseq.2.2.1
      (a := ‖(K : ℝ)‖ₑ) (Or.inr (by simp))).add hdefect
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero, zero_add] using hzero) (fun _ => zero_le) hbound
  refine ⟨hDm, hmetric, ?_⟩
  let U := (composed_memLp g F hF hF0 K hK a).toLp (fun x => F (u x))
  have hscalar : Tendsto (fun n => eLpNorm (fun x => F (v n x) - F (u x)) 2 μ)
      atTop (𝓝 0) := by
    have hle n : eLpNorm (fun x => F (v n x) - F (u x)) 2 μ ≤
        ‖(K : ℝ)‖ₑ * eLpNorm (fun x => v n x - u x) 2 μ := by
      rw [← eLpNorm_const_smul]
      apply eLpNorm_mono_ae
        (((hF.comp_contMDiff (hv n)).continuous.aestronglyMeasurable).sub
          (composed_memLp g F hF hF0 K hK a).aestronglyMeasurable)
      filter_upwards with x
      have h := (derivative_lipschitz F hF K hK).dist_le_mul (v n x) (u x)
      simpa only [Real.dist_eq, Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul,
        abs_mul, abs_of_nonneg K.coe_nonneg, Pi.sub_apply, Function.comp_def] using h
    have hzero := ENNReal.Tendsto.const_mul hseq.2.2.2
      (a := ‖(K : ℝ)‖ₑ) (Or.inr (by simp))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using hzero) (fun _ => zero_le) hle
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
  apply hscalar.congr'
  apply Eventually.of_forall
  intro n
  apply eLpNorm_congr_ae
  have hc : (scalarH1ToL2 g (smoothToTensorH1Compl g 0 0 (C n)) : M → ℝ) =ᵐ[μ]
      (fun x => F (v n x)) := by
    rw [scalarH1ToL2_smoothToTensorH1Compl]
    simpa only [C, SmoothCcTensorH1.scalar0_compScalar] using
      (SmoothCcTensor.memLp_scalar0 g (C n).toCcTensor 2).coeFn_toLp
  exact (hc.sub (composed_memLp g F hF hF0 K hK a).coeFn_toLp).symm

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma metric_sub_triangle (g : SmoothRiemannianMetric I M)
    (x : M) (V W Z : TangentSpace I x) :
    Real.sqrt (g.inner x (V - W) (V - W)) ≤
      Real.sqrt (g.inner x (V - Z) (V - Z)) + Real.sqrt (g.inner x (W - Z) (W - Z)) := by
  have h := sqrt_inner_add_le g x (V - Z) (-(W - Z))
  have heq : (V - Z) + -(W - Z) = V - W := by abel
  rw [heq] at h
  simpa only [map_neg, neg_apply, neg_neg] using h

private lemma core_sequence_cauchy (g : SmoothRiemannianMetric I M)
    (S : ℕ → SmoothCcTensorH1 g 0 0)
    (U : Lp ℝ 2 (riemannianVolumeMeasure I M g)) (W : ∀ x : M, TangentSpace I x)
    (hm : ∀ n, MemLp (fun x => Real.sqrt (g.inner x
      (gradFun g (TensorRSField.scalar0 (S n).toCcTensor.toSection) x - W x)
      (gradFun g (TensorRSField.scalar0 (S n).toCcTensor.toSection) x - W x)))
      2 (riemannianVolumeMeasure I M g))
    (hu : Tendsto (fun n => scalarH1ToL2 g (smoothToTensorH1Compl g 0 0 (S n)))
      atTop (𝓝 U))
    (hmetric : Tendsto (fun n => eLpNorm (fun x => Real.sqrt (g.inner x
      (gradFun g (TensorRSField.scalar0 (S n).toCcTensor.toSection) x - W x)
      (gradFun g (TensorRSField.scalar0 (S n).toCcTensor.toSection) x - W x)))
      2 (riemannianVolumeMeasure I M g)) atTop (𝓝 0)) :
    CauchySeq (fun n => smoothToTensorH1Compl g 0 0 (S n)) := by
  let μ := riemannianVolumeMeasure I M g
  let A := fun n => smoothToTensorH1Compl g 0 0 (S n)
  let D := fun n x => Real.sqrt (g.inner x
    (gradFun g (TensorRSField.scalar0 (S n).toCcTensor.toSection) x - W x)
    (gradFun g (TensorRSField.scalar0 (S n).toCcTensor.toSection) x - W x))
  let s := fun n => ‖scalarH1ToL2 g (A n) - U‖
  let e := fun n => (eLpNorm (D n) 2 μ).toReal
  have hs : Tendsto s atTop (𝓝 0) := by
    simpa only [s, sub_self, norm_zero] using (hu.sub (tendsto_const_nhds (x := U))).norm
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [e, D, μ, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp hmetric
  have hbound n m : ‖A n - A m‖ ≤ s n + s m + e n + e m := by
    let Q := fun x => Real.sqrt (g.inner x
      (scalarGlobalGradient g (A n) x - scalarGlobalGradient g (A m) x)
      (scalarGlobalGradient g (A n) x - scalarGlobalGradient g (A m) x))
    have hq : MemLp Q 2 μ := (scalarGlobalGradient_sub_energy g (A n) (A m)).2.1
    have henergy : ‖A n - A m‖ ^ 2 =
        ‖scalarH1ToL2 g (A n) - scalarH1ToL2 g (A m)‖ ^ 2 + ‖hq.toLp Q‖ ^ 2 := by
      have h := (scalarGlobalGradient_sub_energy g (A n) (A m)).2.2
      rw [map_sub] at h
      rw [raw_norm_sq hq]
      convert h using 1
      congr 1
      apply integral_congr_ae
      exact Eventually.of_forall fun x => Real.sq_sqrt (metric_inner_self_nonneg g x _)
    have hscalar : ‖scalarH1ToL2 g (A n) - scalarH1ToL2 g (A m)‖ ≤ s n + s m := by
      have hd : scalarH1ToL2 g (A n) - scalarH1ToL2 g (A m) =
          (scalarH1ToL2 g (A n) - U) - (scalarH1ToL2 g (A m) - U) := by abel
      rw [hd]
      exact norm_sub_le _ _
    have hgrad : ‖hq.toLp Q‖ ≤ e n + e m := by
      calc
        _ ≤ ‖((hm n).add (hm m)).toLp (D n + D m)‖ := by
          apply Lp.norm_le_norm_of_ae_le
          filter_upwards [hq.coeFn_toLp, ((hm n).add (hm m)).coeFn_toLp,
            scalarGlobalGradient_apply_core g (S n), scalarGlobalGradient_apply_core g (S m)]
            with x hx hy hn hm'
          rw [hx, hy, Real.norm_eq_abs, Real.norm_eq_abs]
          change |Q x| ≤ |D n x + D m x|
          rw [abs_of_nonneg (Real.sqrt_nonneg _),
            abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
          dsimp only [Q, A]
          rw [hn, hm']
          exact metric_sub_triangle g x _ _ (W x)
        _ = ‖(hm n).toLp (D n) + (hm m).toLp (D m)‖ := by rw [(hm n).toLp_add (hm m)]
        _ ≤ ‖(hm n).toLp (D n)‖ + ‖(hm m).toLp (D m)‖ := norm_add_le _ _
        _ = e n + e m := by rw [Lp.norm_toLp, Lp.norm_toLp]
    have hs0 : 0 ≤ s n + s m := add_nonneg (norm_nonneg _) (norm_nonneg _)
    have he0 : 0 ≤ e n + e m := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have hssq := (sq_le_sq₀ (norm_nonneg _) hs0).mpr hscalar
    have hesq := (sq_le_sq₀ (norm_nonneg _) he0).mpr hgrad
    apply (sq_le_sq₀ (norm_nonneg _) (by dsimp only [s, e]; positivity)).mp
    nlinarith [mul_nonneg hs0 he0]
  have hzero : Tendsto (fun n => s n + e n) atTop (𝓝 0) := by simpa using hs.add he
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hzero.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨N, ?_⟩
  intro n hn m hm'
  rw [dist_eq_norm]
  exact (hbound n m).trans_lt (by linarith [hN n hn, hN m hm'])

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [Module.Finite ℝ E] in
private lemma metric_length_sub_comm (g : SmoothRiemannianMetric I M)
    (x : M) (V W : TangentSpace I x) :
    Real.sqrt (g.inner x (V - W) (V - W)) = Real.sqrt (g.inner x (W - V) (W - V)) := by
  have he : V - W = -(W - V) := by abel
  simp only [he, map_neg, neg_apply, neg_neg]

private lemma chain_of_core_limit (g : SmoothRiemannianMetric I M)
    (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (K : ℝ≥0)
    (hK : ∀ t, |deriv F t| ≤ (K : ℝ)) (a b : TensorH1Compl g 0 0)
    (S : ℕ → SmoothCcTensorH1 g 0 0)
    (hS : Tendsto (fun n => smoothToTensorH1Compl g 0 0 (S n)) atTop (𝓝 b))
    (herr : Tendsto (fun n => eLpNorm (fun x => Real.sqrt (g.inner x
      (gradFun g (TensorRSField.scalar0 (S n).toCcTensor.toSection) x -
        deriv F (scalarH1ToL2 g a x) • scalarGlobalGradient g a x)
      (gradFun g (TensorRSField.scalar0 (S n).toCcTensor.toSection) x -
        deriv F (scalarH1ToL2 g a x) • scalarGlobalGradient g a x)))
      2 (riemannianVolumeMeasure I M g)) atTop (𝓝 0)) :
    (fun x => (scalarGlobalGradient g b x : E)) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => (deriv F (scalarH1ToL2 g a x) • scalarGlobalGradient g a x : E)) := by
  let μ := riemannianVolumeMeasure I M g
  let W := fun x => deriv F (scalarH1ToL2 g a x) • scalarGlobalGradient g a x
  let D := fun x => Real.sqrt (g.inner x (scalarGlobalGradient g b x - W x)
    (scalarGlobalGradient g b x - W x))
  have hm : MemLp D 2 μ := weighted_error_memLp g b a
    (fun x => deriv F (scalarH1ToL2 g a x))
    ((hF.continuous_deriv (by simp)).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (scalarH1ToL2 g a))) K (fun x => hK _)
  have hseq := scalarGlobalGradient_core_tendsto g b S hS
  let A := fun n x => Real.sqrt (g.inner x
    (gradFun g (TensorRSField.scalar0 (S n).toCcTensor.toSection) x - scalarGlobalGradient g b x)
    (gradFun g (TensorRSField.scalar0 (S n).toCcTensor.toSection) x - scalarGlobalGradient g b x))
  let B := fun n x => Real.sqrt (g.inner x
    (gradFun g (TensorRSField.scalar0 (S n).toCcTensor.toSection) x - W x)
    (gradFun g (TensorRSField.scalar0 (S n).toCcTensor.toSection) x - W x))
  have hb n : eLpNorm D 2 μ ≤ eLpNorm (A n) 2 μ + eLpNorm (B n) 2 μ := by
    apply le_trans (b := eLpNorm (A n + B n) 2 μ) _ (eLpNorm_add_le (by norm_num))
    apply eLpNorm_mono_ae_real hm.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    change D x ≤ A n x + B n x
    have h := metric_sub_triangle g x (scalarGlobalGradient g b x) (W x)
      (gradFun g (TensorRSField.scalar0 (S n).toCcTensor.toSection) x)
    rw [metric_length_sub_comm g x (scalarGlobalGradient g b x)
        (gradFun g (TensorRSField.scalar0 (S n).toCcTensor.toSection) x),
      metric_length_sub_comm g x (W x)
        (gradFun g (TensorRSField.scalar0 (S n).toCcTensor.toSection) x)] at h
    exact h
  have hz : Tendsto (fun _ : ℕ => eLpNorm D 2 μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_add] using hseq.2.2.1.add herr) (fun _ => zero_le) hb
  have he : eLpNorm D 2 μ = 0 := tendsto_nhds_unique tendsto_const_nhds hz
  filter_upwards [(eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp he] with x hx
  have hq : g.inner x (scalarGlobalGradient g b x - W x)
      (scalarGlobalGradient g b x - W x) = 0 := by
    have hn := metric_inner_self_nonneg g x (scalarGlobalGradient g b x - W x)
    change D x = 0 at hx
    have hs := Real.sq_sqrt hn
    change D x ^ 2 = _ at hs
    rw [hx, zero_pow (by decide : 2 ≠ 0)] at hs
    exact hs.symm
  have hv : scalarGlobalGradient g b x - W x = 0 := by
    by_contra hne
    exact (g.pos x _ hne).ne' hq
  exact sub_eq_zero.mp hv

private lemma exists_compCore_limit (g : SmoothRiemannianMetric I M)
    (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (hF0 : F 0 = 0)
    (K : ℝ≥0) (hK : ∀ t, |deriv F t| ≤ (K : ℝ)) (a : TensorH1Compl g 0 0)
    (S : ℕ → SmoothCcTensorH1 g 0 0)
    (hS : Tendsto (fun n => smoothToTensorH1Compl g 0 0 (S n)) atTop (𝓝 a)) :
    ∃ b : TensorH1Compl g 0 0,
    Tendsto (fun n => smoothToTensorH1Compl g 0 0 ((S n).compScalar g F hF hF0)) atTop (𝓝 b) ∧
    scalarH1ToL2 g b = (composed_memLp g F hF hF0 K hK a).toLp
      (fun x => F (scalarH1ToL2 g a x)) ∧
    (fun x => (scalarGlobalGradient g b x : E)) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => (deriv F (scalarH1ToL2 g a x) • scalarGlobalGradient g a x : E)) := by
  let C := fun n => (S n).compScalar g F hF hF0
  have h := compCore_sequence g F hF hF0 K hK a S hS
  have hC := core_sequence_cauchy g C
    ((composed_memLp g F hF hF0 K hK a).toLp (fun x => F (scalarH1ToL2 g a x)))
    (fun x => deriv F (scalarH1ToL2 g a x) • scalarGlobalGradient g a x)
    (by simpa only [C, SmoothCcTensorH1.scalar0_compScalar] using h.1) h.2.2
    (by simpa only [C, SmoothCcTensorH1.scalar0_compScalar] using h.2.1)
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨b, hb, ?_, ?_⟩
  · exact tendsto_nhds_unique ((scalarH1ToL2 g).continuous.continuousAt.tendsto.comp hb) h.2.2
  · apply chain_of_core_limit g F hF K hK a b C hb
    simpa only [C, SmoothCcTensorH1.scalar0_compScalar] using h.2.1


private lemma comp_energy (g : SmoothRiemannianMetric I M)
    (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (hF0 : F 0 = 0)
    (K : ℝ≥0) (hK : ∀ t, |deriv F t| ≤ (K : ℝ)) (a b : TensorH1Compl g 0 0)
    (hclass : scalarH1ToL2 g b = (composed_memLp g F hF hF0 K hK a).toLp
      (fun x => F (scalarH1ToL2 g a x)))
    (hchain : (fun x => (scalarGlobalGradient g b x : E)) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => (deriv F (scalarH1ToL2 g a x) • scalarGlobalGradient g a x : E))) :
    let μ := riemannianVolumeMeasure I M g
    let u := scalarH1ToL2 g a
    let G := scalarGlobalGradient g a
    let W := fun x => deriv F (u x) • G x
    Integrable (fun x => g.inner x (W x) (W x)) μ ∧
    (∫ x, g.inner x (scalarGlobalGradient g b x) (scalarGlobalGradient g b x) ∂μ) =
      ∫ x, (deriv F (u x)) ^ 2 * g.inner x (G x) (G x) ∂μ ∧
    ‖b‖ ^ 2 = ‖(composed_memLp g F hF hF0 K hK a).toLp (fun x => F (u x))‖ ^ 2 +
      ∫ x, (deriv F (u x)) ^ 2 * g.inner x (G x) (G x) ∂μ ∧
    ‖b‖ ^ 2 ≤ (K : ℝ) ^ 2 * ‖a‖ ^ 2 := by
  let μ := riemannianVolumeMeasure I M g
  let u := scalarH1ToL2 g a
  let G := scalarGlobalGradient g a
  let c := fun x => deriv F (u x)
  let q := fun x => g.inner x (G x) (G x)
  let N := fun x => Real.sqrt (q x)
  have ha := scalarGlobalGradient_energy g a
  have hb := scalarGlobalGradient_energy g b
  have hc : AEStronglyMeasurable c μ :=
    (hF.continuous_deriv (by simp)).comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)
  have hm : MemLp (fun x => c x * N x) 2 μ :=
    bounded_mul_memLp hc ha.2.1 (fun _ => Real.sqrt_nonneg _) K (fun x => hK _)
  have hi : Integrable (fun x => c x ^ 2 * q x) μ := by
    have h := hm.integrable_sq
    simpa only [mul_pow, N, q, Real.sq_sqrt (metric_inner_self_nonneg g _ _)] using h
  have hpoint x : g.inner x (c x • G x) (c x • G x) = c x ^ 2 * q x := by
    simp only [map_smul, smul_apply, smul_eq_mul, q]
    ring
  have hwi : Integrable (fun x => g.inner x (c x • G x) (c x • G x)) μ := by
    simpa only [hpoint] using hi
  have heq : (∫ x, g.inner x (scalarGlobalGradient g b x) (scalarGlobalGradient g b x) ∂μ) =
      ∫ x, c x ^ 2 * q x ∂μ := by
    apply integral_congr_ae
    filter_upwards [hchain] with x hx
    change scalarGlobalGradient g b x = c x • G x at hx
    rw [hx, hpoint]
  have hnorm : ‖b‖ ^ 2 = ‖(composed_memLp g F hF hF0 K hK a).toLp
      (fun x => F (u x))‖ ^ 2 + ∫ x, c x ^ 2 * q x ∂μ := by
    rw [hb.2.2, hclass, heq]
  refine ⟨hwi, heq, hnorm, ?_⟩
  have hscalar : ‖(composed_memLp g F hF hF0 K hK a).toLp
      (fun x => F (u x))‖ ≤ (K : ℝ) * ‖u‖ := by
    calc
      _ ≤ ‖(K : ℝ) • u‖ := by
        apply Lp.norm_le_norm_of_ae_le
        filter_upwards [(composed_memLp g F hF hF0 K hK a).coeFn_toLp,
          Lp.coeFn_smul (K : ℝ) u] with x hx hy
        rw [hx, hy, Pi.smul_apply]
        simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg K.coe_nonneg]
        have hl := (derivative_lipschitz F hF K hK).dist_le_mul (u x) 0
        simpa only [hF0, dist_zero_right, Real.norm_eq_abs] using hl
      _ = (K : ℝ) * ‖u‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg K.coe_nonneg]
  have henergy : (∫ x, c x ^ 2 * q x ∂μ) ≤ (K : ℝ) ^ 2 * ∫ x, q x ∂μ := by
    rw [← integral_const_mul]
    apply integral_mono hi (ha.1.const_mul _)
    intro x
    apply mul_le_mul_of_nonneg_right _ (metric_inner_self_nonneg g x _)
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) K.coe_nonneg).mpr (hK (u x))
  have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg K.coe_nonneg (norm_nonneg u))).mpr hscalar
  rw [mul_pow] at hs
  rw [hnorm, ha.2.2]
  nlinarith

/-- Exact native smooth composition with a bounded first derivative. -/
theorem exists_scalarH1_smooth_comp (g : SmoothRiemannianMetric I M) (F : ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) (hF0 : F 0 = 0) (K : ℝ≥0)
    (hK : ∀ t, |deriv F t| ≤ (K : ℝ)) (a : TensorH1Compl g 0 0) :
  let μ := riemannianVolumeMeasure I M g
  let u : M → ℝ := scalarH1ToL2 g a
  let G := scalarGlobalGradient g a
  let W := fun x => deriv F (u x) • G x
  ∃ (hFu : MemLp (fun x => F (u x)) 2 μ) (b : TensorH1Compl g 0 0),
    scalarH1ToL2 g b = hFu.toLp (fun x => F (u x)) ∧
    (∀ c : TensorH1Compl g 0 0,
      scalarH1ToL2 g c = hFu.toLp (fun x => F (u x)) → c = b) ∧
    (fun x => (scalarGlobalGradient g b x : E)) =ᵐ[μ] (fun x => (W x : E)) ∧
    Integrable (fun x => g.inner x (W x) (W x)) μ ∧
    Integrable (fun x => g.inner x (scalarGlobalGradient g b x)
      (scalarGlobalGradient g b x)) μ ∧
    (∫ x, g.inner x (scalarGlobalGradient g b x) (scalarGlobalGradient g b x) ∂μ) =
      ∫ x, (deriv F (u x)) ^ 2 * g.inner x (G x) (G x) ∂μ ∧
    ‖b‖ ^ 2 = ‖hFu.toLp (fun x => F (u x))‖ ^ 2 +
      ∫ x, (deriv F (u x)) ^ 2 * g.inner x (G x) (G x) ∂μ ∧
    ‖b‖ ^ 2 ≤ (K : ℝ) ^ 2 * ‖a‖ ^ 2 ∧
    (∀ S : SmoothCcTensorH1 g 0 0,
      tsupport (SmoothCcTensorH1.compScalar g F hF hF0 S).toCcTensor.toFun ⊆
        tsupport S.toCcTensor.toFun) ∧
    ∀ S : ℕ → SmoothCcTensorH1 g 0 0,
      Tendsto (fun n => smoothToTensorH1Compl g 0 0 (S n)) atTop (𝓝 a) →
      Tendsto (fun n => smoothToTensorH1Compl g 0 0 (SmoothCcTensorH1.compScalar g F hF hF0 (S n)))
        atTop (𝓝 b) ∧
      Tendsto (fun n => eLpNorm (fun x => Real.sqrt (g.inner x
        (gradFun g (fun y => F (TensorRSField.scalar0 (S n).toCcTensor.toSection y)) x - W x)
        (gradFun g (fun y => F (TensorRSField.scalar0 (S n).toCcTensor.toSection y)) x - W x)))
        2 μ) atTop (𝓝 0)
 := by
  let hFu := composed_memLp g F hF hF0 K hK a
  obtain ⟨S, hS, _⟩ := exists_core_sequence_scalarGlobalGradient_tendsto g a
  obtain ⟨b, _, hclass, hchain⟩ := exists_compCore_limit g F hF hF0 K hK a S hS
  have henergy := comp_energy g F hF hF0 K hK a b hclass hchain
  refine ⟨hFu, b, hclass, ?_, hchain, henergy.1,
    (scalarGlobalGradient_energy g b).1, henergy.2.1, henergy.2.2.1, henergy.2.2.2,
    compScalar_support g F hF hF0, ?_⟩
  · intro c hc
    exact scalarH1ToL2_injective g (hc.trans hclass.symm)
  · intro R hR
    obtain ⟨b', hb', hc', _⟩ := exists_compCore_limit g F hF hF0 K hK a R hR
    have he : b' = b := scalarH1ToL2_injective g (hc'.trans hclass.symm)
    exact ⟨he ▸ hb', (compCore_sequence g F hF hF0 K hK a R hR).2.1⟩

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
