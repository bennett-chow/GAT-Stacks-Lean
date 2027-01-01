/-
Copyright (c) 2026 Yuan Liao. All rights reserved.
No license is granted by this file.
Authors: Yuan Liao (Codex-assisted)
-/
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import RicciFlow.Analysis.Sobolev.ScalarRelativeCountableCore
import RicciFlow.Analysis.Sobolev.ScalarMinimalForm
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
import Mathlib.Analysis.Calculus.Deriv.Basic
import RicciFlow.Analysis.Sobolev.ScalarRelativeForm

/-!
# Positive part and unit truncation of the native relative scalar form

Smooth zero-preserving contractions preserve the actual supported compact core
and its coefficient-one gradient energy. Their physical L² limits lift into the
existing relative H¹ domain by weak compactness, with the sharp original energy
bound. Scalar-class injectivity makes the resulting nonlinear maps canonical.
The difference contraction asserted here concerns the physical L² norm.
-/
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace TruncationProof

private def theta (k : ℝ) (t : ℝ) : ℝ := ∫ r in (0 : ℝ)..t, Real.smoothTransition (k * r)

private theorem theta_deriv (k t : ℝ) :
    HasDerivAt (theta k) (Real.smoothTransition (k * t)) t :=
  ((Real.smoothTransition.continuous.comp
    (continuous_const.mul continuous_id)).integral_hasStrictDerivAt 0 t).hasDerivAt

private theorem theta_smooth (k : ℝ) : ContDiff ℝ ∞ (theta k) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun t => (theta_deriv k t).differentiableAt, ?_⟩
  have hd : deriv (theta k) = fun t => Real.smoothTransition (k * t) :=
    funext fun t => (theta_deriv k t).deriv
  rw [hd]
  exact Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)

private theorem theta_zero (k : ℝ) : theta k 0 = 0 := by simp [theta]

private theorem theta_deriv_bounds (k t : ℝ) : 0 ≤ deriv (theta k) t ∧ deriv (theta k) t ≤ 1 := by
  rw [(theta_deriv k t).deriv]
  exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem theta_lipschitz (k : ℝ) : LipschitzWith 1 (theta k) := by
  apply lipschitzWith_of_nnnorm_deriv_le (fun t => (theta_deriv k t).differentiableAt)
  intro t
  apply NNReal.coe_le_coe.mp
  simp only [coe_nnnorm, NNReal.coe_one, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [(theta_deriv_bounds k t).1], (theta_deriv_bounds k t).2⟩

private theorem theta_nonpos {k t : ℝ} (hk : 0 ≤ k) (ht : t ≤ 0) : theta k t = 0 := by
  apply intervalIntegral.integral_zero_ae
  apply Eventually.of_forall
  intro r hr
  have hr0 : r ≤ 0 := hr.2.trans (max_le le_rfl ht)
  exact Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hk hr0)

private theorem theta_tendsto (t : ℝ) :
    Tendsto (fun n : ℕ => theta ((n : ℝ) + 1) t) atTop (𝓝 (max t 0)) := by
  by_cases ht : t ≤ 0
  · have he (n : ℕ) : theta ((n : ℝ) + 1) t = 0 := theta_nonpos (by positivity) ht
    simpa only [he, max_eq_right ht] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  · have ht' : 0 ≤ t := le_of_lt (lt_of_not_ge ht)
    have hlim : ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) t),
        Tendsto (fun n : ℕ => Real.smoothTransition (((n : ℝ) + 1) * r)) atTop (𝓝 1) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hn : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * r) atTop atTop :=
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).atTop_mul_const hr.1
      apply tendsto_const_nhds.congr'
      filter_upwards [hn.eventually_ge_atTop 1] with n h
      exact (Real.smoothTransition.one_of_one_le h).symm
    have hd := tendsto_integral_of_dominated_convergence
      (μ := volume.restrict (Ioc (0 : ℝ) t)) (f := fun _ => (1 : ℝ))
      (F := fun n : ℕ => fun r : ℝ => Real.smoothTransition (((n : ℝ) + 1) * r))
      (fun _ : ℝ => (1 : ℝ))
      (fun n => (Real.smoothTransition.continuous.comp
        ((continuous_const.add continuous_const).mul continuous_id)).aestronglyMeasurable)
      (integrable_const 1)
      (fun n => Eventually.of_forall fun r => by
        rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _) hlim
    simpa [theta, intervalIntegral.integral_of_le ht', max_eq_left ht', ht'] using hd

private def beta (k t : ℝ) : ℝ := theta k t - theta k (t - 1) + theta k (-1)

private theorem beta_zero (k : ℝ) : beta k 0 = 0 := by simp [beta, theta_zero]

private theorem beta_smooth (k : ℝ) : ContDiff ℝ ∞ (beta k) :=
  ((theta_smooth k).sub ((theta_smooth k).comp (contDiff_id.sub contDiff_const))).add contDiff_const

private theorem beta_deriv (k t : ℝ) :
    deriv (beta k) t = Real.smoothTransition (k * t) -
      Real.smoothTransition (k * (t - 1)) := by
  have h := ((theta_deriv k t).sub ((theta_deriv k (t - 1)).comp t
      ((hasDerivAt_id t).sub_const 1))).add_const (theta k (-1))
  unfold beta
  simpa only [Pi.sub_apply, Function.comp_apply, id_eq, mul_one, sub_zero] using h.deriv

private theorem beta_lipschitz (k : ℝ) : LipschitzWith 1 (beta k) := by
  apply lipschitzWith_of_nnnorm_deriv_le ((beta_smooth k).differentiable (by simp))
  intro t
  apply NNReal.coe_le_coe.mp
  simp only [coe_nnnorm, NNReal.coe_one, Real.norm_eq_abs, beta_deriv]
  apply abs_le.mpr
  constructor <;> linarith [Real.smoothTransition.nonneg (k * t),
    Real.smoothTransition.le_one (k * t), Real.smoothTransition.nonneg (k * (t - 1)),
    Real.smoothTransition.le_one (k * (t - 1))]

private theorem beta_tendsto (t : ℝ) :
    Tendsto (fun n : ℕ => beta ((n : ℝ) + 1) t) atTop (𝓝 (min (max t 0) 1)) := by
  have he : max t 0 - max (t - 1) 0 + max (-1 : ℝ) 0 = min (max t 0) 1 := by
    rcases le_total t 0 with h | h
    · rw [max_eq_right h, max_eq_right (by linarith : t - 1 ≤ 0)]
      norm_num
    · rcases le_total t 1 with h' | h'
      · rw [max_eq_left h, max_eq_right (by linarith : t - 1 ≤ 0), min_eq_left h']
        norm_num
      · rw [max_eq_left h, max_eq_left (by linarith : 0 ≤ t - 1), min_eq_right h']
        norm_num
  simpa only [beta, he] using
    ((theta_tendsto t).sub (theta_tendsto (t - 1))).add (theta_tendsto (-1))

end TruncationProof

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace RealInnerProductSpace
namespace TruncationProof

private theorem bounded_weak_subsequence
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [TopologicalSpace.SeparableSpace V]
    (y : ℕ → V) (R : ℝ) (hy : ∀ n, ‖y n‖ ≤ R) :
    ∃ b : V, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ l : V →L[ℝ] ℝ, Tendsto (fun n => l (y (φ n))) atTop (𝓝 (l b)) := by
  let z : ℕ → WeakDual ℝ V := fun n =>
    StrongDual.toWeakDual (InnerProductSpace.toDual ℝ V (y n))
  have hz : ∀ n, z n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ V) R := by
    intro n
    simpa only [mem_preimage, Metric.mem_closedBall, dist_zero_right, z,
      StrongDual.toStrongDual_toWeakDual, LinearIsometryEquiv.norm_map] using hy n
  obtain ⟨w, _, φ, hφ, hw⟩ := (WeakDual.isSeqCompact_closedBall ℝ V 0 R) hz
  let b := (InnerProductSpace.toDual ℝ V).symm w.toStrongDual
  refine ⟨b, φ, hφ, ?_⟩
  intro l
  let v := (InnerProductSpace.toDual ℝ V).symm l
  have he (n : ℕ) : z n v = l (y n) := by
    calc
      z n v = ⟪y n, v⟫_ℝ := rfl
      _ = ⟪v, y n⟫_ℝ := real_inner_comm _ _
      _ = l (y n) := InnerProductSpace.toDual_symm_apply
  have hb : w v = l b := by
    calc
      w v = ⟪b, v⟫_ℝ := (InnerProductSpace.toDual_symm_apply).symm
      _ = ⟪v, b⟫_ℝ := real_inner_comm _ _
      _ = l b := InnerProductSpace.toDual_symm_apply
  have ht := ((WeakDual.eval_continuous v).tendsto w).comp hw
  change Tendsto (fun n => z (φ n) v) atTop (𝓝 (w v)) at ht
  simpa only [he, hb] using ht

private theorem weak_norm_sq_upper
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (y : ℕ → V) (b : V) (c : ℕ → ℝ) (A : ℝ)
    (hy : Tendsto (fun n => ⟪b, y n⟫_ℝ) atTop (𝓝 (‖b‖ ^ 2)))
    (hc : Tendsto c atTop (𝓝 A)) (hbound : ∀ n, ‖y n‖ ^ 2 ≤ c n) :
    ‖b‖ ^ 2 ≤ A := by
  have h n : 2 * ⟪b, y n⟫_ℝ - ‖b‖ ^ 2 ≤ c n := by
    have hp := sq_nonneg ‖b - y n‖
    rw [norm_sub_sq_real] at hp
    linarith [hbound n]
  have hl := (hy.const_mul 2).sub_const (‖b‖ ^ 2)
  have hle := le_of_tendsto_of_tendsto' hl hc h
  linarith

private theorem strong_image_weak_closure
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [TopologicalSpace.SeparableSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (j : V →L[ℝ] W) (y : ℕ → V) (v : W) (c : ℕ → ℝ) (A : ℝ)
    (hj : Tendsto (fun n => j (y n)) atTop (𝓝 v))
    (hc : Tendsto c atTop (𝓝 A))
    (hbound : ∀ n, ‖y n‖ ^ 2 ≤ ‖j (y n)‖ ^ 2 + c n) :
    ∃ b : V, j b = v ∧ ‖b‖ ^ 2 ≤ ‖v‖ ^ 2 + A := by
  let d : ℕ → ℝ := fun n => ‖j (y n)‖ ^ 2 + c n
  have hd : Tendsto d atTop (𝓝 (‖v‖ ^ 2 + A)) := (hj.norm.pow 2).add hc
  obtain ⟨C, hCpos, hC⟩ := (Metric.isBounded_range_of_tendsto d hd).exists_pos_norm_le
  have hnorm (n : ℕ) : ‖y n‖ ≤ C + 1 := by
    have h := hC (d n) (mem_range_self n)
    have h' : d n ≤ C := (le_abs_self (d n)).trans (by simpa only [Real.norm_eq_abs] using h)
    have hh := hbound n
    change ‖y n‖ ^ 2 ≤ d n at hh
    nlinarith [norm_nonneg (y n)]
  obtain ⟨b, φ, hφ, hw⟩ := bounded_weak_subsequence y (C + 1) hnorm
  have hjφ := hj.comp hφ.tendsto_atTop
  have he : j b = v := by
    let w := v - j b
    have hl := hw ((innerSL ℝ w).comp j)
    have hr := ((innerSL ℝ w).continuous.tendsto v).comp hjφ
    have hh : ⟪w, j b⟫_ℝ = ⟪w, v⟫_ℝ := tendsto_nhds_unique hl hr
    have hz : ⟪w, w⟫_ℝ = 0 := by
      change ⟪w, v - j b⟫_ℝ = 0
      rw [inner_sub_right, hh, sub_self]
    exact (sub_eq_zero.mp (inner_self_eq_zero.mp hz)).symm
  refine ⟨b, he, ?_⟩
  apply weak_norm_sq_upper (fun n => y (φ n)) b (fun n => d (φ n))
    (‖v‖ ^ 2 + A) ?_ (hd.comp hφ.tendsto_atTop) (fun n => hbound (φ n))
  simpa only [innerSL_apply_apply, real_inner_self_eq_norm_sq] using hw (innerSL ℝ b)

end TruncationProof

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace RealInnerProductSpace
namespace TruncationProof

private theorem scalar_norm_sq {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (u : Lp ℝ 2 μ) : (∫ x, ‖u x‖ ^ 2 ∂μ) = ‖u‖ ^ 2 := by
  calc
    (∫ x, ‖u x‖ ^ 2 ∂μ) = ⟪u, u⟫_ℝ := by
      rw [L2.inner_def]
      simp_rw [real_inner_self_eq_norm_sq]
    _ = ‖u‖ ^ 2 := real_inner_self_eq_norm_sq u

private theorem scalar_lip_norm {φ : ℝ → ℝ} (hφ : LipschitzWith 1 φ) (h0 : φ 0 = 0)
    (t : ℝ) : ‖φ t‖ ≤ ‖t‖ := by
  simpa only [dist_eq_norm, h0, sub_zero, NNReal.coe_one, one_mul] using hφ.dist_le_mul t 0

private theorem lp_composition_tendsto {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (γ : ℕ → ℝ → ℝ) (hγ : ∀ n, LipschitzWith 1 (γ n)) (hγ0 : ∀ n, γ n 0 = 0)
    (φ : ℝ → ℝ) (hφ : LipschitzWith 1 φ) (hφ0 : φ 0 = 0)
    (hlim : ∀ t, Tendsto (fun n => γ n t) atTop (𝓝 (φ t)))
    (u : Lp ℝ 2 μ) :
    Tendsto (fun n => (hγ n).compLp (hγ0 n) u) atTop (𝓝 (hφ.compLp hφ0 u)) := by
  have hi : Integrable (fun x => ‖u x‖ ^ 2) μ := (Lp.memLp u).integrable_norm_pow (by decide)
  have he n : AEStronglyMeasurable (fun x => ‖γ n (u x) - φ (u x)‖ ^ 2) μ :=
    (((hγ n).continuous.comp_stronglyMeasurable (Lp.stronglyMeasurable u)).sub
      (hφ.continuous.comp_stronglyMeasurable (Lp.stronglyMeasurable u))).norm.pow 2
      |>.aestronglyMeasurable
  have hb n : ∀ᵐ x ∂μ, ‖‖γ n (u x) - φ (u x)‖ ^ 2‖ ≤ 4 * ‖u x‖ ^ 2 := by
    apply Eventually.of_forall
    intro x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h := (norm_sub_le (γ n (u x)) (φ (u x))).trans
      (add_le_add (scalar_lip_norm (hγ n) (hγ0 n) _) (scalar_lip_norm hφ hφ0 _))
    nlinarith [norm_nonneg (u x), norm_nonneg (γ n (u x) - φ (u x))]
  have hl : Tendsto (fun n => ∫ x, ‖γ n (u x) - φ (u x)‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (f := fun _ => (0 : ℝ)) (fun x => 4 * ‖u x‖ ^ 2) he (hi.const_mul 4) hb
      (Eventually.of_forall fun x => by
        simpa only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using
          ((hlim (u x)).sub_const (φ (u x))).norm.pow 2)
  have hidentity n : ‖(hγ n).compLp (hγ0 n) u - hφ.compLp hφ0 u‖ ^ 2 =
      ∫ x, ‖γ n (u x) - φ (u x)‖ ^ 2 ∂μ := by
    rw [← scalar_norm_sq μ]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub ((hγ n).compLp (hγ0 n) u) (hφ.compLp hφ0 u),
      (hγ n).coeFn_compLp (hγ0 n) u, hφ.coeFn_compLp hφ0 u] with x h hx hy
    rw [h]
    dsimp only [Pi.sub_apply, Function.comp_apply] at *
    rw [hx, hy]
  have hn : Tendsto (fun n => ‖(hγ n).compLp (hγ0 n) u - hφ.compLp hφ0 u‖) atTop (𝓝 0) := by
    have hs : Tendsto (fun n => ‖(hγ n).compLp (hγ0 n) u - hφ.compLp hφ0 u‖ ^ 2) atTop (𝓝 0) := by
      simpa only [hidentity] using hl
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs.sqrt
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hn

end TruncationProof

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace RealInnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem compactLift_realization (g : SmoothRiemannianMetric I M) (D : Set M)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hc : HasCompactSupport f) (hD : tsupport f ⊆ D)
    (hm : MemLp f 2 (riemannianVolumeMeasure I M g)) :
    scalarH1ToL2 g (scalarRelativeCompactLift g D f hf hc hD) = hm.toLp f := by
  change scalarH1ToL2 g (smoothToTensorH1Compl g 0 0
    (⟨SmoothCcTensor.ofScalar g f hf hc⟩ : SmoothCcTensorH1 g 0 0)) = _
  rw [scalarH1ToL2_smoothToTensorH1Compl]
  apply MemLp.toLp_congr
  exact Eventually.of_forall fun x => congrFun (SmoothCcTensor.scalar0_ofScalar g f hf hc) x

private theorem compactLift_energy (g : SmoothRiemannianMetric I M) (D : Set M)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hc : HasCompactSupport f) (hD : tsupport f ⊆ D) :
    scalarMinimalEnergy g (scalarRelativeCompactLift g D f hf hc hD)
      (scalarRelativeCompactLift g D f hf hc hD) =
      ∫ x, g.inner x (gradFun g f x) (gradFun g f x) ∂riemannianVolumeMeasure I M g := by
  change scalarMinimalEnergy g (smoothToTensorH1Compl g 0 0
    (⟨SmoothCcTensor.ofScalar g f hf hc⟩ : SmoothCcTensorH1 g 0 0))
    (smoothToTensorH1Compl g 0 0 (⟨SmoothCcTensor.ofScalar g f hf hc⟩ : SmoothCcTensorH1 g 0 0)) = _
  rw [scalarMinimalEnergy_smoothToTensorH1Compl]
  dsimp only
  rw [SmoothCcTensor.scalar0_ofScalar]

private theorem compact_gradient_integrable (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f) :
    Integrable (fun x => g.inner x (gradFun g f x) (gradFun g f x))
      (riemannianVolumeMeasure I M g) := by
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hp : Continuous (fun x => g.inner x (gradFun g f x) (gradFun g f x)) :=
    TangentBundle.continuous_g_inner_of_smooth_sections g (gradG g ⟨f, hf⟩) (gradG g ⟨f, hf⟩)
  apply hp.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact hc
  intro x hx
  by_contra hn
  have hz : gradFun g f x = 0 := by
    by_contra hne
    exact hn (support_gradFun_subset g f hne)
  exact hx (by simp only [hz, map_zero])

private theorem compact_composition_energy (g : SmoothRiemannianMetric I M) (D : Set M)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f)
    (hD : tsupport f ⊆ D) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hφ0 : φ 0 = 0) (hLip : LipschitzWith 1 φ) :
    let hcf : ContMDiff I 𝓘(ℝ, ℝ) ∞ (φ ∘ f) := hφ.contMDiff.comp hf
    let hcc := hc.comp_left hφ0
    let hcD := (tsupport_comp_subset hφ0 f).trans hD
    scalarMinimalEnergy g (scalarRelativeCompactLift g D (φ ∘ f) hcf hcc hcD)
      (scalarRelativeCompactLift g D (φ ∘ f) hcf hcc hcD) ≤
        scalarMinimalEnergy g (scalarRelativeCompactLift g D f hf hc hD)
          (scalarRelativeCompactLift g D f hf hc hD) := by
  intro hcf hcc hcD
  rw [compactLift_energy, compactLift_energy]
  apply integral_mono_ae (compact_gradient_integrable g (φ ∘ f) hcf hcc)
    (compact_gradient_integrable g f hf hc)
  apply Eventually.of_forall
  intro x
  dsimp only
  have he : gradFun g (φ ∘ f) x = deriv φ (f x) • gradFun g f x :=
    gradientFun_comp g (hφ.differentiable (by simp) (f x)) (hf.mdifferentiable (by simp) x)
  rw [he]
  simp only [map_smul, smul_apply, smul_eq_mul]
  have hd : |deriv φ (f x)| ≤ 1 := by
    simpa only [Real.norm_eq_abs, NNReal.coe_one] using
      (norm_deriv_le_of_lipschitz hLip : ‖deriv φ (f x)‖ ≤ (1 : ℝ))
  have he0 := metric_inner_self_nonneg g x (gradFun g f x)
  have hs : deriv φ (f x) ^ 2 ≤ 1 := by
    have ha := abs_le.mp hd
    nlinarith [sq_nonneg (deriv φ (f x))]
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) he0]

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace RealInnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem supported_sequence (g : SmoothRiemannianMetric I M) (D : Set M)
    (a : scalarRelativeFormDomain g D) :
    ∃ (f : ℕ → M → ℝ) (hf : ∀ n, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f n))
      (hc : ∀ n, HasCompactSupport (f n)) (hD : ∀ n, tsupport (f n) ⊆ D),
      Tendsto (fun n => scalarRelativeCompactLift g D (f n) (hf n) (hc n) (hD n))
        atTop (𝓝 a) := by
  have ha : (a : TensorH1Compl g 0 0) ∈ closure (scalarCompactCore g D) := by
    simpa only [← scalarRelativeFormDomain_coe, SetLike.mem_coe] using a.property
  obtain ⟨x, hx, hxa⟩ := mem_closure_iff_seq_limit.mp ha
  choose f hf hc hD he using hx
  refine ⟨f, hf, hc, hD, tendsto_subtype_rng.mpr ?_⟩
  convert hxa using 1
  exact funext fun n => (he n).symm

private theorem compact_composition_class (g : SmoothRiemannianMetric I M) (D : Set M)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f)
    (hD : tsupport f ⊆ D) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hφ0 : φ 0 = 0) (hLip : LipschitzWith 1 φ) :
    scalarH1ToL2 g (scalarRelativeCompactLift g D (φ ∘ f) (hφ.contMDiff.comp hf)
      (hc.comp_left hφ0) ((tsupport_comp_subset hφ0 f).trans hD)) =
        hLip.compLp hφ0 (scalarH1ToL2 g (scalarRelativeCompactLift g D f hf hc hD)) := by
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hm : MemLp f 2 (riemannianVolumeMeasure I M g) :=
    hf.continuous.memLp_of_hasCompactSupport hc
  rw [compactLift_realization g D f hf hc hD hm,
    compactLift_realization g D (φ ∘ f) (hφ.contMDiff.comp hf)
      (hc.comp_left hφ0) ((tsupport_comp_subset hφ0 f).trans hD) (hLip.comp_memLp hφ0 hm)]
  apply Lp.ext
  filter_upwards [(hLip.comp_memLp hφ0 hm).coeFn_toLp,
    hLip.coeFn_compLp hφ0 (hm.toLp f), hm.coeFn_toLp] with x hx hy hz
  simp only [hx, hy, Function.comp_apply, hz]

private theorem native_normal_lift (g : SmoothRiemannianMetric I M) (D : Set M)
    (φ : ℝ → ℝ) (hLip : LipschitzWith 1 φ) (hφ0 : φ 0 = 0)
    (γ : ℕ → ℝ → ℝ) (hγs : ∀ k, ContDiff ℝ ∞ (γ k))
    (hγ0 : ∀ k, γ k 0 = 0) (hγL : ∀ k, LipschitzWith 1 (γ k))
    (hγlim : ∀ t, Tendsto (fun k => γ k t) atTop (𝓝 (φ t)))
    (a : scalarRelativeFormDomain g D) :
    ∃ b : scalarRelativeFormDomain g D,
      scalarH1ToL2 g b = hLip.compLp hφ0 (scalarH1ToL2 g a) ∧
      scalarMinimalEnergy g b b ≤ scalarMinimalEnergy g a a := by
  let Q := scalarRelativeFormDomain g D
  let j : Q →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g) :=
    (scalarH1ToL2 g).comp Q.subtypeL
  obtain ⟨f, hf, hc, hD, hs⟩ := supported_sequence g D a
  let s n := scalarRelativeCompactLift g D (f n) (hf n) (hc n) (hD n)
  let y n k := scalarRelativeCompactLift g D (γ k ∘ f n) ((hγs k).contMDiff.comp (hf n))
    ((hc n).comp_left (hγ0 k)) ((tsupport_comp_subset (hγ0 k) (f n)).trans (hD n))
  have hy n : Tendsto (fun k => j (y n k)) atTop (𝓝 (hLip.compLp hφ0 (j (s n)))) := by
    have he k : j (y n k) = (hγL k).compLp (hγ0 k) (j (s n)) :=
      compact_composition_class g D (f n) (hf n) (hc n) (hD n) (γ k) (hγs k) (hγ0 k) (hγL k)
    simp_rw [he]
    exact TruncationProof.lp_composition_tendsto _ γ hγL hγ0 φ hLip hφ0 hγlim (j (s n))
  have hex (n : ℕ) : ∃ k, dist (j (y n k)) (hLip.compLp hφ0 (j (s n))) < ((n : ℝ) + 1)⁻¹ := by
    have hev := (hy n).eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ((n : ℝ) + 1)⁻¹))
    obtain ⟨k, hk⟩ := hev.exists
    exact ⟨k, hk⟩
  choose k hk using hex
  have hjs : Tendsto (fun n => j (s n)) atTop (𝓝 (j a)) := (j.continuous.tendsto a).comp hs
  have hcomp : Tendsto (fun n => hLip.compLp hφ0 (j (s n))) atTop
      (𝓝 (hLip.compLp hφ0 (j a))) := ((hLip.continuous_compLp hφ0).tendsto (j a)).comp hjs
  have hjy : Tendsto (fun n => j (y n (k n))) atTop (𝓝 (hLip.compLp hφ0 (j a))) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    apply squeeze_zero (fun n => dist_nonneg)
      (fun n => (dist_triangle _ _ _).trans (add_le_add (hk n).le le_rfl))
    simpa only [zero_add] using hinv.add (tendsto_iff_dist_tendsto_zero.mp hcomp)
  have hsval := tendsto_subtype_rng.mp hs
  have hE : Tendsto (fun n => scalarMinimalEnergy g (s n) (s n)) atTop
      (𝓝 (scalarMinimalEnergy g a a)) :=
    ((scalarMinimalEnergy g).continuous.clm_apply continuous_id).continuousAt.tendsto.comp hsval
  have hyE n : scalarMinimalEnergy g (y n (k n)) (y n (k n)) ≤ scalarMinimalEnergy g (s n) (s n) :=
    compact_composition_energy g D (f n) (hf n) (hc n) (hD n)
      (γ (k n)) (hγs (k n)) (hγ0 (k n)) (hγL (k n))
  have hnb n : ‖y n (k n)‖ ^ 2 ≤ ‖j (y n (k n))‖ ^ 2 + scalarMinimalEnergy g (s n) (s n) := by
    have he := norm_scalarH1ToL2_sq_add_scalarMinimalEnergy g (y n (k n))
    change ‖j (y n (k n))‖ ^ 2 + scalarMinimalEnergy g (y n (k n)) (y n (k n)) =
      ‖y n (k n)‖ ^ 2 at he
    linarith [hyE n]
  obtain ⟨b, hb, hbn⟩ := TruncationProof.strong_image_weak_closure j (fun n => y n (k n))
    (hLip.compLp hφ0 (j a)) (fun n => scalarMinimalEnergy g (s n) (s n))
    (scalarMinimalEnergy g a a) hjy hE hnb
  refine ⟨b, hb, ?_⟩
  have he := norm_scalarH1ToL2_sq_add_scalarMinimalEnergy g b
  change ‖j b‖ ^ 2 + scalarMinimalEnergy g b b = ‖b‖ ^ 2 at he
  rw [hb] at he
  linarith

private theorem relative_ae_zero (g : SmoothRiemannianMetric I M) (D : Set M)
    (a : scalarRelativeFormDomain g D) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g, x ∉ D → scalarH1ToL2 g a x = 0 := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  obtain ⟨f, hf, hc, hD, hs⟩ := supported_sequence g D a
  let s n := scalarRelativeCompactLift g D (f n) (hf n) (hc n) (hD n)
  let j : scalarRelativeFormDomain g D →L[ℝ] Lp ℝ 2 μ :=
    (scalarH1ToL2 g).comp (scalarRelativeFormDomain g D).subtypeL
  have hjs : Tendsto (fun n => j (s n)) atTop (𝓝 (j a)) := (j.continuous.tendsto a).comp hs
  have hz (n : ℕ) : ∀ᵐ x ∂μ, x ∉ D → j (s n) x = 0 := by
    have hm : MemLp (f n) 2 μ := (hf n).continuous.memLp_of_hasCompactSupport (hc n)
    have he : j (s n) = hm.toLp (f n) := compactLift_realization g D (f n) (hf n) (hc n) (hD n) hm
    rw [he]
    filter_upwards [hm.coeFn_toLp] with x hx
    intro hn
    rw [hx]
    by_contra hne
    exact hn (hD n (subset_tsupport (f n) hne))
  obtain ⟨φ, _, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp hjs).exists_seq_tendsto_ae
  filter_upwards [hφ, ae_all_iff.mpr (fun n => hz (φ n))] with x hx hz
  intro hn
  have he : (fun n => j (s (φ n)) x) = fun _ : ℕ => (0 : ℝ) := funext fun n => hz n hn
  rw [he] at hx
  exact tendsto_nhds_unique hx tendsto_const_nhds

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral




open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace RealInnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Positive part and unit clamp on the original relative scalar form domain. -/
def ScalarRelativeTruncationFullProp
    (g : SmoothRiemannianMetric I M) (D : Set M) : Prop :=
  let μ := riemannianVolumeMeasure I M g
  let Q := scalarRelativeFormDomain g D
  let j : Q →L[ℝ] Lp ℝ 2 μ :=
    (scalarH1ToL2 g).comp (scalarRelativeFormDomain g D).subtypeL
  let κ : ℝ → ℝ := fun t => min (max t 0) 1
  let hκ : LipschitzWith 1 κ := (LipschitzWith.id.max_const 0).min_const 1
  let hκ0 : κ 0 = 0 := by simp only [κ, max_self, min_eq_left zero_le_one]
  ∃ (P C : Q → Q),
    P 0 = 0 ∧ C 0 = 0 ∧
    (∀ a : Q,
      j (P a) = Lp.posPart (j a) ∧
      j (C a) = hκ.compLp hκ0 (j a) ∧
      (∀ᵐ x ∂μ, j (P a) x = max (j a x) 0 ∧
        j (C a) x = min (max (j a x) 0) 1) ∧
      (∀ᵐ x ∂μ, 0 ≤ j (P a) x ∧ 0 ≤ j (C a) x ∧ j (C a) x ≤ 1) ∧
      (∀ᵐ x ∂μ, x ∉ D →
        j a x = 0 ∧ j (P a) x = 0 ∧ j (C a) x = 0) ∧
      0 ≤ scalarMinimalEnergy g (P a) (P a) ∧
      scalarMinimalEnergy g (P a) (P a) ≤ scalarMinimalEnergy g a a ∧
      0 ≤ scalarMinimalEnergy g (C a) (C a) ∧
      scalarMinimalEnergy g (C a) (C a) ≤ scalarMinimalEnergy g a a ∧
      ‖j (P a)‖ ≤ ‖j a‖ ∧ ‖j (C a)‖ ≤ ‖j a‖ ∧
      ‖P a‖ ≤ ‖a‖ ∧ ‖C a‖ ≤ ‖a‖ ∧
      (∀ b : TensorH1Compl g 0 0,
        scalarH1ToL2 g b = Lp.posPart (j a) → b = (P a : TensorH1Compl g 0 0)) ∧
      (∀ b : TensorH1Compl g 0 0,
        scalarH1ToL2 g b = hκ.compLp hκ0 (j a) → b = (C a : TensorH1Compl g 0 0))) ∧
    (∀ a b : Q,
      ‖j (P a) - j (P b)‖ ≤ ‖j a - j b‖ ∧
      ‖j (C a) - j (C b)‖ ≤ ‖j a - j b‖) ∧
    (∀ a : Q,
      P (P a) = P a ∧ C (C a) = C a ∧ C (P a) = C a ∧ P (C a) = C a) ∧
    (∀ a : Q, (∀ᵐ x ∂μ, 0 ≤ j a x) → P a = a) ∧
    (∀ a : Q, (∀ᵐ x ∂μ, 0 ≤ j a x ∧ j a x ≤ 1) → C a = a)

/-- The actual relative scalar form is stable under positive part and unit truncation,
with sharp original energy bounds and physical L² difference contraction. -/
theorem scalarRelativeTruncation
    (g : SmoothRiemannianMetric I M) (D : Set M) :
    ScalarRelativeTruncationFullProp g D := by
  classical
  let μ := riemannianVolumeMeasure I M g
  let Q := scalarRelativeFormDomain g D
  let j : Q →L[ℝ] Lp ℝ 2 μ := (scalarH1ToL2 g).comp Q.subtypeL
  let κ : ℝ → ℝ := fun t => min (max t 0) 1
  have hκ : LipschitzWith 1 κ := (LipschitzWith.id.max_const 0).min_const 1
  have hκ0 : κ 0 = 0 := by simp only [κ, max_self, min_eq_left zero_le_one]
  have hplus0 : (fun t : ℝ => max t 0) 0 = 0 := max_self 0
  have hp (a : Q) : ∃ b : Q, j b = Lp.posPart (j a) ∧
      scalarMinimalEnergy g b b ≤ scalarMinimalEnergy g a a := by
    exact native_normal_lift g D (fun t => max t 0) Lp.lipschitzWith_pos_part hplus0
      (fun n => TruncationProof.theta ((n : ℝ) + 1))
      (fun n => TruncationProof.theta_smooth _)
      (fun n => TruncationProof.theta_zero _)
      (fun n => TruncationProof.theta_lipschitz _) TruncationProof.theta_tendsto a
  have hc (a : Q) : ∃ b : Q, j b = hκ.compLp hκ0 (j a) ∧
      scalarMinimalEnergy g b b ≤ scalarMinimalEnergy g a a :=
    native_normal_lift g D κ hκ hκ0
      (fun n => TruncationProof.beta ((n : ℝ) + 1))
      (fun n => TruncationProof.beta_smooth _)
      (fun n => TruncationProof.beta_zero _)
      (fun n => TruncationProof.beta_lipschitz _) TruncationProof.beta_tendsto a
  choose P hP hPE using hp
  choose C hC hCE using hc
  have hinj : Function.Injective j := scalarRelativeFormDomain_scalarH1ToL2_injective g D
  have hPraw (a : Q) : ∀ᵐ x ∂μ, j (P a) x = max (j a x) 0 := by
    rw [hP]
    exact Lp.coeFn_posPart _
  have hCraw (a : Q) : ∀ᵐ x ∂μ, j (C a) x = κ (j a x) := by
    rw [hC]
    exact hκ.coeFn_compLp hκ0 _
  have hb (t : ℝ) : 0 ≤ κ t ∧ κ t ≤ 1 :=
    ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
  have hPnorm (a : Q) : ‖j (P a)‖ ≤ ‖j a‖ := by
    rw [hP]
    simpa only [Lp.posPart, NNReal.coe_one, one_mul] using
      Lp.lipschitzWith_pos_part.norm_compLp_le hplus0 (j a)
  have hCnorm (a : Q) : ‖j (C a)‖ ≤ ‖j a‖ := by
    rw [hC]
    simpa only [NNReal.coe_one, one_mul] using hκ.norm_compLp_le hκ0 (j a)
  have hnorm (b a : Q) (he : scalarMinimalEnergy g b b ≤ scalarMinimalEnergy g a a)
      (hm : ‖j b‖ ≤ ‖j a‖) : ‖b‖ ≤ ‖a‖ := by
    have ha := norm_scalarH1ToL2_sq_add_scalarMinimalEnergy g a
    have hb := norm_scalarH1ToL2_sq_add_scalarMinimalEnergy g b
    change ‖j a‖ ^ 2 + scalarMinimalEnergy g a a = ‖a‖ ^ 2 at ha
    change ‖j b‖ ^ 2 + scalarMinimalEnergy g b b = ‖b‖ ^ 2 at hb
    nlinarith [norm_nonneg (j a), norm_nonneg (j b), norm_nonneg a, norm_nonneg b]
  have heq (a b : Q) (h : ∀ᵐ x ∂μ, j a x = j b x) : a = b := hinj (Lp.ext h)
  refine ⟨P, C, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply hinj
    rw [hP, map_zero]
    exact LipschitzWith.compLp_zero _ _
  · apply hinj
    rw [hC, map_zero]
    exact LipschitzWith.compLp_zero _ _
  · intro a
    refine ⟨hP a, hC a, ?_, ?_, ?_, scalarMinimalEnergy_nonneg g _, hPE a,
      scalarMinimalEnergy_nonneg g _, hCE a, hPnorm a, hCnorm a,
      hnorm _ _ (hPE a) (hPnorm a), hnorm _ _ (hCE a) (hCnorm a), ?_, ?_⟩
    · filter_upwards [hPraw a, hCraw a] with x hx hy
      exact ⟨hx, hy⟩
    · filter_upwards [hPraw a, hCraw a] with x hx hy
      rw [hx, hy]
      exact ⟨le_max_right _ _, (hb _).1, (hb _).2⟩
    · filter_upwards [relative_ae_zero g D a, relative_ae_zero g D (P a),
        relative_ae_zero g D (C a)] with x hx hy hz
      exact fun hn => ⟨hx hn, hy hn, hz hn⟩
    · intro b hb
      exact scalarH1ToL2_injective g (hb.trans (hP a).symm)
    · intro b hb
      exact scalarH1ToL2_injective g (hb.trans (hC a).symm)
  · intro a b
    rw [hP, hP, hC, hC]
    exact ⟨by simpa only [Lp.posPart, NNReal.coe_one, one_mul] using
      Lp.lipschitzWith_pos_part.norm_compLp_sub_le hplus0 (j a) (j b),
      by simpa only [NNReal.coe_one, one_mul] using hκ.norm_compLp_sub_le hκ0 (j a) (j b)⟩
  · intro a
    refine ⟨heq _ _ ?_, heq _ _ ?_, heq _ _ ?_, heq _ _ ?_⟩
    · filter_upwards [hPraw (P a), hPraw a] with x hx hy
      rw [hx, hy, max_eq_left (le_max_right _ _)]
    · filter_upwards [hCraw (C a), hCraw a] with x hx hy
      rw [hx, hy]
      change min (max (κ (j a x)) 0) 1 = κ (j a x)
      rw [max_eq_left (hb _).1, min_eq_left (hb _).2]
    · filter_upwards [hCraw (P a), hPraw a, hCraw a] with x hx hy hz
      rw [hx, hy, hz]
      simp only [κ, max_eq_left (le_max_right _ _)]
    · filter_upwards [hPraw (C a), hCraw a] with x hx hy
      rw [hx, hy, max_eq_left (hb _).1]
  · intro a ha
    apply heq
    filter_upwards [hPraw a, ha] with x hx hpos
    exact hx.trans (max_eq_left hpos)
  · intro a ha
    apply heq
    filter_upwards [hCraw a, ha] with x hx hbound
    have h0 : 0 ≤ j a x := hbound.1
    have h1 : j a x ≤ 1 := hbound.2
    apply hx.trans
    change min (max (j a x) 0) 1 = j a x
    rw [max_eq_left h0, min_eq_left h1]

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
