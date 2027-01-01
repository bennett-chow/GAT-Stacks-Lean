import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Integral operators with continuous kernels on `L²`

`X` compact with a finite Borel measure `μ`, `F` a finite-dimensional real inner product space.
A continuous kernel `k : X → X → (F →L F)` defines the bounded operator
`(T f)(x) = ∫ k(x, y) f(y) dμ(y)` on `L²(X; F)`, which factors through the bounded continuous
functions and is compact (Arzelà–Ascoli).
-/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped BoundedContinuousFunction ENNReal

namespace IndexTheory

namespace KernelOp

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] (μ : Measure X) [IsFiniteMeasure μ]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

omit [TopologicalSpace X] [CompactSpace X] [BorelSpace X] [SecondCountableTopology X]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] in
/-- `L¹ ≤ μ(X)^{1/2} L²`. -/
theorem integral_norm_le (f : Lp F 2 μ) :
    ∫ y, ‖f y‖ ∂μ ≤ (μ.real univ) ^ (1 / 2 : ℝ) * ‖f‖ := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ) (p := 1) (q := 2) (by norm_num)
    (Lp.aestronglyMeasurable f)
  have hfin : eLpNorm f 2 μ ≠ ∞ := (Lp.memLp f).eLpNorm_ne_top
  have hμ : μ univ ≠ ∞ := measure_ne_top μ univ
  rw [integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable f), ← eLpNorm_one_eq_lintegral_enorm,
    Lp.norm_def]
  have h2 : (eLpNorm (⇑f) 1 μ).toReal ≤ (eLpNorm f 2 μ * μ univ ^ (1 / (1 : ℝ≥0∞).toReal -
      1 / (2 : ℝ≥0∞).toReal)).toReal :=
    ENNReal.toReal_mono (ENNReal.mul_ne_top hfin (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hμ)) h
  refine h2.trans (le_of_eq ?_)
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, mul_comm]
  norm_num
  left
  rfl
  exact Lp.aestronglyMeasurable f

variable {k : X → X → (F →L[ℝ] F)}

/-- The integral `x ↦ ∫ k(x, y) f(y) dμ(y)` as a bounded continuous function. -/
def kApply (hk : Continuous fun p : X × X => k p.1 p.2) (f : Lp F 2 μ) : X →ᵇ F :=
  BoundedContinuousFunction.mkOfCompact ⟨fun x => ∫ y, k x y (f y) ∂μ, by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (E := F →L[ℝ] F) hk.continuousOn
    refine continuous_of_dominated (bound := fun y => C * ‖f y‖) (fun x => ?_) (fun x => ?_)
      (((Lp.memLp f).integrable (by norm_num)).norm.const_mul C) ?_
    · have hg : Continuous fun p : (F →L[ℝ] F) × F => p.1 p.2 :=
        continuous_fst.clm_apply continuous_snd
      exact hg.comp_aestronglyMeasurable
        ((hk.comp (continuous_const.prodMk continuous_id :
          Continuous fun y : X => (x, y))).aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable f))
    · exact Eventually.of_forall fun y => ((k x y).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hC (x, y) (mem_univ _)) (norm_nonneg _))
    · exact Eventually.of_forall fun y =>
        (hk.comp (continuous_id.prodMk continuous_const)).clm_apply continuous_const⟩

theorem kApply_apply (hk : Continuous fun p : X × X => k p.1 p.2) (f : Lp F 2 μ) (x : X) :
    kApply μ hk f x = ∫ y, k x y (f y) ∂μ := rfl

/-- A uniform bound for the kernel. -/
def kBound (hk : Continuous fun p : X × X => k p.1 p.2) : ℝ :=
  max (Classical.choose (isCompact_univ.exists_bound_of_continuousOn (E := F →L[ℝ] F)
    hk.continuousOn)) 0

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [FiniteDimensional ℝ F] in
theorem kBound_nonneg (hk : Continuous fun p : X × X => k p.1 p.2) : 0 ≤ kBound hk :=
  le_max_right _ _

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [FiniteDimensional ℝ F] in
theorem norm_le_kBound (hk : Continuous fun p : X × X => k p.1 p.2) (x y : X) :
    ‖k x y‖ ≤ kBound hk :=
  (Classical.choose_spec (isCompact_univ.exists_bound_of_continuousOn (E := F →L[ℝ] F)
    hk.continuousOn) (x, y) (mem_univ _)).trans (le_max_left _ _)

omit [SecondCountableTopology X] in
theorem integrable_kernel_apply (hk : Continuous fun p : X × X => k p.1 p.2) (f : Lp F 2 μ)
    (x : X) : Integrable (fun y => k x y (f y)) μ := by
  have hg : Continuous fun p : (F →L[ℝ] F) × F => p.1 p.2 := continuous_fst.clm_apply continuous_snd
  refine Integrable.mono' (((Lp.memLp f).integrable (by norm_num)).norm.const_mul (kBound hk))
    (hg.comp_aestronglyMeasurable ((hk.comp (continuous_const.prodMk continuous_id :
      Continuous fun y : X => (x, y))).aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable f)))
    (Eventually.of_forall fun y => ((k x y).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (norm_le_kBound hk x y) (norm_nonneg _)))

theorem norm_kApply_le (hk : Continuous fun p : X × X => k p.1 p.2) (f : Lp F 2 μ) :
    ‖kApply μ hk f‖ ≤ kBound hk * (μ.real univ) ^ (1 / 2 : ℝ) * ‖f‖ := by
  refine (BoundedContinuousFunction.norm_le (by
    have := kBound_nonneg hk; positivity)).mpr fun x => ?_
  rw [kApply_apply]
  calc ‖∫ y, k x y (f y) ∂μ‖ ≤ ∫ y, kBound hk * ‖f y‖ ∂μ :=
        norm_integral_le_of_norm_le (((Lp.memLp f).integrable (by norm_num)).norm.const_mul _)
          (Eventually.of_forall fun y => ((k x y).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (norm_le_kBound hk x y) (norm_nonneg _)))
    _ = kBound hk * ∫ y, ‖f y‖ ∂μ := integral_const_mul _ _
    _ ≤ kBound hk * ((μ.real univ) ^ (1 / 2 : ℝ) * ‖f‖) :=
        mul_le_mul_of_nonneg_left (integral_norm_le μ f) (kBound_nonneg hk)
    _ = _ := by ring

/-- The integral operator into bounded continuous functions. -/
def kApplyCLM (hk : Continuous fun p : X × X => k p.1 p.2) : Lp F 2 μ →L[ℝ] (X →ᵇ F) :=
  LinearMap.mkContinuous
    { toFun := kApply μ hk
      map_add' := fun f g => by
        ext x
        rw [BoundedContinuousFunction.add_apply, kApply_apply, kApply_apply, kApply_apply,
          ← integral_add (integrable_kernel_apply μ hk f x) (integrable_kernel_apply μ hk g x)]
        refine integral_congr_ae ((Lp.coeFn_add f g).mono fun y hy => ?_)
        simp only [hy, Pi.add_apply, map_add]
      map_smul' := fun c f => by
        ext x
        rw [BoundedContinuousFunction.smul_apply, kApply_apply, kApply_apply, RingHom.id_apply,
          ← integral_smul]
        refine integral_congr_ae ((Lp.coeFn_smul c f).mono fun y hy => ?_)
        simp only [hy, Pi.smul_apply, map_smul] }
    (kBound hk * (μ.real univ) ^ (1 / 2 : ℝ)) (norm_kApply_le μ hk)

theorem kApplyCLM_apply (hk : Continuous fun p : X × X => k p.1 p.2) (f : Lp F 2 μ) (x : X) :
    kApplyCLM μ hk f x = ∫ y, k x y (f y) ∂μ := rfl

/-- **The integral operator** `(T f)(x) = ∫ k(x, y) f(y) dμ(y)` on `L²(X; F)`. -/
def kernelOp (hk : Continuous fun p : X × X => k p.1 p.2) : Lp F 2 μ →L[ℝ] Lp F 2 μ :=
  (BoundedContinuousFunction.toLp (E := F) 2 μ ℝ).comp (kApplyCLM μ hk)

theorem kernelOp_ae (hk : Continuous fun p : X × X => k p.1 p.2) (f : Lp F 2 μ) :
    kernelOp μ hk f =ᵐ[μ] fun x => ∫ y, k x y (f y) ∂μ :=
  BoundedContinuousFunction.coeFn_toLp 2 μ ℝ (kApplyCLM μ hk f)

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [FiniteDimensional ℝ F] in
/-- The kernel is uniformly continuous in the first variable (tube lemma). -/
theorem eventually_dist_kernel_lt (hk : Continuous fun p : X × X => k p.1 p.2) (x₀ : X) {δ : ℝ}
    (hδ : 0 < δ) : ∀ᶠ x in 𝓝 x₀, ∀ y ∈ (univ : Set X), dist (k x y) (k x₀ y) < δ := by
  refine isCompact_univ.eventually_forall_of_forall_eventually
    (P := fun x y => dist (k x y) (k x₀ y) < δ) fun y _ => ?_
  have hf : ContinuousAt (fun q : X × X => k q.1 q.2) (x₀, y) := hk.continuousAt
  have hg : ContinuousAt (fun q : X × X => k x₀ q.2) (x₀, y) :=
    (hk.comp (continuous_const.prodMk continuous_snd)).continuousAt
  have h1 := Metric.tendsto_nhds.mp hf (δ / 2) (by linarith)
  have h2 := Metric.tendsto_nhds.mp hg (δ / 2) (by linarith)
  filter_upwards [h1, h2] with z hz1 hz2
  calc dist (k z.1 z.2) (k x₀ z.2) ≤ dist (k z.1 z.2) (k x₀ y) + dist (k x₀ z.2) (k x₀ y) :=
        dist_triangle_right _ _ _
    _ < δ / 2 + δ / 2 := add_lt_add hz1 hz2
    _ = δ := by ring

/-- **The integral operator into bounded continuous functions is compact** (Arzelà–Ascoli). -/
theorem isCompactOperator_kApplyCLM (hk : Continuous fun p : X × X => k p.1 p.2) :
    IsCompactOperator (kApplyCLM μ hk) := by
  set B := kBound hk * (μ.real univ) ^ (1 / 2 : ℝ) with hBdef
  have hB0 : 0 ≤ B := by have := kBound_nonneg hk; positivity
  have hm0 : 0 ≤ (μ.real univ) ^ (1 / 2 : ℝ) := by positivity
  show IsCompactOperator (kApplyCLM μ hk).toLinearMap
  rw [isCompactOperator_iff_isCompact_closure_image_ball (kApplyCLM μ hk).toLinearMap one_pos]
  refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : F) B)
    (isCompact_closedBall _ _) _ ?_ ?_
  · rintro f x ⟨g, hg, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hg' : ‖g‖ ≤ 1 := (mem_ball_zero_iff.mp hg).le
    calc ‖kApplyCLM μ hk g x‖ ≤ ‖kApplyCLM μ hk g‖ := BoundedContinuousFunction.norm_coe_le_norm _ _
      _ ≤ B * ‖g‖ := norm_kApply_le μ hk g
      _ ≤ B * 1 := mul_le_mul_of_nonneg_left hg' hB0
      _ = B := mul_one B
  · intro x₀
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    have hδ : 0 < ε / ((μ.real univ) ^ (1 / 2 : ℝ) + 1) := div_pos hε (by linarith)
    filter_upwards [eventually_dist_kernel_lt hk x₀ hδ] with x hx
    rintro ⟨f, g, hg, rfl⟩
    have hg' : ‖g‖ ≤ 1 := (mem_ball_zero_iff.mp hg).le
    show dist (kApplyCLM μ hk g x₀) (kApplyCLM μ hk g x) < ε
    rw [kApplyCLM_apply, kApplyCLM_apply, dist_eq_norm,
      ← integral_sub (integrable_kernel_apply μ hk g x₀) (integrable_kernel_apply μ hk g x)]
    have hle : ∀ y, ‖k x₀ y (g y) - k x y (g y)‖ ≤
        ε / ((μ.real univ) ^ (1 / 2 : ℝ) + 1) * ‖g y‖ := by
      intro y
      rw [← sub_apply]
      refine ((k x₀ y - k x y).le_opNorm _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [← dist_eq_norm, dist_comm]
      exact (hx y (mem_univ y)).le
    calc ‖∫ y, (k x₀ y (g y) - k x y (g y)) ∂μ‖
        ≤ ∫ y, ε / ((μ.real univ) ^ (1 / 2 : ℝ) + 1) * ‖g y‖ ∂μ :=
          norm_integral_le_of_norm_le (((Lp.memLp g).integrable (by norm_num)).norm.const_mul _)
            (Eventually.of_forall hle)
      _ = ε / ((μ.real univ) ^ (1 / 2 : ℝ) + 1) * ∫ y, ‖g y‖ ∂μ := integral_const_mul _ _
      _ ≤ ε / ((μ.real univ) ^ (1 / 2 : ℝ) + 1) * ((μ.real univ) ^ (1 / 2 : ℝ) * 1) := by
          refine mul_le_mul_of_nonneg_left ((integral_norm_le μ g).trans ?_) hδ.le
          exact mul_le_mul_of_nonneg_left hg' hm0
      _ < ε := by
          rw [mul_one, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
          nlinarith

/-- **Integral operators with continuous kernels are compact on `L²`.** -/
theorem isCompactOperator_kernelOp (hk : Continuous fun p : X × X => k p.1 p.2) :
    IsCompactOperator (kernelOp μ hk) :=
  (isCompactOperator_kApplyCLM μ hk).continuous_comp
    (BoundedContinuousFunction.toLp (E := F) 2 μ ℝ).continuous

open scoped InnerProductSpace

/-- The pairing integrand `(x, y) ↦ ⟪k(x, y) f(y), g(x)⟫` is integrable on `X × X`. -/
theorem integrable_pairing (hk : Continuous fun p : X × X => k p.1 p.2) (f g : Lp F 2 μ) :
    Integrable (fun p : X × X => ⟪k p.1 p.2 (f p.2), g p.1⟫_ℝ) (μ.prod μ) := by
  have hf1 : Integrable (fun y => ‖f y‖) μ := ((Lp.memLp f).integrable (by norm_num)).norm
  have hg1 : Integrable (fun x => ‖g x‖) μ := ((Lp.memLp g).integrable (by norm_num)).norm
  have hprod : Integrable (fun p : X × X => ‖g p.1‖ * ‖f p.2‖) (μ.prod μ) := hg1.mul_prod hf1
  have hev : Continuous fun p : ((F →L[ℝ] F) × F) × F => ⟪p.1.1 p.1.2, p.2⟫_ℝ :=
    (continuous_fst.fst.clm_apply continuous_fst.snd).inner continuous_snd
  have hmeas : AEStronglyMeasurable (fun p : X × X => ⟪k p.1 p.2 (f p.2), g p.1⟫_ℝ) (μ.prod μ) :=
    hev.comp_aestronglyMeasurable ((hk.aestronglyMeasurable.prodMk
      (Lp.aestronglyMeasurable f).comp_snd).prodMk (Lp.aestronglyMeasurable g).comp_fst)
  refine Integrable.mono' (hprod.const_mul (kBound hk)) hmeas (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs]
  calc |⟪k p.1 p.2 (f p.2), g p.1⟫_ℝ| ≤ ‖k p.1 p.2 (f p.2)‖ * ‖g p.1‖ := abs_real_inner_le_norm _ _
    _ ≤ (kBound hk * ‖f p.2‖) * ‖g p.1‖ := mul_le_mul_of_nonneg_right
        (((k p.1 p.2).le_opNorm _).trans (mul_le_mul_of_nonneg_right (norm_le_kBound hk _ _)
          (norm_nonneg _))) (norm_nonneg _)
    _ = kBound hk * (‖g p.1‖ * ‖f p.2‖) := by ring

/-- `⟪T f, g⟫ = ∫∫ ⟪k(x, y) f(y), g(x)⟫`. -/
theorem inner_kernelOp (hk : Continuous fun p : X × X => k p.1 p.2) (f g : Lp F 2 μ) :
    ⟪kernelOp μ hk f, g⟫_ℝ = ∫ x, ∫ y, ⟪k x y (f y), g x⟫_ℝ ∂μ ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ((kernelOp_ae μ hk f).mono fun x hx => ?_)
  beta_reduce at hx ⊢
  rw [hx, real_inner_comm, ← integral_inner (integrable_kernel_apply μ hk f x)]
  exact integral_congr_ae (Eventually.of_forall fun y => real_inner_comm _ _)

/-- **Symmetric kernels give symmetric operators:** if `k(y, x) = k(x, y)*`, then `T` is
symmetric on `L²`. -/
theorem kernelOp_isSymmetric (hk : Continuous fun p : X × X => k p.1 p.2)
    (hsym : ∀ x y, k y x = ContinuousLinearMap.adjoint (k x y)) :
    (kernelOp μ hk : Lp F 2 μ →ₗ[ℝ] Lp F 2 μ).IsSymmetric := by
  intro f g
  change ⟪kernelOp μ hk f, g⟫_ℝ = ⟪f, kernelOp μ hk g⟫_ℝ
  rw [inner_kernelOp, real_inner_comm (kernelOp μ hk g) f, inner_kernelOp]
  rw [integral_integral_swap (integrable_pairing μ hk f g)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  rw [hsym x y, ContinuousLinearMap.adjoint_inner_left, real_inner_comm]

end KernelOp

end IndexTheory
