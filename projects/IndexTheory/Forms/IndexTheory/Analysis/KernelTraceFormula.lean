import IndexTheory.Analysis.KernelHilbertSchmidt
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Trace formula for a composed symmetric kernel

If `k₂(x, z) = ∫ k₁(x, y) ∘ k₁(y, z) dμ(y)` and `k₁(y, x) = k₁(x, y)†`, then `T₂ = T₁ ∘ T₁`,
`tr k₂(x, x) = ∫ Σ_a ‖k₁(x, y)† b_a‖² dμ(y)`, and for any countable Hilbert basis of eigenvectors of
`T₂` with eigenvalues `λᵢ`, `Σᵢ λᵢ = ∫ tr k₂(x, x) dμ(x)`.
-/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped BoundedContinuousFunction ENNReal InnerProductSpace

namespace IndexTheory

namespace KernelOp

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] (μ : Measure X) [IsFiniteMeasure μ]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {k₁ k₂ : X → X → (F →L[ℝ] F)}

omit [BorelSpace X] [SecondCountableTopology X] in
theorem integrable_of_continuous_clm [OpensMeasurableSpace X] {φ : X → (F →L[ℝ] F)}
    (hφ : Continuous φ) : Integrable φ μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (E := F →L[ℝ] F) hφ.continuousOn
  exact Integrable.mono' (integrable_const C) hφ.aestronglyMeasurable
    (Eventually.of_forall fun x => hC x (mem_univ x))

/-- `tr(A A†) = Σ_a ‖A† b_a‖²`. -/
theorem trace_comp_adjoint (A : F →L[ℝ] F) :
    LinearMap.trace ℝ F (A.comp (ContinuousLinearMap.adjoint A)).toLinearMap =
      ∑ a, ‖ContinuousLinearMap.adjoint A (stdOrthonormalBasis ℝ F a)‖ ^ 2 := by
  rw [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ F)]
  refine Finset.sum_congr rfl fun a _ => ?_
  change ⟪stdOrthonormalBasis ℝ F a, A (ContinuousLinearMap.adjoint A (stdOrthonormalBasis ℝ F a))⟫_ℝ = _
  rw [real_inner_comm, ← ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]

omit [SecondCountableTopology X] in
/-- The trace of a Bochner integral of operators. -/
theorem trace_integral {φ : X → (F →L[ℝ] F)} (hφ : Continuous φ) :
    LinearMap.trace ℝ F (∫ y, φ y ∂μ).toLinearMap =
      ∫ y, LinearMap.trace ℝ F (φ y).toLinearMap ∂μ := by
  have hint := integrable_of_continuous_clm μ hφ
  simp only [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ F)]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun a _ => ?_
    change ⟪_, (∫ y, φ y ∂μ) _⟫_ℝ = _
    rw [ContinuousLinearMap.integral_apply hint, ← integral_inner (hint.apply_continuousLinearMap _)]
    rfl
  · intro a _
    exact integrable_of_continuous_real μ ((continuous_const.inner (hφ.clm_apply continuous_const)))

omit [SecondCountableTopology X] in
/-- **Diagonal trace of a composed symmetric kernel.** -/
theorem trace_diag_eq_integral_hsDensity (hk₁ : Continuous fun p : X × X => k₁ p.1 p.2)
    (hcomp : ∀ x z, k₂ x z = ∫ y, (k₁ x y).comp (k₁ y z) ∂μ)
    (hsym : ∀ x y, k₁ y x = ContinuousLinearMap.adjoint (k₁ x y)) (x : X) :
    LinearMap.trace ℝ F (k₂ x x).toLinearMap = ∫ y, hsDensity k₁ x y ∂μ := by
  have hφ : Continuous fun y => (k₁ x y).comp (k₁ y x) :=
    (hk₁.comp (continuous_const.prodMk continuous_id : Continuous fun y : X => (x, y))).clm_comp
      (hk₁.comp (continuous_id.prodMk continuous_const : Continuous fun y : X => (y, x)))
  rw [hcomp, trace_integral μ hφ]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [hsym x y, hsDensity]
  exact trace_comp_adjoint _

/-- Kernel composition gives operator composition: `T₂ = T₁ ∘ T₁` at the level of bounded continuous
representatives. -/
theorem kApplyCLM_comp (hk₁ : Continuous fun p : X × X => k₁ p.1 p.2)
    (hk₂ : Continuous fun p : X × X => k₂ p.1 p.2)
    (hcomp : ∀ x z, k₂ x z = ∫ y, (k₁ x y).comp (k₁ y z) ∂μ) (f : Lp F 2 μ) :
    kApplyCLM μ hk₁ (kernelOp μ hk₁ f) = kApplyCLM μ hk₂ f := by
  ext x
  rw [kApplyCLM_apply, kApplyCLM_apply]
  have h1 : ∫ y, k₁ x y (kernelOp μ hk₁ f y) ∂μ = ∫ y, k₁ x y (∫ z, k₁ y z (f z) ∂μ) ∂μ :=
    integral_congr_ae ((kernelOp_ae μ hk₁ f).mono fun y hy => by beta_reduce at hy ⊢; rw [hy])
  have hf1 : Integrable (fun z => ‖f z‖) μ := ((Lp.memLp f).integrable (by norm_num)).norm
  have hint : Integrable (fun p : X × X => k₁ x p.1 (k₁ p.1 p.2 (f p.2))) (μ.prod μ) := by
    have hprod : Integrable (fun p : X × X => (1 : ℝ) * ‖f p.2‖) (μ.prod μ) :=
      (integrable_const (1 : ℝ)).mul_prod hf1
    have hev : Continuous fun q : ((F →L[ℝ] F) × (F →L[ℝ] F)) × F => q.1.1 (q.1.2 q.2) :=
      continuous_fst.fst.clm_apply (continuous_fst.snd.clm_apply continuous_snd)
    have hmeas : AEStronglyMeasurable (fun p : X × X => k₁ x p.1 (k₁ p.1 p.2 (f p.2))) (μ.prod μ) :=
      hev.comp_aestronglyMeasurable
        ((((hk₁.comp (continuous_const.prodMk continuous_fst : Continuous fun p : X × X => (x, p.1))).aestronglyMeasurable).prodMk
          hk₁.aestronglyMeasurable).prodMk (Lp.aestronglyMeasurable f).comp_snd)
    refine Integrable.mono' (hprod.const_mul (kBound hk₁ * kBound hk₁)) hmeas
      (Eventually.of_forall fun p => ?_)
    calc ‖k₁ x p.1 (k₁ p.1 p.2 (f p.2))‖ ≤ kBound hk₁ * (kBound hk₁ * ‖f p.2‖) :=
          ((k₁ x p.1).le_opNorm _).trans (mul_le_mul (norm_le_kBound hk₁ _ _)
            (((k₁ p.1 p.2).le_opNorm _).trans (mul_le_mul_of_nonneg_right (norm_le_kBound hk₁ _ _)
              (norm_nonneg _))) (norm_nonneg _) (kBound_nonneg hk₁))
      _ = kBound hk₁ * kBound hk₁ * (1 * ‖f p.2‖) := by ring
  rw [h1]
  have h2 : ∀ y, k₁ x y (∫ z, k₁ y z (f z) ∂μ) = ∫ z, k₁ x y (k₁ y z (f z)) ∂μ := fun y =>
    ((k₁ x y).integral_comp_comm (integrable_kernel_apply μ hk₁ f y)).symm
  simp only [h2]
  rw [integral_integral_swap hint]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  beta_reduce
  have hφ : Continuous fun y => (k₁ x y).comp (k₁ y z) :=
    (hk₁.comp (continuous_const.prodMk continuous_id : Continuous fun y : X => (x, y))).clm_comp
      (hk₁.comp (continuous_id.prodMk continuous_const : Continuous fun y : X => (y, z)))
  rw [hcomp x z, ContinuousLinearMap.integral_apply (integrable_of_continuous_clm μ hφ)]
  rfl

/-- `T₂ = T₁ ∘ T₁`. -/
theorem kernelOp_comp (hk₁ : Continuous fun p : X × X => k₁ p.1 p.2)
    (hk₂ : Continuous fun p : X × X => k₂ p.1 p.2)
    (hcomp : ∀ x z, k₂ x z = ∫ y, (k₁ x y).comp (k₁ y z) ∂μ) :
    kernelOp μ hk₂ = (kernelOp μ hk₁).comp (kernelOp μ hk₁) := by
  ext1 f
  change BoundedContinuousFunction.toLp (E := F) 2 μ ℝ (kApplyCLM μ hk₂ f) =
    BoundedContinuousFunction.toLp (E := F) 2 μ ℝ (kApplyCLM μ hk₁ (kernelOp μ hk₁ f))
  rw [kApplyCLM_comp μ hk₁ hk₂ hcomp]

/-- **Trace formula.** For a countable Hilbert basis of eigenvectors of `T₂`, the eigenvalues sum to
`∫ tr k₂(x, x) dμ(x)`. -/
theorem hasSum_eigenvalues_eq_integral_trace (hk₁ : Continuous fun p : X × X => k₁ p.1 p.2)
    (hk₂ : Continuous fun p : X × X => k₂ p.1 p.2)
    (hcomp : ∀ x z, k₂ x z = ∫ y, (k₁ x y).comp (k₁ y z) ∂μ)
    (hsym : ∀ x y, k₁ y x = ContinuousLinearMap.adjoint (k₁ x y))
    {ι : Type*} [Countable ι] (e : HilbertBasis ι ℝ (Lp F 2 μ)) (lam : ι → ℝ)
    (heig : ∀ i, kernelOp μ hk₂ (e i) = lam i • e i) :
    HasSum lam (∫ x, LinearMap.trace ℝ F (k₂ x x).toLinearMap ∂μ) := by
  have hlam : ∀ i, lam i = ‖kernelOp μ hk₁ (e i)‖ ^ 2 := by
    intro i
    have h1 : ⟪kernelOp μ hk₂ (e i), e i⟫_ℝ = lam i := by
      rw [heig, real_inner_smul_left, real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow,
        mul_one]
    rw [← h1, kernelOp_comp μ hk₁ hk₂ hcomp, ContinuousLinearMap.comp_apply,
      ← real_inner_self_eq_norm_sq]
    exact kernelOp_isSymmetric μ hk₁ hsym _ _
  have hHS := hasSum_norm_sq_kernelOp μ hk₁ e
  simp only [← hlam] at hHS
  convert hHS using 1
  exact integral_congr_ae (Eventually.of_forall fun x =>
    trace_diag_eq_integral_hsDensity μ hk₁ hcomp hsym x)

/-- **Basis-independent trace formula.** For any countable Hilbert basis `(eᵢ)`,
`Σᵢ ⟪T₂ eᵢ, eᵢ⟫ = ∫ tr k₂(x, x) dμ(x)`. -/
theorem hasSum_inner_eq_integral_trace (hk₁ : Continuous fun p : X × X => k₁ p.1 p.2)
    (hk₂ : Continuous fun p : X × X => k₂ p.1 p.2)
    (hcomp : ∀ x z, k₂ x z = ∫ y, (k₁ x y).comp (k₁ y z) ∂μ)
    (hsym : ∀ x y, k₁ y x = ContinuousLinearMap.adjoint (k₁ x y))
    {ι : Type*} [Countable ι] (e : HilbertBasis ι ℝ (Lp F 2 μ)) :
    HasSum (fun i => ⟪kernelOp μ hk₂ (e i), e i⟫_ℝ)
      (∫ x, LinearMap.trace ℝ F (k₂ x x).toLinearMap ∂μ) := by
  have hlam : ∀ i, ⟪kernelOp μ hk₂ (e i), e i⟫_ℝ = ‖kernelOp μ hk₁ (e i)‖ ^ 2 := by
    intro i
    rw [kernelOp_comp μ hk₁ hk₂ hcomp, ContinuousLinearMap.comp_apply,
      ← real_inner_self_eq_norm_sq]
    exact kernelOp_isSymmetric μ hk₁ hsym _ _
  have hHS := hasSum_norm_sq_kernelOp μ hk₁ e
  simp only [← hlam] at hHS
  convert hHS using 1
  exact integral_congr_ae (Eventually.of_forall fun x =>
    trace_diag_eq_integral_hsDensity μ hk₁ hcomp hsym x)

/-- `T₂ = T₁²` is a positive operator: `0 ≤ ⟪T₂ f, f⟫`. -/
theorem inner_kernelOp_self_nonneg (hk₁ : Continuous fun p : X × X => k₁ p.1 p.2)
    (hk₂ : Continuous fun p : X × X => k₂ p.1 p.2)
    (hcomp : ∀ x z, k₂ x z = ∫ y, (k₁ x y).comp (k₁ y z) ∂μ)
    (hsym : ∀ x y, k₁ y x = ContinuousLinearMap.adjoint (k₁ x y)) (f : Lp F 2 μ) :
    0 ≤ ⟪kernelOp μ hk₂ f, f⟫_ℝ := by
  rw [kernelOp_comp μ hk₁ hk₂ hcomp, ContinuousLinearMap.comp_apply]
  have h : ⟪kernelOp μ hk₁ (kernelOp μ hk₁ f), f⟫_ℝ = ⟪kernelOp μ hk₁ f, kernelOp μ hk₁ f⟫_ℝ :=
    kernelOp_isSymmetric μ hk₁ hsym _ _
  rw [h]
  exact real_inner_self_nonneg

end KernelOp

end IndexTheory
