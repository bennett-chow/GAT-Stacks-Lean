import IndexTheory.Analysis.KernelOperatorL2
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The Hilbert–Schmidt identity for integral operators with continuous kernels

For a Hilbert basis `(eᵢ)` of `L²(X; F)` (countable index) and an orthonormal basis `(b_a)` of `F`,
`Σᵢ ‖T eᵢ‖² = ∫∫ Σ_a ‖k(x, y)† b_a‖² dμ(y) dμ(x)`.
-/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped BoundedContinuousFunction ENNReal InnerProductSpace

namespace IndexTheory

namespace KernelOp

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] (μ : Measure X) [IsFiniteMeasure μ]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {k : X → X → (F →L[ℝ] F)}

/-- The adjoint column `y ↦ k(x, y)† v`, as a bounded continuous function. -/
def adjCol (hk : Continuous fun p : X × X => k p.1 p.2) (x : X) (v : F) : X →ᵇ F :=
  BoundedContinuousFunction.mkOfCompact ⟨fun y => ContinuousLinearMap.adjoint (k x y) v,
    ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := F) (F := F)).continuous.comp
      (hk.comp (continuous_const.prodMk continuous_id : Continuous fun y : X => (x, y)))).clm_apply
      continuous_const⟩

/-- The adjoint column in `L²`. -/
def adjColL2 (hk : Continuous fun p : X × X => k p.1 p.2) (x : X) (v : F) : Lp F 2 μ :=
  BoundedContinuousFunction.toLp (E := F) 2 μ ℝ (adjCol hk x v)

/-- `⟪f, k(x, ·)† v⟫_{L²} = ⟪(T f)(x), v⟫`. -/
theorem inner_adjColL2 (hk : Continuous fun p : X × X => k p.1 p.2) (f : Lp F 2 μ) (x : X)
    (v : F) : ⟪f, adjColL2 μ hk x v⟫_ℝ = ⟪kApplyCLM μ hk f x, v⟫_ℝ := by
  rw [MeasureTheory.L2.inner_def, kApplyCLM_apply, real_inner_comm,
    ← integral_inner (integrable_kernel_apply μ hk f x)]
  refine integral_congr_ae ((BoundedContinuousFunction.coeFn_toLp 2 μ ℝ (adjCol hk x v)).mono
    fun y hy => ?_)
  beta_reduce
  rw [adjColL2, hy]
  change ⟪f y, ContinuousLinearMap.adjoint (k x y) v⟫_ℝ = ⟪v, k x y (f y)⟫_ℝ
  rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]

/-- `‖T f‖² = ∫ ‖(T f)(x)‖²`. -/
theorem norm_sq_kernelOp (hk : Continuous fun p : X × X => k p.1 p.2) (f : Lp F 2 μ) :
    ‖kernelOp μ hk f‖ ^ 2 = ∫ x, ‖kApplyCLM μ hk f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ((kernelOp_ae μ hk f).mono fun x hx => ?_)
  beta_reduce at hx ⊢
  rw [hx, real_inner_self_eq_norm_sq]
  rfl

omit [SecondCountableTopology X] in
/-- `‖k(x, ·)† v‖²_{L²} = ∫ ‖k(x, y)† v‖² dμ(y)`. -/
theorem norm_sq_adjColL2 (hk : Continuous fun p : X × X => k p.1 p.2) (x : X) (v : F) :
    ‖adjColL2 μ hk x v‖ ^ 2 = ∫ y, ‖ContinuousLinearMap.adjoint (k x y) v‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ((BoundedContinuousFunction.coeFn_toLp 2 μ ℝ (adjCol hk x v)).mono
    fun y hy => ?_)
  beta_reduce
  rw [adjColL2, hy, real_inner_self_eq_norm_sq]
  rfl

/-- The Hilbert–Schmidt density `Σ_a ‖k(x, y)† b_a‖²` for the standard orthonormal basis of `F`. -/
def hsDensity (k : X → X → (F →L[ℝ] F)) (x y : X) : ℝ :=
  ∑ a, ‖ContinuousLinearMap.adjoint (k x y) (stdOrthonormalBasis ℝ F a)‖ ^ 2

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem continuous_hsDensity (hk : Continuous fun p : X × X => k p.1 p.2) :
    Continuous fun p : X × X => hsDensity k p.1 p.2 :=
  continuous_finsetSum _ fun _ _ =>
    (((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := F) (F := F)).continuous.comp hk).clm_apply
      continuous_const).norm.pow 2

/-- Pointwise Parseval in the fibre: `‖(T f)(x)‖² = Σ_a ⟪f, k(x, ·)† b_a⟫²`. -/
theorem norm_sq_kApply_eq (hk : Continuous fun p : X × X => k p.1 p.2) (f : Lp F 2 μ) (x : X) :
    ‖kApplyCLM μ hk f x‖ ^ 2 =
      ∑ a, ⟪f, adjColL2 μ hk x (stdOrthonormalBasis ℝ F a)⟫_ℝ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← (stdOrthonormalBasis ℝ F).sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [inner_adjColL2, real_inner_comm (stdOrthonormalBasis ℝ F a), sq]

omit [BorelSpace X] [SecondCountableTopology X] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] in
theorem integrable_of_continuous_real [OpensMeasurableSpace X] {f : X → ℝ} (hf : Continuous f) :
    Integrable f μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.mono' (integrable_const C) hf.aestronglyMeasurable
    (Eventually.of_forall fun x => hC x (mem_univ x))

theorem continuous_integral_hsDensity (hk : Continuous fun p : X × X => k p.1 p.2) :
    Continuous fun x => ∫ y, hsDensity k x y ∂μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (continuous_hsDensity hk).continuousOn
  refine continuous_of_dominated (bound := fun _ => C) (fun x => ?_) (fun x => ?_)
    (integrable_const C) (Eventually.of_forall fun y => ?_)
  · exact ((continuous_hsDensity hk).comp (continuous_const.prodMk continuous_id :
      Continuous fun y : X => (x, y))).aestronglyMeasurable
  · exact Eventually.of_forall fun y => hC (x, y) (mem_univ _)
  · exact (continuous_hsDensity hk).comp (f := fun x : X => (x, y))
      (continuous_id.prodMk continuous_const)

/-- **The Hilbert–Schmidt identity.** For a countable Hilbert basis `(eᵢ)` of `L²(X; F)`,
`Σᵢ ‖T eᵢ‖² = ∫∫ Σ_a ‖k(x, y)† b_a‖² dμ(y) dμ(x)`. -/
theorem hasSum_norm_sq_kernelOp (hk : Continuous fun p : X × X => k p.1 p.2) {ι : Type*}
    [Countable ι] (e : HilbertBasis ι ℝ (Lp F 2 μ)) :
    HasSum (fun i => ‖kernelOp μ hk (e i)‖ ^ 2) (∫ x, ∫ y, hsDensity k x y ∂μ ∂μ) := by
  set b := stdOrthonormalBasis ℝ F
  set g : ι → X → ℝ := fun i x => ∑ a, ⟪e i, adjColL2 μ hk x (b a)⟫_ℝ ^ 2 with hgdef
  set G : X → ℝ := fun x => ∫ y, hsDensity k x y ∂μ with hGdef
  have hg0 : ∀ i x, 0 ≤ g i x := fun i x => Finset.sum_nonneg fun a _ => sq_nonneg _
  have hgeq : ∀ i, g i = fun x => ‖kApplyCLM μ hk (e i) x‖ ^ 2 := by
    intro i; ext x; rw [norm_sq_kApply_eq]
  have hgc : ∀ i, Continuous (g i) := by
    intro i; rw [hgeq i]; exact ((kApplyCLM μ hk (e i)).continuous).norm.pow 2
  have hgi : ∀ i, ‖kernelOp μ hk (e i)‖ ^ 2 = ∫ x, g i x ∂μ := by
    intro i; rw [norm_sq_kernelOp, hgeq i]
  have hGc : Continuous G := continuous_integral_hsDensity μ hk
  -- Parseval in `L²` for each column
  have hpars : ∀ x, HasSum (fun i => g i x) (G x) := by
    intro x
    have hG : G x = ∑ a, ‖adjColL2 μ hk x (b a)‖ ^ 2 := by
      simp only [hGdef, hsDensity]
      rw [integral_finsetSum]
      · exact Finset.sum_congr rfl fun a _ => (norm_sq_adjColL2 μ hk x (b a)).symm
      · intro a _
        exact integrable_of_continuous_real μ
          ((((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := F) (F := F)).continuous.comp
            (hk.comp (continuous_const.prodMk continuous_id : Continuous fun y : X => (x, y)))).clm_apply
              continuous_const).norm.pow 2)
    rw [hG]
    refine hasSum_sum fun a _ => ?_
    have h := e.hasSum_inner_mul_inner (adjColL2 μ hk x (b a)) (adjColL2 μ hk x (b a))
    rw [real_inner_self_eq_norm_sq] at h
    convert h using 1
    ext i
    rw [real_inner_comm, sq]
  have hsum : Summable fun i => ∫ x, g i x ∂μ := by
    refine summable_of_sum_le (c := ∫ x, G x ∂μ) (fun i => integral_nonneg (hg0 i)) fun s => ?_
    rw [← integral_finsetSum _ fun i _ => integrable_of_continuous_real μ (hgc i)]
    exact integral_mono (integrable_finsetSum _ fun i _ => integrable_of_continuous_real μ (hgc i))
      (integrable_of_continuous_real μ hGc)
      (fun x => sum_le_hasSum s (fun i _ => hg0 i x) (hpars x))
  have htsum : ∑' i, ∫ x, g i x ∂μ = ∫ x, G x ∂μ := by
    rw [← integral_tsum (fun i => (hgc i).aestronglyMeasurable)]
    · exact integral_congr_ae (Eventually.of_forall fun x => (hpars x).tsum_eq)
    · have h1 : ∀ i, ∫⁻ x, ‖g i x‖ₑ ∂μ = ENNReal.ofReal (∫ x, g i x ∂μ) := by
        intro i
        rw [ofReal_integral_eq_lintegral_ofReal (integrable_of_continuous_real μ (hgc i))
          (Eventually.of_forall (hg0 i))]
        exact lintegral_congr fun x => Real.enorm_eq_ofReal (hg0 i x)
      simp only [h1]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg (hg0 i)) hsum]
      exact ENNReal.ofReal_ne_top
  simp only [hgi]
  rw [← htsum]
  exact hsum.hasSum

end KernelOp

end IndexTheory
