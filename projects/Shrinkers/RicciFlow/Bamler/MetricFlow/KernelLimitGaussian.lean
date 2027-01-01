/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.KernelLimitComposition
import RicciFlow.Bamler.MetricFlow.GaussianReduction
import RicciFlow.Bamler.MetricFlow.GaussianProfileLimit
/-! # Positive-parameter Gaussian regularization of limiting point kernels
Bounded continuous profiles pass through weak convergence. The inverse profile
and convergence of the time-dependent Lipschitz constant give the exact law.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
/-- Weak limits of isometrically mapped old point kernels satisfy the positive-
parameter Gaussian law with the exact limiting time factor. The limiting time
may equal the terminal time; a positive input parameter keeps the factor finite. -/
theorem restricted_gaussianLaw_of_kernel_limits
    {I : Set ℝ} (F : MetricFlow.{u} I) (T : I) (r : ℕ → I)
    (hrT : ∀ n, r n < T) {a : ℝ}
    (hr : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 a))
    {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (i : ∀ n, F.Slice (r n) → Z) (hi : ∀ n, Isometry (i n))
    (κ : Kernel (F.Slice T) Z) [IsMarkovKernel κ]
    (hκ : ∀ x, Tendsto (fun n =>
      (F.kernelProbability (r n) T (hrT n).le x).map (i n)) atTop
      (𝓝 (κ x).toProbabilityMeasure))
    (τ : ℝ≥0) (hτ : 0 < τ) (f : Z → ℝ) (hf : LipschitzWith (NNReal.sqrt τ)⁻¹ f) :
    ∃ g : F.Slice T → ℝ,
      LipschitzWith (NNReal.sqrt (Real.toNNReal ((T : ℝ) - a) + τ))⁻¹ g ∧
      ∀ x, (∫ z, gaussianProfile (f z) ∂κ x) = gaussianProfile (g x) := by
  have hex (n : ℕ) : ∃ g : F.Slice T → ℝ,
      LipschitzWith (NNReal.sqrt (Real.toNNReal ((T : ℝ) - (r n : ℝ)) + τ))⁻¹ g ∧
      ∀ x, (∫ y, gaussianProfile (f (i n y)) ∂F.kernel (r n) T (hrT n).le x) =
        gaussianProfile (g x) := by
    apply F.restrictedGaussianLaw (r n) T (hrT n) τ hτ (f ∘ i n)
    simpa only [mul_one] using hf.comp (hi n).lipschitzWith
  choose g hg hgeq using hex
  have hL : Tendsto
      (fun n => (NNReal.sqrt (Real.toNNReal ((T : ℝ) - (r n : ℝ)) + τ))⁻¹)
      atTop (𝓝 (NNReal.sqrt (Real.toNNReal ((T : ℝ) - a) + τ))⁻¹) := by
    have hsub := (tendsto_const_nhds (x := (T : ℝ))).sub hr
    have hnn := continuous_real_toNNReal.continuousAt.tendsto.comp hsub
    have hsq := NNReal.continuous_sqrt.continuousAt.tendsto.comp (hnn.add_const τ)
    exact hsq.inv₀ (ne_of_gt (NNReal.sqrt_pos.mpr
      (add_pos_of_nonneg_of_pos zero_le hτ)))
  let u : BoundedContinuousFunction Z ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨fun z => gaussianProfile (f z),
      continuous_gaussianProfile.comp hf.continuous⟩ 1 (fun x y => by
        change dist (gaussianProfile (f x)) (gaussianProfile (f y)) ≤ 1
        rw [Real.dist_eq, abs_le]
        constructor <;> linarith [(gaussianProfile_mem_Ioo (f x)).1,
          (gaussianProfile_mem_Ioo (f x)).2, (gaussianProfile_mem_Ioo (f y)).1,
          (gaussianProfile_mem_Ioo (f y)).2])
  have hprof (x : F.Slice T) : Tendsto (fun n => gaussianProfile (g n x)) atTop
      (𝓝 (∫ z, gaussianProfile (f z) ∂κ x)) := by
    have hh := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hκ x) u
    have he (n : ℕ) :
        (∫ z, u z ∂((F.kernelProbability (r n) T (hrT n).le x).map (i n) : Measure Z)) =
          gaussianProfile (g n x) := by
      rw [ProbabilityMeasure.toMeasure_map]
      rw [integral_map (hi n).continuous.measurable.aemeasurable
        u.continuous.aestronglyMeasurable]
      exact hgeq n x
    simp only [he] at hh
    simpa only [Measure.coe_toProbabilityMeasure, u,
      BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk] using hh
  exact exists_lipschitz_gaussianProfile_limit hL hg
    (fun x => integral_gaussianProfile_mem_Ioo (κ x) hf.continuous.measurable) hprof
end Bamler.MetricFlow
namespace Bamler.MetricFlow
/-- A correctly ordered weak convergence tail suffices for the restricted
Gaussian law at a strictly later terminal time. A further strictly ordered
tail is constructed from convergence of the old times. -/
theorem restricted_gaussianLaw_of_kernel_limit_tail
    {I : Set ℝ} (F : MetricFlow.{u} I) (T : I) (r : ℕ → I)
    {a : ℝ} (haT : a < (T : ℝ))
    (hr : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 a))
    {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (i : ∀ n, F.Slice (r n) → Z) (hi : ∀ n, Isometry (i n))
    (κ : Kernel (F.Slice T) Z) [IsMarkovKernel κ]
    (hκ : ∃ (N : ℕ) (hN : ∀ n, N ≤ n → r n ≤ T), ∀ x,
      Tendsto (fun n =>
        (F.kernelProbability (r (n + N)) T (hN (n + N) (Nat.le_add_left N n)) x).map (i (n + N)))
        atTop (𝓝 (κ x).toProbabilityMeasure))
    (τ : ℝ≥0) (hτ : 0 < τ) (f : Z → ℝ) (hf : LipschitzWith (NNReal.sqrt τ)⁻¹ f) :
    ∃ g : F.Slice T → ℝ,
      LipschitzWith (NNReal.sqrt (Real.toNNReal ((T : ℝ) - a) + τ))⁻¹ g ∧
      ∀ x, (∫ z, gaussianProfile (f z) ∂κ x) = gaussianProfile (g x) := by
  obtain ⟨N, hN, hlim⟩ := hκ
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hr.eventually (gt_mem_nhds haT))
  have hstrict (n : ℕ) : r (n + (N + M)) < T := hM _ (by omega)
  apply F.restricted_gaussianLaw_of_kernel_limits T (fun n => r (n + (N + M))) hstrict
    (hr.comp (tendsto_add_atTop_nat (N + M))) (fun n => i (n + (N + M)))
    (fun n => hi (n + (N + M))) κ (fun x => ?_) τ hτ f hf
  have he (m n : ℕ) (hm : r m ≤ T) (hn : r n ≤ T) (hmn : m = n) :
      (F.kernelProbability (r m) T hm x).map (i m) =
        (F.kernelProbability (r n) T hn x).map (i n) := by
    subst n
    rfl
  exact ((hlim x).comp (tendsto_add_atTop_nat M)).congr
    fun n => he _ _ _ _ (by dsimp; omega)
end Bamler.MetricFlow
