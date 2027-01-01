/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelFourthMoment
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Vector-valued fourth increment moments of the actual heat probabilities

An orthonormal coordinate expansion and finite-dimensional Cauchy--Schwarz
lift the scalar moment bound to smooth vector-valued observables. In
particular it applies to a smooth embedding of the compact manifold.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open scoped Topology Manifold ContDiff BigOperators ENNReal NNReal
namespace RicciFlow.Analysis.Heat.Evolving

private theorem euclidean_fourth_le_sum {ι : Type*} [Fintype ι]
    (z : EuclideanSpace ℝ ι) :
    ‖z‖ ^ 4 ≤ (Fintype.card ι : ℝ) * ∑ i, ‖z i‖ ^ 4 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun _ => (1 : ℝ)) (fun i => ‖z i‖ ^ 2)
  have he : ‖z‖ ^ 4 = (∑ i, ‖z i‖ ^ 2) ^ 2 := by
    rw [← EuclideanSpace.norm_sq_eq]
    ring
  rw [he]
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, ← pow_mul, Nat.reduceMul] using h

variable {E H M F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Uniform fourth increment moments for a smooth map into any finite-
dimensional real inner-product space, including the zero-dimensional target. -/
theorem exists_uniform_kernel_vector_fourth_increment_moment
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hab : a < b) (ψ : M → F) (hψ : ContMDiff I 𝓘(ℝ, F) ∞ ψ) :
    ∃ C ≥ 0, ∀ s t : ℝ, a ≤ s → s ≤ t → t ≤ b → ∀ x : M,
      (∫ y, ‖ψ y - ψ x‖ ^ 4 ∂conjugateKernelMeasure g K t x s) ≤ C * (t - s) ^ 2 := by
  classical
  let basis := stdOrthonormalBasis ℝ F
  let Ψ : M → EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) := fun x => basis.repr (ψ x)
  have hΨ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ F))) ∞ Ψ :=
    basis.repr.toContinuousLinearEquiv.toContinuousLinearMap.contMDiff.comp hψ
  have hcoord (i : Fin (Module.finrank ℝ F)) :
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => Ψ x i) :=
    (EuclideanSpace.proj i).contMDiff.comp hΨ
  choose C hC hbound using fun i =>
    exists_uniform_kernel_fourth_increment_moment hK hg hab (fun y => Ψ y i) (hcoord i)
  refine ⟨(Module.finrank ℝ F : ℝ) * ∑ i, C i,
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg (fun i _ => hC i)), ?_⟩
  intro s t has hst htb x
  let μ := conjugateKernelMeasure g K t x s
  let : IsProbabilityMeasure μ := hK.isProbabilityMeasure_conjugate has hst htb x
  have hi (i : Fin (Module.finrank ℝ F)) :
      Integrable (fun y => ‖Ψ y i - Ψ x i‖ ^ 4) μ :=
    (((hcoord i).continuous.sub continuous_const).norm.pow 4).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hiF : Integrable (fun y => ‖Ψ y - Ψ x‖ ^ 4) μ :=
    ((hΨ.continuous.sub continuous_const).norm.pow 4).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hnorm (y : M) : ‖ψ y - ψ x‖ ^ 4 = ‖Ψ y - Ψ x‖ ^ 4 := by
    dsimp only [Ψ]
    rw [← map_sub, basis.repr.norm_map]
  calc
    (∫ y, ‖ψ y - ψ x‖ ^ 4 ∂μ) = ∫ y, ‖Ψ y - Ψ x‖ ^ 4 ∂μ :=
      integral_congr_ae (Eventually.of_forall hnorm)
    _ ≤ ∫ y, (Module.finrank ℝ F : ℝ) * ∑ i, ‖Ψ y i - Ψ x i‖ ^ 4 ∂μ := by
      apply integral_mono hiF ((integrable_finsetSum _ (fun i _ => hi i)).const_mul _)
      intro y
      simpa only [Fintype.card_fin, PiLp.sub_apply] using euclidean_fourth_le_sum (Ψ y - Ψ x)
    _ = (Module.finrank ℝ F : ℝ) * ∑ i, ∫ y, ‖Ψ y i - Ψ x i‖ ^ 4 ∂μ := by
      rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi i)]
    _ ≤ (Module.finrank ℝ F : ℝ) * ∑ i, C i * (t - s) ^ 2 := by
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (fun i _ => hbound i s t has hst htb x)) (Nat.cast_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, mul_assoc]

/-- The same actual fourth-moment estimate as a nonnegative integral, in
the real-exponent form used by the Kolmogorov continuity condition. -/
theorem exists_uniform_kernel_vector_fourth_increment_lintegral
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hab : a < b) (ψ : M → F) (hψ : ContMDiff I 𝓘(ℝ, F) ∞ ψ) :
    ∃ C : ℝ≥0, ∀ s t : ℝ, a ≤ s → s ≤ t → t ≤ b → ∀ x : M,
      (∫⁻ y, edist (ψ y) (ψ x) ^ (4 : ℝ) ∂conjugateKernelMeasure g K t x s) ≤
        (C : ℝ≥0∞) * ENNReal.ofReal (t - s) ^ (2 : ℝ) := by
  obtain ⟨C, hC, hb⟩ := exists_uniform_kernel_vector_fourth_increment_moment hK hg hab ψ hψ
  refine ⟨⟨C, hC⟩, ?_⟩
  intro s t has hst htb x
  let μ := conjugateKernelMeasure g K t x s
  let : IsProbabilityMeasure μ := hK.isProbabilityMeasure_conjugate has hst htb x
  have hi : Integrable (fun y => ‖ψ y - ψ x‖ ^ 4) μ :=
    ((hψ.continuous.sub continuous_const).norm.pow 4).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h := ENNReal.ofReal_le_ofReal (hb s t has hst htb x)
  rw [ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall (fun y => pow_nonneg (norm_nonneg _) 4))] at h
  simpa only [ENNReal.rpow_ofNat, edist_dist, dist_eq_norm,
    ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_mul hC,
    ENNReal.ofReal_pow (sub_nonneg.mpr hst), ENNReal.ofReal_eq_coe_nnreal hC, μ] using! h

end RicciFlow.Analysis.Heat.Evolving
