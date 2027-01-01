/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PastKernelLimit
import RicciFlow.Bamler.MetricFlow.GaussianReduction
import RicciFlow.Bamler.MetricFlow.GaussianProfileLimit
/-! # Gaussian regularization with a new terminal time -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.MetricFlow.PastKernelLimit
/-- Paired original-point approximations give Gaussian regularization at the
new terminal time, with the exact positive-parameter factor. No H hypothesis,
nonemptiness, completeness or separability of the new source is required. -/
theorem restrictedGaussianLaw
    {I : Set ℝ} {F : MetricFlow.{u} I} {a : ℝ}
    {X : Type v} [MetricSpace X] [MeasurableSpace X]
    (K : PastKernelLimit F a X) (S : {s : I // (s : ℝ) < a})
    (τ : ℝ≥0) (hτ : 0 < τ) (f : F.Slice S.1 → ℝ)
    (hf : LipschitzWith (NNReal.sqrt τ)⁻¹ f) :
    ∃ g : X → ℝ,
      LipschitzWith (NNReal.sqrt (Real.toNNReal (a - S.1) + τ))⁻¹ g ∧
      ∀ x, (∫ z, gaussianProfile (f z) ∂K.kernel S x) = gaussianProfile (g x) := by
  let u (x : X) := ∫ z, gaussianProfile (f z) ∂K.kernel S x
  have hu (x : X) : u x ∈ Ioo (0 : ℝ) 1 :=
    integral_gaussianProfile_mem_Ioo (K.kernel S x) hf.continuous.measurable
  let g (x : X) := gaussianQuantile ⟨u x, hu x⟩
  refine ⟨g, LipschitzWith.of_dist_le_mul (fun x y => ?_), fun x => ?_⟩
  · obtain ⟨T, haT, p, q, ht, hd, hlim⟩ := K.approximation x y
    have hex (n : ℕ) : ∃ gn : F.Slice (T n) → ℝ,
        LipschitzWith (NNReal.sqrt (Real.toNNReal ((T n : ℝ) - S.1) + τ))⁻¹ gn ∧
        ∀ z, (∫ w, gaussianProfile (f w) ∂F.kernel S.1 (T n)
          (S.property.trans (haT n)).le z) = gaussianProfile (gn z) :=
      F.restrictedGaussianLaw S.1 (T n) (S.property.trans (haT n)) τ hτ f hf
    choose gn hgn hgeq using hex
    let b : BoundedContinuousFunction (F.Slice S.1) ℝ :=
      BoundedContinuousFunction.mkOfBound ⟨fun z => gaussianProfile (f z),
        continuous_gaussianProfile.comp hf.continuous⟩ 1 (fun z w => by
          change dist (gaussianProfile (f z)) (gaussianProfile (f w)) ≤ 1
          rw [Real.dist_eq, abs_le]
          constructor <;> linarith [(gaussianProfile_mem_Ioo (f z)).1,
            (gaussianProfile_mem_Ioo (f z)).2, (gaussianProfile_mem_Ioo (f w)).1,
            (gaussianProfile_mem_Ioo (f w)).2])
    have hval (v : ∀ n, F.Slice (T n)) (z : X)
        (hv : Tendsto (fun n => F.kernelProbability S.1 (T n)
          (S.property.trans (haT n)).le (v n)) atTop
          (𝓝 (K.kernel S z).toProbabilityMeasure)) :
        Tendsto (fun n => gn n (v n)) atTop (𝓝 (g z)) := by
      have htest := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hv b
      have he (n : ℕ) :
          (∫ w, b w ∂(F.kernelProbability S.1 (T n)
            (S.property.trans (haT n)).le (v n) : Measure (F.Slice S.1))) =
            gaussianProfile (gn n (v n)) := hgeq n (v n)
      simp only [he] at htest
      have hprof : Tendsto (fun n => gaussianProfile (gn n (v n))) atTop (𝓝 (u z)) :=
        htest
      have hh : Tendsto (fun n => (⟨gaussianProfile (gn n (v n)),
          gaussianProfile_mem_Ioo _⟩ : Ioo (0 : ℝ) 1)) atTop (𝓝 ⟨u z, hu z⟩) :=
        tendsto_subtype_rng.mpr hprof
      have hq := gaussianProfileOrderIso.symm.continuous.continuousAt.tendsto.comp hh
      change Tendsto (fun n => gaussianQuantile
        ⟨gaussianProfile (gn n (v n)), gaussianProfile_mem_Ioo _⟩) atTop (𝓝 (g z)) at hq
      simpa only [gaussianQuantile_gaussianProfile] using hq
    have hx := hval p x (tendsto_of_wassersteinOnePrimal_tendsto_zero (hlim S).1)
    have hy := hval q y (tendsto_of_wassersteinOnePrimal_tendsto_zero (hlim S).2)
    have hL : Tendsto
        (fun n => (NNReal.sqrt (Real.toNNReal ((T n : ℝ) - S.1) + τ))⁻¹) atTop
        (𝓝 (NNReal.sqrt (Real.toNNReal (a - S.1) + τ))⁻¹) := by
      have hnn := continuous_real_toNNReal.continuousAt.tendsto.comp (ht.sub_const (S.1 : ℝ))
      have hsq := NNReal.continuous_sqrt.continuousAt.tendsto.comp (hnn.add_const τ)
      exact hsq.inv₀ (ne_of_gt (NNReal.sqrt_pos.mpr
        (add_pos_of_nonneg_of_pos zero_le hτ)))
    exact le_of_tendsto_of_tendsto (hx.dist hy)
      ((continuous_subtype_val.continuousAt.tendsto.comp hL).mul hd)
      (Eventually.of_forall (fun n => (hgn n).dist_le_mul (p n) (q n)))
  · exact (gaussianProfile_gaussianQuantile ⟨u x, hu x⟩).symm
end Bamler.MetricFlow.PastKernelLimit
