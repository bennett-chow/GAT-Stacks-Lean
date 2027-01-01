/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.SpacetimeTransition
import RicciFlow.Analysis.Heat.Evolving.KernelVectorMoment
/-!
# Uniform fourth moments of the stopped spacetime heat semigroup

A smooth finite-dimensional spatial observable, together with physical time,
has a fourth increment moment bounded by one constant times elapsed time
squared. The clock estimate is uniform even after stopping at the first slice.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open scoped Topology Manifold ContDiff NNReal ENNReal
open RicciFlow.Probability
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Uniform fourth increment moments for time together with any smooth
finite-dimensional spatial observable under the actual spacetime transition. -/
theorem exists_uniform_backwardHeatTransition_fourth_moment
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hab : a < b) (ψ : M → F) (hψ : ContMDiff I 𝓘(ℝ, F) ∞ ψ) :
    ∃ C ≥ 0, ∀ h : ℝ≥0, ∀ z : Icc a b × M,
      (∫ w, ‖((w.1 : ℝ), ψ w.2) - ((z.1 : ℝ), ψ z.2)‖ ^ 4
        ∂backwardHeatTransition hK hg h z) ≤ C * (h : ℝ) ^ 2 := by
  obtain ⟨C, hC, hb⟩ := exists_uniform_kernel_vector_fourth_increment_moment hK hg hab ψ hψ
  refine ⟨(b - a) ^ 2 + C, add_nonneg (sq_nonneg _) hC, ?_⟩
  intro h z
  let c := backwardClock h z.1
  let μ := conjugateKernelMeasure g K z.1 z.2 c
  let : IsProbabilityMeasure μ :=
    hK.isProbabilityMeasure_conjugate c.property.1 (backwardClock_le h z.1) z.1.property.2 z.2
  let D := dist c z.1
  have hD4 : D ^ 4 ≤ (b - a) ^ 2 * (h : ℝ) ^ 2 := by
    have hl : D ^ 2 ≤ (b - a) ^ 2 :=
      pow_le_pow_left₀ (dist_nonneg) (backwardClock_dist_le_length h z.1) 2
    have hs : D ^ 2 ≤ (h : ℝ) ^ 2 :=
      pow_le_pow_left₀ (dist_nonneg) (backwardClock_dist_le h z.1) 2
    have hm := mul_le_mul hl hs (sq_nonneg D) (sq_nonneg (b - a))
    nlinarith only [hm]
  have hf : Continuous (fun w : Icc a b × M =>
      ‖((w.1 : ℝ), ψ w.2) - ((z.1 : ℝ), ψ z.2)‖ ^ 4) :=
    (((continuous_subtype_val.comp continuous_fst).prodMk
      (hψ.continuous.comp continuous_snd)).sub continuous_const).norm.pow 4
  rw [backwardHeatTransition_apply, integral_map_of_stronglyMeasurable
    measurable_prodMk_left hf.stronglyMeasurable]
  change (∫ y, ‖((c : ℝ) - (z.1 : ℝ), ψ y - ψ z.2)‖ ^ 4 ∂μ) ≤ _
  have hi : Integrable (fun y => ‖ψ y - ψ z.2‖ ^ 4) μ :=
    ((hψ.continuous.sub continuous_const).norm.pow 4).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hip : Integrable (fun y => ‖((c : ℝ) - (z.1 : ℝ), ψ y - ψ z.2)‖ ^ 4) μ :=
    (((continuous_const (y := (c : ℝ) - (z.1 : ℝ))).prodMk
      (hψ.continuous.sub continuous_const)).norm.pow 4).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    _ ≤ ∫ y, D ^ 4 + ‖ψ y - ψ z.2‖ ^ 4 ∂μ := by
      apply integral_mono hip (integrable_const _ |>.add hi)
      intro y
      have hD : ‖(c : ℝ) - (z.1 : ℝ)‖ = D := by
        rw [Real.norm_eq_abs]
        rfl
      change ‖((c : ℝ) - (z.1 : ℝ), ψ y - ψ z.2)‖ ^ 4 ≤ D ^ 4 + ‖ψ y - ψ z.2‖ ^ 4
      rw [Prod.norm_def, hD]
      rcases le_total D ‖ψ y - ψ z.2‖ with hle | hle
      · rw [max_eq_right hle]
        exact le_add_of_nonneg_left (pow_nonneg (dist_nonneg) 4)
      · rw [max_eq_left hle]
        exact le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) 4)
    _ = D ^ 4 + ∫ y, ‖ψ y - ψ z.2‖ ^ 4 ∂μ := by
      rw [integral_add (integrable_const _) hi, integral_const, probReal_univ, one_smul]
    _ ≤ (b - a) ^ 2 * (h : ℝ) ^ 2 + C * (h : ℝ) ^ 2 := by
      apply add_le_add hD4
      apply (hb c z.1 c.property.1 (backwardClock_le h z.1) z.1.property.2 z.2).trans
      have hd : (z.1 : ℝ) - (c : ℝ) ≤ h := by
        dsimp only [c]
        have hmax := le_max_right a ((z.1 : ℝ) - h)
        change (z.1 : ℝ) - max a ((z.1 : ℝ) - h) ≤ h
        linarith only [hmax]
      gcongr
      exact sub_nonneg.mpr (backwardClock_le h z.1)
    _ = _ := by ring
/-- The spacetime moment estimate in the nonnegative-integral form
used by the Kolmogorov condition, uniformly for all elapsed times. -/
theorem exists_uniform_backwardHeatTransition_fourth_lintegral
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hab : a < b) (ψ : M → F) (hψ : ContMDiff I 𝓘(ℝ, F) ∞ ψ) :
    ∃ C : ℝ≥0, ∀ h : ℝ≥0, ∀ z : Icc a b × M,
      (∫⁻ w, edist ((w.1 : ℝ), ψ w.2) ((z.1 : ℝ), ψ z.2) ^ (4 : ℝ)
        ∂backwardHeatTransition hK hg h z) ≤ (C : ℝ≥0∞) * (h : ℝ≥0∞) ^ (2 : ℝ) := by
  obtain ⟨C, hC, hb⟩ := exists_uniform_backwardHeatTransition_fourth_moment hK hg hab ψ hψ
  refine ⟨⟨C, hC⟩, ?_⟩
  intro h z
  let μ := backwardHeatTransition hK hg h z
  let : IsProbabilityMeasure μ := inferInstance
  have hf : Continuous (fun w : Icc a b × M =>
      ‖((w.1 : ℝ), ψ w.2) - ((z.1 : ℝ), ψ z.2)‖ ^ 4) :=
    (((continuous_subtype_val.comp continuous_fst).prodMk
      (hψ.continuous.comp continuous_snd)).sub continuous_const).norm.pow 4
  have hi := hf.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hbound := ENNReal.ofReal_le_ofReal (hb h z)
  rw [ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall (fun _ => pow_nonneg (norm_nonneg _) 4))] at hbound
  simpa only [ENNReal.rpow_ofNat, edist_dist, dist_eq_norm,
    ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_mul hC,
    ENNReal.ofReal_pow h.coe_nonneg, ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_eq_coe_nnreal hC, μ] using! hbound

end RicciFlow.Analysis.Heat.Evolving
