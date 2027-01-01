/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedKernelEntropyExhaustion
import RicciFlow.VolumeDichotomy.ClosedLineQuantitativeNashTruncation

/-! # Whole truncated heat means from finite compact tests of full mass -/

noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal
namespace RicciFlow.VolumeDichotomy

private theorem memLp_truncated_profile {Z : Type*} [MeasurableSpace Z]
    {m : Measure Z} {g : Z → ℝ} {cut : ℝ → ℝ} (cont : Continuous cut)
    (bound : ∀ z, |cut z| ≤ |z|) (hg : MemLp g 2 m) : MemLp (fun z => cut (g z)) 2 m :=
  hg.of_le (cont.comp_aestronglyMeasurable hg.aestronglyMeasurable)
    (.of_forall fun z => by simpa only [Real.norm_eq_abs] using bound (g z))

/-- A common square budget controls the variance of each density-truncated potential.
Compact integral and mass convergence on full-mass comparison families therefore
determine the whole truncated integral on the original sequence. -/
theorem closedKernel_truncated_mean_of_full_mass_comparisons
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (F : X → ℝ) (hF : MemLp F 2 μ)
    (ν : ℕ → Measure Y) (f : ℕ → Y → ℝ) {B : ℝ}
    (rows : ∀ᶠ i in atTop, IsProbabilityMeasure (ν i) ∧ MemLp (f i) 2 (ν i) ∧
      (∫ y, f i y ^ 2 ∂ν i) ≤ B)
    (C : ℕ → Set X) (D : ℕ → ℕ → Set Y)
    (hc : ∀ k, MeasurableSet (C k)) (hd : ∀ k i, MeasurableSet (D k i))
    (full : Tendsto (fun k => μ.real (C k)) atTop (𝓝 1))
    (mass : ∀ k, Tendsto (fun i => (ν i).real (D k i)) atTop (𝓝 (μ.real (C k)))) (δ : ℝ) :
    let cut (z : ℝ) := positiveSourceTimeTransition δ δ (Real.exp (-z)) * z
    (∀ k, Tendsto (fun i => ∫ y in D k i, cut (f i y) ∂ν i) atTop
      (𝓝 (∫ x in C k, cut (F x) ∂μ))) →
      Tendsto (fun i => ∫ y, cut (f i y) ∂ν i) atTop (𝓝 (∫ x, cut (F x) ∂μ)) := by
  intro cut localMeans
  have cont : Continuous cut :=
    ((positiveSourceTimeTransition_contDiff δ δ).continuous.comp
      (Real.continuous_exp.comp continuous_neg)).mul continuous_id
  have bound (z : ℝ) : |cut z| ≤ |z| := by
    dsimp only [cut, positiveSourceTimeTransition]
    rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)
  have small : Tendsto (fun k => μ (C k)ᶜ) atTop (𝓝 0) := by
    apply (ENNReal.tendsto_toReal_zero_iff (fun _ => measure_ne_top μ _)).mp
    change Tendsto (fun k => μ.real (C k)ᶜ) atTop (𝓝 0)
    simpa only [probReal_compl_eq_one_sub (hc _), sub_self] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub full
  have hi := (memLp_truncated_profile cont bound hF).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have tail := hi.tendsto_setIntegral_nhds_zero (s := fun k => (C k)ᶜ) small
  have lim := (tendsto_const_nhds (x := ∫ x, cut (F x) ∂μ)).sub tail
  rw [sub_zero] at lim
  have mean : Tendsto (fun k => ∫ x in C k, cut (F x) ∂μ) atTop (𝓝 (∫ x, cut (F x) ∂μ)) :=
    lim.congr fun k => by rw [← integral_add_compl (hc k) hi, add_sub_cancel_right]
  obtain ⟨n, hn⟩ := eventually_atTop.mp rows
  have good (i : ℕ) := hn (i+n) (Nat.le_add_left n i)
  let (i : ℕ) : IsProbabilityMeasure (ν (i+n)) := (good i).1
  apply (tendsto_add_atTop_iff_nat (f := fun i => ∫ y, cut (f i y) ∂ν i) n).mp
  apply closedKernel_integral_of_exhausting_comparisons (fun i => ν (i+n))
    (fun i y => cut (f (i+n) y)) (fun k i => D k (i+n)) (fun k i => hd k (i+n))
    (.of_forall fun i => memLp_truncated_profile cont bound (good i).2.1) (B := B) _ _ _ full mean
    (fun k => (mass k).comp (tendsto_add_atTop_nat n))
    (fun k => (localMeans k).comp (tendsto_add_atTop_nat n))
  apply Eventually.of_forall
  intro i
  have h := (good i).2.1
  have hm := (memLp_truncated_profile cont bound h).aestronglyMeasurable
  apply (variance_le_expectation_sq hm).trans
  apply le_trans _ (good i).2.2
  apply integral_mono (memLp_truncated_profile cont bound h).integrable_sq h.integrable_sq
  intro y
  exact sq_le_sq.mpr (bound _)

end RicciFlow.VolumeDichotomy
