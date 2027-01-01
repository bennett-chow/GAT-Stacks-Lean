/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedKernelLimitSecondMoment

/-! # Identification of the full potential mean from compact square tests

Uniform full second moments on the original spaces bound the sum of the
limit moments on each finite disjoint chart family. These sets may vary
with the precision of the exhaustion. Their masses determine integrability
of the limiting potential and convergence of its compact first moments.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace RicciFlow.VolumeDichotomy

/-- The full mean of the specified limiting potential is recovered without
assuming its global integrability or the convergence of the compact means. -/
theorem closedKernel_limit_mean_of_compact_square_tests
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (μ : Measure X) [IsProbabilityMeasure μ] (F : X → ℝ) (measF : AEStronglyMeasurable F μ)
    (ν : ℕ → Measure Z) (f : ℕ → Z → ℝ) (n : ℕ → ℕ)
    (C : ∀ k, Fin (n k) → Set X) (D : ∀ k, Fin (n k) → ℕ → Set Z)
    (hC : ∀ k j, MeasurableSet (C k j)) (hD : ∀ k j i, MeasurableSet (D k j i))
    (disj : ∀ k, Pairwise fun j l => Disjoint (C k j) (C k l))
    (rows : ∀ k, ∀ᶠ i in atTop, Pairwise fun j l => Disjoint (D k j i) (D k l i))
    (mass : Tendsto (fun k => ∑ j, μ.real (C k j)) atTop (𝓝 1))
    (loc : ∀ k j, IntegrableOn (fun y => F y ^ 2) (C k j) μ)
    (squares : ∀ k j, Tendsto (fun i => ∫ y in D k j i, f i y ^ 2 ∂ν i) atTop
      (𝓝 (∫ y in C k j, F y ^ 2 ∂μ)))
    {B : ℝ} (bound : ∀ᶠ i in atTop, Integrable (fun y => f i y ^ 2) (ν i) ∧
      (∫ y, f i y ^ 2 ∂ν i) ≤ B) :
    MemLp F 2 μ ∧ (∫ y, F y ^ 2 ∂μ) ≤ B ∧
      Tendsto (fun k => ∑ j, ∫ y in C k j, F y ∂μ) atTop (𝓝 (∫ y, F y ∂μ)) := by
  classical
  let U k := ⋃ j, C k j
  have hu (k : ℕ) : MeasurableSet (U k) := MeasurableSet.iUnion (hC k)
  have full : Tendsto (fun k => μ (U k)ᶜ) atTop (𝓝 0) := by
    apply (ENNReal.tendsto_toReal_zero_iff (fun _ => measure_ne_top μ _)).mp
    change Tendsto (fun k => μ.real (U k)ᶜ) atTop (𝓝 0)
    have massU := mass.congr fun k => (measureReal_iUnion_fintype (disj k) (hC k)).symm
    simpa only [probReal_compl_eq_one_sub (hu _), sub_self] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub massU
  obtain ⟨sq, hsq⟩ := closedKernel_square_integrable_of_exhausting_pieces μ F measF U hu full
    (fun k => integrableOn_finite_iUnion.mpr (loc k)) (B := B) (Eventually.of_forall fun k => by
      rw [integral_iUnion_fintype (hC k) (disj k) (loc k)]
      apply le_of_tendsto (tendsto_finsetSum Finset.univ fun j _ => squares k j)
      filter_upwards [bound, rows k] with i hb hd
      rw [← integral_iUnion_fintype (fun j => hD k j i) hd (fun _ => hb.1.integrableOn)]
      exact (setIntegral_le_integral hb.1 (.of_forall fun y => sq_nonneg (f i y))).trans hb.2)
  have hf := sq.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have small := hf.tendsto_setIntegral_nhds_zero (s := fun k => (U k)ᶜ) full
  refine ⟨sq, hsq, ?_⟩
  have means := (tendsto_const_nhds (x := ∫ y, F y ∂μ)).sub small
  rw [sub_zero] at means
  apply means.congr
  intro k
  rw [← integral_add_compl (hu k) hf, add_sub_cancel_right]
  exact integral_iUnion_fintype (hC k) (disj k) (fun _ => hf.integrableOn)

end RicciFlow.VolumeDichotomy
