/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Distribution.ClassicalDirectionalEquation
import RicciFlow.MeasureTheory.Integral.LocallyUniformTest
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # A continuous limit of divergences of vanishing fields is zero

Only the summed directional derivative is required to converge. Individual
derivatives may be unbounded. Compact tests and integration by parts identify
the limit as the zero distribution, and continuity makes it zero everywhere.
-/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set
open scoped Topology ContDiff BigOperators
namespace MeasureTheory
variable {P F ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [Fintype ι]

/-- If finitely many C1 fields tend locally uniformly to zero and the sum
of their actual directional derivatives has a locally uniform limit, that
limit is identically zero on the open domain. -/
theorem eq_zero_of_locally_uniform_divergence_limit
    {U : Set P} (hU : IsOpen U) {f : ℕ → ι → P → F} {q : P → F} (v : ι → P)
    (hf : ∀ n i, ContDiffOn ℝ 1 (f n i) U)
    (hfLim : ∀ i, TendstoLocallyUniformlyOn (fun n => f n i) (fun _ => 0) atTop U)
    (hqLim : TendstoLocallyUniformlyOn
      (fun n x => ∑ i, fderiv ℝ (f n i) x (v i)) q atTop U) :
    ∀ x ∈ U, q x = 0 := by
  let : MeasurableSpace P := borel P
  let : BorelSpace P := ⟨rfl⟩
  let μ : Measure P := Measure.addHaar
  have hd (n i) : ContinuousOn (fun x => fderiv ℝ (f n i) x (v i)) U :=
    ((hf n i).continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have hqn (n) : ContinuousOn (fun x => ∑ i, fderiv ℝ (f n i) x (v i)) U :=
    continuousOn_finsetSum _ fun i _ => hd n i
  have hq : ContinuousOn q U := hqLim.continuousOn (Eventually.of_forall hqn).frequently
  have htest : ∀ φ : P → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x, φ x • q x ∂μ) = 0 := by
    intro φ hφ hc hs
    have hi (i) : Tendsto (fun n => ∫ x, fderiv ℝ φ x (v i) • f n i x ∂μ)
        atTop (𝓝 0) := by
      simpa only [smul_zero, integral_zero] using
        (hfLim i).tendsto_integral_test_smul (fun n => (hf n i).continuousOn)
          ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
          (hc.fderiv_apply ℝ (v i)) ((tsupport_fderiv_apply_subset ℝ (f := φ) (v i)).trans hs)
          (μ := μ)
    have he (n) : (∫ x, φ x • (∑ i, fderiv ℝ (f n i) x (v i)) ∂μ) =
        -(∑ i, ∫ x, fderiv ℝ φ x (v i) • f n i x ∂μ) := by
      simp_rw [Finset.smul_sum]
      rw [integral_finsetSum _ (fun i _ =>
        (hd n i).integrable_smul_of_hasCompactSupport hφ.continuous hc hs)]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      exact neg_eq_iff_eq_neg.mp
        ((hf n i).integral_test_fderiv hU (v i) (hφ.of_le (by simp)) hc hs (μ := μ)).symm
    have hsum : Tendsto (fun n => -(∑ i, ∫ x, fderiv ℝ φ x (v i) • f n i x ∂μ))
        atTop (𝓝 (0 : F)) := by
      simpa only [Finset.sum_const_zero, neg_zero] using
        (tendsto_finsetSum Finset.univ (fun i _ => hi i)).neg
    exact tendsto_nhds_unique
      (hqLim.tendsto_integral_test_smul hqn hφ.continuous hc hs (μ := μ))
      (hsum.congr (fun n => (he n).symm))
  have hae := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hq.locallyIntegrableOn hU.measurableSet) htest
  exact Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' hU.measurableSet).mpr hae)
    hU hq continuousOn_const

end MeasureTheory
