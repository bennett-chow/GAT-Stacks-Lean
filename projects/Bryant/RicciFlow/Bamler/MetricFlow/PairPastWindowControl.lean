/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairCompactnessVariance
import RicciFlow.Bamler.MetricFlow.MassDistributionSequence
import Mathlib.Analysis.SpecificLimits.Basic
/-! # Uniform variance and mass bounds on a prescribed past window -/
universe u
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlowPair
/-- Uniform normalized variance and small-ball mass bounds on a prescribed
past time window. The lower-bound function is chosen BEFORE all intervals,
scales, original mass profiles, representatives and times. Its dependence
on the normalized depth L and the positive terminal gap is explicit. -/
theorem exists_uniform_past_window_control (H V L : NNReal) {gap : ℝ} (hgap : 0 < gap) :
    ∃ β : Ioo (0 : ℝ) 1 → Ioo (0 : ℝ) 1,
      ∀ {I : Set ℝ} (_hI : OrdConnected I) (_hbounded : BddAbove I)
        {r : ℝ} (_hr : 0 < r) {b : ℝ → ℝ} (P : MetricFlowPair.{u} I)
        (hP : P.CompactnessBounds I H V b r) (t : I),
        sSup I - (L : ℝ) * r ^ 2 ≤ t → (t : ℝ) ≤ sSup I - gap * r ^ 2 →
        metricVariance (P.conjugate.probability ⟨t,hP.fully t.2⟩ :
          Measure (P.flow.Slice ⟨t,hP.fully t.2⟩))
          (P.conjugate.probability ⟨t,hP.fully t.2⟩) ≤
            ENNReal.ofReal (((V + H * L : NNReal) : ℝ) * r ^ 2) ∧
        ∀ ε : Ioo (0 : ℝ) 1, ENNReal.ofReal (β ε) ≤
          Compactness.massDistribution (P.conjugate.probability ⟨t,hP.fully t.2⟩) r ε := by
  let τ (n : ℕ) : ℝ := (gap / 2) * (1 / 2 : ℝ) ^ n
  have hτ (n : ℕ) : 0 < τ n := mul_pos (half_pos hgap) (pow_pos (by norm_num) n)
  have hτle (n : ℕ) : τ n ≤ gap / 2 :=
    mul_le_of_le_one_right (half_pos hgap).le (pow_le_one₀ (by norm_num) (by norm_num))
  have hlim : Tendsto τ atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (gap / 2)
  obtain ⟨β,hβ⟩ := MetricFlow.exists_massDistribution_lower_bound_of_future_sequence
    H (V + H * L) τ hτ hlim
  refine ⟨β,?_⟩
  intro I hI hbounded r hr b P hP t hlower hupper
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have htT : (t : ℝ) < sSup I := by nlinarith
  have hvar (s : I) (hls : sSup I - (L : ℝ) * r ^ 2 ≤ s)
      (hsT : (s : ℝ) < sSup I) :
      metricVariance (P.conjugate.probability ⟨s,hP.fully s.2⟩ :
        Measure (P.flow.Slice ⟨s,hP.fully s.2⟩))
        (P.conjugate.probability ⟨s,hP.fully s.2⟩) ≤
          ENNReal.ofReal (((V + H * L : NNReal) : ℝ) * r ^ 2) := by
    apply (hP.variance_le_of_lt hI hbounded ⟨s,hP.fully s.2⟩ hsT).trans
    apply ENNReal.ofReal_le_ofReal
    simp only [NNReal.coe_add,NNReal.coe_mul]
    nlinarith [H.property]
  refine ⟨hvar t hlower htT,?_⟩
  apply hβ P.flow hP.concentrated P.conjugate ⟨t,hP.fully t.2⟩ hr
  intro n
  have hts : (t : ℝ) < t + τ n * r ^ 2 := by nlinarith [hτ n]
  have hsT : (t : ℝ) + τ n * r ^ 2 < sSup I := by nlinarith [hτle n]
  obtain ⟨v,hvI,hsv⟩ := exists_lt_of_lt_csSup (show I.Nonempty from ⟨t,t.2⟩) hsT
  have hsI : (t : ℝ) + τ n * r ^ 2 ∈ I := hI.out t.2 hvI ⟨hts.le,hsv.le⟩
  refine ⟨⟨t + τ n * r ^ 2,hP.fully hsI⟩,by simp,?_⟩
  exact hvar ⟨t + τ n * r ^ 2,hsI⟩ (hlower.trans hts.le) hsT
end Bamler.MetricFlowPair
