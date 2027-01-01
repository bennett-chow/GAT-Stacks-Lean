/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConjugateFlowConvergence
/-! # The defect of convergence of conjugate heat flows within a correspondence
For each index, the defect is the infimum, over admissible exceptional sets, of the larger of
their volume and the uniform ambient transport of the embedded probabilities outside them.
Journal Definition 6.7 is exactly the inclusion of the retained set in the truncations together
with the defect tending to zero, so convergence can be tested along subsequences.
-/
open Set Function MeasureTheory MeasureTheory.ProbabilityMeasure Filter
open scoped ENNReal Topology
universe u v
namespace Bamler.MetricFlow.Correspondence
variable {I : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)} {A : Set ℝ}
  (C : Correspondence.{u, v} F A) (S : Option ℕ → Set ℝ) (hS : ∀ o, S o ⊆ I o)
  (μ : ∀ o, ((F o).restrict (hS o)).ConjugateHeatFlow) (J : Set ℝ)

/-- An exceptional set admissible at index `n` in Definition 6.7. -/
def ConjugateFlowAdmissible (n : ℕ) (E : Set ℝ) : Prop :=
  NullMeasurableSet E volume ∧ E ⊆ A ∧ J ∩ S none ⊆ (S (some n) ∩ A) \ E ∧
    (S (some n) ∩ A) \ E = (S none ∩ A) \ E ∧ (S none ∩ A) \ E ⊆ C.commonTimes (some n) none

/-- The uniform ambient transport of the embedded probabilities at index `n` outside `E`. -/
noncomputable def conjugateFlowTransportSup (n : ℕ) (E : Set ℝ) : ℝ≥0∞ :=
  ⨆ (t : ℝ) (hn : t ∈ S (some n)) (h₀ : t ∈ S none) (hc : t ∈ C.commonTimes (some n) none)
    (_ : t ∉ E),
    wassersteinOnePrimal (((μ (some n)).probability ⟨t, hn⟩).map (C.embedding (some n) ⟨t, hc.1⟩))
      (((μ none).probability ⟨t, h₀⟩).map (C.embedding none ⟨t, hc.2⟩))

/-- The defect of convergence at index `n`. -/
noncomputable def conjugateFlowDefect (n : ℕ) : ℝ≥0∞ :=
  ⨅ (E : Set ℝ) (_ : C.ConjugateFlowAdmissible S J n E),
    max (volume E) (C.conjugateFlowTransportSup S hS μ n E)

variable {C S hS μ J}

/-- Journal Definition 6.7 in terms of the defect. -/
theorem conjugateFlowConvergesWithin_iff_defect :
    ConjugateFlowConvergesWithin C S hS μ J ↔
      J ⊆ S none ∧ (∀ᶠ n in atTop, J ⊆ S (some n)) ∧
        Tendsto (C.conjugateFlowDefect S hS μ J) atTop (𝓝 0) := by
  classical
  constructor
  · rintro ⟨hJ0, hJn, E, hE, hgood, hvol, hW⟩
    refine ⟨hJ0, hJn, ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_⟩
    filter_upwards [hgood, hvol.eventually (ge_mem_nhds hε), hW ε hε] with n hn hvn hwn
    refine (iInf₂_le (E n) ⟨(hE n).1, (hE n).2, hn.1, hn.2.1, hn.2.2⟩).trans (max_le hvn ?_)
    exact iSup_le fun t => iSup_le fun h₁ => iSup_le fun h₀ => iSup_le fun hc =>
      iSup_le fun htE => hwn t h₁ h₀ hc htE
  · rintro ⟨hJ0, hJn, hD⟩
    have hex (n : ℕ) : ∃ E : Set ℝ, NullMeasurableSet E volume ∧ E ⊆ A ∧
        (C.conjugateFlowDefect S hS μ J n < ⊤ → C.ConjugateFlowAdmissible S J n E ∧
          max (volume E) (C.conjugateFlowTransportSup S hS μ n E) <
            C.conjugateFlowDefect S hS μ J n + 1 / ((n : ℝ≥0∞) + 1)) := by
      by_cases hn : C.conjugateFlowDefect S hS μ J n < ⊤
      · have hlt : C.conjugateFlowDefect S hS μ J n <
            C.conjugateFlowDefect S hS μ J n + 1 / ((n : ℝ≥0∞) + 1) :=
          ENNReal.lt_add_right hn.ne (by simp)
        obtain ⟨E, hE'⟩ := iInf_lt_iff.mp hlt
        obtain ⟨hE, hEc⟩ := iInf_lt_iff.mp hE'
        exact ⟨E, hE.1, hE.2.1, fun _ => ⟨hE, hEc⟩⟩
      · exact ⟨∅, nullMeasurableSet_empty, empty_subset _, fun h => absurd h hn⟩
    choose E hEm hEA hEgood using hex
    have hfin : ∀ᶠ n in atTop, C.conjugateFlowDefect S hS μ J n < ⊤ :=
      hD.eventually_lt_const ENNReal.zero_lt_top
    have hbound : Tendsto (fun n : ℕ => C.conjugateFlowDefect S hS μ J n + 1 / ((n : ℝ≥0∞) + 1))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ≥0∞) + 1)) atTop (𝓝 0) := by
        have := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
        simpa [Function.comp_def, Nat.cast_add] using this
      simpa using hD.add h1
    refine ⟨hJ0, hJn, E, fun n => ⟨hEm n, hEA n⟩, ?_, ?_, fun ε hε => ?_⟩
    · filter_upwards [hfin] with n hn
      exact ((hEgood n hn).1).2.2
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
        (Eventually.of_forall fun _ => zero_le) ?_
      filter_upwards [hfin] with n hn
      exact (le_max_left _ _).trans (hEgood n hn).2.le
    · filter_upwards [hfin, hbound.eventually (ge_mem_nhds hε)] with n hn hbn t h₁ h₀ hc htE
      refine le_trans ?_ (((le_max_right _ _).trans (hEgood n hn).2.le).trans hbn)
      exact le_iSup_of_le t (le_iSup_of_le h₁ (le_iSup_of_le h₀ (le_iSup_of_le hc
        (le_iSup_of_le htE le_rfl))))
end Bamler.MetricFlow.Correspondence
