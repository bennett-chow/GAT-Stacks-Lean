/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Concentration

/-!
# Existence, uniqueness, and backward estimates for conjugate heat flows
-/
open MeasureTheory ProbabilityTheory Set Function Filter Metric
open scoped ENNReal Topology
universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- Conjugate heat flows with equal probabilities at every time are equal. -/
theorem ConjugateHeatFlow.ext (F : MetricFlow.{u} I) {μ ν : F.ConjugateHeatFlow}
    (h : ∀ t, μ.probability t = ν.probability t) : μ = ν := by
  cases μ with
  | mk a ha =>
    cases ν with
    | mk b hb =>
      have hab : a = b := funext h
      cases hab
      rfl
/-- Construct the conjugate heat flow with a prescribed probability at a greatest time. -/
noncomputable def conjugateHeatFlowOfTerminal (F : MetricFlow.{u} I) (t : I)
    (ht : ∀ s : I, s ≤ t) (μ : ProbabilityMeasure (F.Slice t)) : F.ConjugateHeatFlow where
  probability s := (F.kernel s t (ht s) ∘ₘ (μ : Measure (F.Slice t))).toProbabilityMeasure
  reproduction s r hsr := by
    change F.kernel s t (ht s) ∘ₘ (μ : Measure (F.Slice t)) =
      F.kernel s r hsr ∘ₘ (F.kernel r t (ht r) ∘ₘ (μ : Measure (F.Slice t)))
    rw [Measure.comp_assoc,F.kernel_comp]
/-- The constructed conjugate heat flow has the prescribed terminal probability. -/
theorem conjugateHeatFlowOfTerminal_terminal (F : MetricFlow.{u} I) (t : I)
    (ht : ∀ s : I, s ≤ t) (μ : ProbabilityMeasure (F.Slice t)) :
    (conjugateHeatFlowOfTerminal F t ht μ).probability t = μ := by
  apply Subtype.ext
  change F.kernel t t (ht t) ∘ₘ (μ : Measure (F.Slice t)) = (μ : Measure (F.Slice t))
  rw [F.kernel_refl]
  simp
/-- Any conjugate heat flow with the prescribed terminal probability is the constructed one. -/
theorem ConjugateHeatFlow.eq_ofTerminal (F : MetricFlow.{u} I) (t : I)
    (ht : ∀ s : I, s ≤ t) (μ : ProbabilityMeasure (F.Slice t))
    (ν : F.ConjugateHeatFlow) (hν : ν.probability t = μ) :
    ν = conjugateHeatFlowOfTerminal F t ht μ := by
  apply ConjugateHeatFlow.ext F
  intro s
  apply Subtype.ext
  change (ν.probability s : Measure (F.Slice s)) =
    F.kernel s t (ht s) ∘ₘ (μ : Measure (F.Slice t))
  rw [ν.reproduction s t (ht s),hν]
/-- A terminal probability at a greatest time determines a unique conjugate heat flow:
journal Proposition 3.14. -/
theorem existsUnique_conjugateHeatFlow (F : MetricFlow.{u} I) (t : I)
    (ht : ∀ s : I, s ≤ t) (μ : ProbabilityMeasure (F.Slice t)) :
    ∃! ν : F.ConjugateHeatFlow, ν.probability t = μ :=
  ⟨conjugateHeatFlowOfTerminal F t ht μ,conjugateHeatFlowOfTerminal_terminal F t ht μ,
   fun ν hν => ConjugateHeatFlow.eq_ofTerminal F t ht μ ν hν⟩
end Bamler.MetricFlow
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- Finite variance of two conjugate heat flows propagates backward in an H-concentrated
flow. -/
theorem ConjugateHeatFlow.variance_ne_top_of_le (F : MetricFlow.{u} I) {H : NNReal}
    (hF : F.IsHConcentrated H) (μ ν : F.ConjugateHeatFlow)
    (s t : I) (hst : s ≤ t)
    (hfin : metricVariance (μ.probability t : Measure (F.Slice t))
      (ν.probability t : Measure (F.Slice t)) ≠ ∞) :
    metricVariance (μ.probability s : Measure (F.Slice s))
      (ν.probability s : Measure (F.Slice s)) ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hfin, ENNReal.ofReal_ne_top⟩)
    (F.variance_le hF μ ν s t hst)
/-- Domination by a constant multiple of a conjugate heat flow propagates backward. -/
theorem ConjugateHeatFlow.le_smul_of_le (F : MetricFlow.{u} I) (μ ν : F.ConjugateHeatFlow)
    (s t : I) (hst : s ≤ t) {A : ℝ≥0∞}
    (h : (μ.probability t : Measure (F.Slice t)) ≤
      A • (ν.probability t : Measure (F.Slice t))) :
    (μ.probability s : Measure (F.Slice s)) ≤
      A • (ν.probability s : Measure (F.Slice s)) := by
  rw [μ.reproduction s t hst,ν.reproduction s t hst,← Measure.comp_smul]
  apply Measure.le_iff.mpr
  intro B hB
  rw [Measure.bind_apply hB (by fun_prop),Measure.bind_apply hB (by fun_prop)]
  exact lintegral_mono' h (le_refl _)
end Bamler.MetricFlow
