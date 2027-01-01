/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceCost
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
/-! # Admissible coupling comparisons inside a correspondence
Lebesgue measurability of exceptional times uses completed volume. Spatial
measurability of all kernel costs is already proved in CorrespondenceCost.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set
open scoped ENNReal
universe u v w
noncomputable section
namespace Bamler.MetricFlow.Correspondence
variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)}
  {A : Set ℝ}
/-- Actual admissible comparison data at a positive radius (journal Definition5.5).
The exceptional time set is Lebesgue measurable for completed volume. The
coupling family has no extra measurability requirement in time. -/
structure AdmissibleComparison (C : Correspondence.{u, v} F A) (i j : ι)
    (μ : (F i).ConjugateHeatFlow) (ν : (F j).ConjugateHeatFlow) (J : Set ℝ) (r : ℝ) where
  /-- The radius is strictly positive. -/
  positive : 0 < r
  /-- The actual exceptional set of times. -/
  exceptional : Set ℝ
  /-- Measurability for completed Lebesgue measure, without changing outer volume. -/
  measurable_exceptional : NullMeasurableSet exceptional volume
  /-- Only ambient times may be exceptional. -/
  exceptional_subset : exceptional ⊆ A
  /-- Every designated time is retained. -/
  retained : J ⊆ A \ exceptional
  /-- Every nonexceptional ambient time has both actual embeddings. -/
  defined : A \ exceptional ⊆ C.commonTimes i j
  /-- One actual spatial coupling at every nonexceptional ambient time. -/
  coupling : ∀ t : (A \ exceptional : Set ℝ),
    Measure ((F i).Slice (C.leftTime i j ⟨t, defined t.2⟩) ×
      (F j).Slice (C.rightTime i j ⟨t, defined t.2⟩))
  /-- The exact distinguished probability marginals at each retained time. -/
  isCoupling : ∀ t, (coupling t).IsCoupling
    (μ.probability (C.leftTime i j ⟨t, defined t.2⟩))
    (ν.probability (C.rightTime i j ⟨t, defined t.2⟩))
  /-- The exceptional time set has volume at most the square of the radius. -/
  volume_le : volume exceptional ≤ ENNReal.ofReal (r ^ 2)
  /-- Every ordered pair satisfies the comparison with this same coupling family. -/
  kernel_cost_le : ∀ (s t : (A \ exceptional : Set ℝ)) (hst : s ≤ t),
    (∫⁻ p, C.kernelTransportCost i j ⟨s, defined s.2⟩ ⟨t, defined t.2⟩ hst p
      ∂coupling t) ≤ ENNReal.ofReal r
namespace AdmissibleComparison
variable {C : Correspondence.{u, v} F A} {i j : ι}
  {μ : (F i).ConjugateHeatFlow} {ν : (F j).ConjugateHeatFlow} {J K : Set ℝ} {r r' : ℝ}
/-- Regard a retained time as a time with both actual embeddings. -/
abbrev commonTime (D : C.AdmissibleComparison i j μ ν J r)
    (t : (A \ D.exceptional : Set ℝ)) : C.commonTimes i j := ⟨t, D.defined t.2⟩
/-- Every specified time has both actual embeddings. -/
theorem subset_commonTimes (D : C.AdmissibleComparison i j μ ν J r) :
    J ⊆ C.commonTimes i j := D.retained.trans D.defined
/-- Enlarge the radius while retaining the same exceptional set and couplings. -/
def monoRadius (D : C.AdmissibleComparison i j μ ν J r) (h : r ≤ r') :
    C.AdmissibleComparison i j μ ν J r' where
  positive := D.positive.trans_le h
  exceptional := D.exceptional
  measurable_exceptional := D.measurable_exceptional
  exceptional_subset := D.exceptional_subset
  retained := D.retained
  defined := D.defined
  coupling := D.coupling
  isCoupling := D.isCoupling
  volume_le := D.volume_le.trans (ENNReal.ofReal_le_ofReal (by nlinarith [D.positive]))
  kernel_cost_le s t hst := (D.kernel_cost_le s t hst).trans (ENNReal.ofReal_le_ofReal h)
/-- Retain fewer designated times using the same exceptional set and couplings. -/
def monoRetained (D : C.AdmissibleComparison i j μ ν J r) (h : K ⊆ J) :
    C.AdmissibleComparison i j μ ν K r where
  positive := D.positive
  exceptional := D.exceptional
  measurable_exceptional := D.measurable_exceptional
  exceptional_subset := D.exceptional_subset
  retained := h.trans D.retained
  defined := D.defined
  coupling := D.coupling
  isCoupling := D.isCoupling
  volume_le := D.volume_le
  kernel_cost_le := D.kernel_cost_le
/-- The same actual coupling has ambient cross-distance cost bounded by the radius. -/
theorem coupling_cost_le (D : C.AdmissibleComparison i j μ ν J r)
    (t : (A \ D.exceptional : Set ℝ)) :
    (∫⁻ p, edist (C.embedding i ⟨t, (D.defined t.2).1⟩ p.1)
      (C.embedding j ⟨t, (D.defined t.2).2⟩ p.2) ∂D.coupling t) ≤ ENNReal.ofReal r := by
  have heq : (∫⁻ p, C.kernelTransportCost i j (D.commonTime t) (D.commonTime t)
      le_rfl p ∂D.coupling t) =
      ∫⁻ p, edist (C.embedding i ⟨t, (D.defined t.2).1⟩ p.1)
        (C.embedding j ⟨t, (D.defined t.2).2⟩ p.2) ∂D.coupling t :=
    lintegral_congr (fun p => C.kernelTransportCost_self i j (D.commonTime t) p)
  exact heq.symm.trans_le (D.kernel_cost_le t t le_rfl)
end AdmissibleComparison
end Bamler.MetricFlow.Correspondence
