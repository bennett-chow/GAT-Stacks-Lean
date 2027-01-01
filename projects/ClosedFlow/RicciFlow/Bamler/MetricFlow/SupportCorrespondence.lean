/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConjugateSupportPair
import RicciFlow.Bamler.MetricFlow.MeasureConvergenceWithin
/-! # Restrict source slices to their actual conjugate supports while preserving the limit -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open scoped ENNReal Topology
universe u v
namespace Bamler.MetricFlow.Correspondence
variable {I : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)} {A : Set ℝ}

/-- Restrict only the source slices to actual conjugate supports, retaining the limit. -/
def restrictSourceSupport (C : Correspondence.{u, v} F A)
    (μ : ∀ k, (F (some k)).ConjugateHeatFlow) :
    Correspondence (fun o => match o with
      | none => F none
      | some k => (MetricFlowPair.ofConjugateHeatFlowSupport (μ k)).flow) A where
  Space := C.Space
  metric := C.metric
  times := C.times
  subset_domain := C.subset_domain
  subset_ambient := C.subset_ambient
  embedding o := by
    cases o with
    | none => exact C.embedding none
    | some k => exact fun t x => C.embedding (some k) t x.val
  isometry_embedding o := by
    cases o with
    | none => exact C.isometry_embedding none
    | some k => exact fun t => (C.isometry_embedding (some k) t).comp isometry_subtype_coe

/-- The restricted source row has exactly the original embedded kernel probability. -/
theorem restrictSourceSupport_map_kernelProbability (C : Correspondence.{u, v} F A)
    (μ : ∀ k, (F (some k)).ConjugateHeatFlow)
    (k : ℕ) (s : C.times (some k)) (t : I (some k)) (hst : (s : ℝ) ≤ t)
    (x : (MetricFlowPair.ofConjugateHeatFlowSupport (μ k)).flow.Slice t) :
    ((MetricFlowPair.ofConjugateHeatFlowSupport (μ k)).flow.kernelProbability
      ⟨s,C.subset_domain (some k) s.2⟩ t hst x).map
        ((C.restrictSourceSupport μ).embedding (some k) s) =
      ((F (some k)).kernelProbability ⟨s,C.subset_domain (some k) s.2⟩ t hst x.val).map
        (C.embedding (some k) s) := by
  apply Subtype.ext
  change Measure.map (C.embedding (some k) s ∘ Subtype.val)
      ((MetricFlowPair.ofConjugateHeatFlowSupport (μ k)).flow.kernel _ _ hst x) = _
  calc
    _ = Measure.map (C.embedding (some k) s)
        (Measure.map Subtype.val
          ((MetricFlowPair.ofConjugateHeatFlowSupport (μ k)).flow.kernel _ _ hst x)) :=
      (Measure.map_map (C.measurable_embedding (some k) s)
        continuous_subtype_val.measurable).symm
    _ = _ := congrArg (Measure.map (C.embedding (some k) s))
      (MetricFlowPair.ofConjugateHeatFlowSupport_map_kernel (μ k) _ _ hst x)
end Bamler.MetricFlow.Correspondence
namespace Bamler.MetricFlow.Correspondence
variable {I : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)} {A : Set ℝ}

/-- Actual source-support points converge exactly when their original projections converge. -/
theorem restrictSourceSupport_pointConvergesWithin_iff (C : Correspondence.{u, v} F A)
    (μ : ∀ k, (F (some k)).ConjugateHeatFlow) (T : ∀ o, I o)
    (xInf : (F none).Slice (T none))
    (x : ∀ k, (MetricFlowPair.ofConjugateHeatFlowSupport (μ k)).flow.Slice (T (some k)))
    (J : Set ℝ) :
    (C.restrictSourceSupport μ).PointConvergesWithin T
      (fun o => match o with | none => xInf | some k => x k) J ↔
    C.PointConvergesWithin T
      (fun o => match o with | none => xInf | some k => (x k).val) J := by
  rw [pointConvergesWithin_iff, pointConvergesWithin_iff]
  apply and_congr_right
  intro _
  constructor
  · intro h a b hab
    obtain ⟨hJ, heJ, E, hE, hgood, hvol, hw⟩ := h a b hab
    refine ⟨hJ, heJ, E, hE, hgood, hvol, ?_⟩
    intro ε hε
    filter_upwards [hw ε hε] with k hk
    intro t hn hnone hc htE
    have hh := hk t hn hnone hc htE
    have he := restrictSourceSupport_map_kernelProbability
      (C.restrictTime (inter_subset_left : A ∩ Icc a b ⊆ A))
      μ k ⟨t, hc.1⟩ (T (some k)) hn.2.le (x k)
    have he' := congrArg (fun ν => wassersteinOnePrimal ν
      (((F none).kernelProbability ⟨t, hnone.1⟩ (T none) hnone.2.le xInf).map
        ((C.restrictTime (inter_subset_left : A ∩ Icc a b ⊆ A)).embedding none ⟨t,hc.2⟩)) ≤ ε) he
    exact he'.mp hh
  · intro h a b hab
    obtain ⟨hJ, heJ, E, hE, hgood, hvol, hw⟩ := h a b hab
    refine ⟨hJ, heJ, E, hE, hgood, hvol, ?_⟩
    intro ε hε
    filter_upwards [hw ε hε] with k hk
    intro t hn hnone hc htE
    have hh := hk t hn hnone hc htE
    have he := restrictSourceSupport_map_kernelProbability
      (C.restrictTime (inter_subset_left : A ∩ Icc a b ⊆ A))
      μ k ⟨t, hc.1⟩ (T (some k)) hn.2.le (x k)
    have he' := congrArg (fun ν => wassersteinOnePrimal ν
      (((F none).kernelProbability ⟨t, hnone.1⟩ (T none) hnone.2.le xInf).map
        ((C.restrictTime (inter_subset_left : A ∩ Icc a b ⊆ A)).embedding none ⟨t,hc.2⟩)) ≤ ε) he
    exact he'.mpr hh
end Bamler.MetricFlow.Correspondence
