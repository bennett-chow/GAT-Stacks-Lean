/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SourceSupportReindex
import RicciFlow.Bamler.MetricFlow.SupportPointSelection
/-! # Same-time support selection under a fixed source reindex
Eventual support membership selects points at unchanged source times, eventually
identical to the original points, with convergence in the SAME canonical supported
correspondence. Any fixed index map and retained time set are allowed.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
universe u v
namespace Bamler.MetricFlow.Correspondence
/-- Lift original points to canonical support at the same times under a fixed reindex. -/
theorem exists_sourceSupport_points_reindex_of_eventually_mem
    {Iinf : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf)
    {D : ℕ → Set ℝ} (F : ∀ k, MetricFlow.{u} (D k))
    (μ : ∀ k, (F k).ConjugateHeatFlow) {A : Set ℝ} :
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf D
    let P : ∀ o, MetricFlowPair.{u} (domains o) := fun o => match o with
      | none => Pinf | some k => MetricFlowPair.ofConjugateHeatFlowSupport (μ k)
    let full : ∀ o, MetricFlow.{u} (P o).times := fun o => match o with
      | none => Pinf.flow | some k => F k
    ∀ (C : Correspondence.{u, v} full A)
      (C0 : Correspondence.{u, v} (fun o => (P o).flow) A),
      HEq C0 (C.restrictSourceSupport μ) →
      ∀ (σ : ℕ → ℕ) (t : ∀ o, (P (Option.map σ o)).times)
        (z : Pinf.flow.Slice (t none)) (x : ∀ k, (F (σ k)).Slice (t (some k))) (J : Set ℝ),
        (C.reindex (Option.map σ)).PointConvergesWithin t
          (fun o => match o with | none => z | some k => x k) J →
        (∀ᶠ k in atTop, x k ∈
          @Measure.support _ ((F (σ k)).metric (t (some k))).toUniformSpace.toTopologicalSpace
            ((F (σ k)).measurableSpace (t (some k)))
            ((μ (σ k)).probability (t (some k)))) →
        ∃ xs : ∀ k, (P (some (σ k))).flow.Slice (t (some k)),
          (∀ᶠ k in atTop, (xs k).val = x k) ∧
          (C0.reindex (Option.map σ)).PointConvergesWithin t
            (fun o => match o with | none => z | some k => xs k) J := by
  intro domains P full C C0 heC0 σ t z x J hx hsupp
  obtain ⟨xs, he, hp⟩ :=
    (C.reindex (Option.map σ)).exists_sourceSupport_pointConvergesWithin_of_eventually_mem
      (fun k => μ (σ k)) t z x J hx hsupp
  have hpFull :=
    ((C.reindex (Option.map σ)).restrictSourceSupport_pointConvergesWithin_iff
      (fun k => μ (σ k)) t z xs J).mp hp
  exact ⟨xs, he, (sourceSupport_reindex_pointConvergesWithin_iff_of_heq
    Pinf F μ C C0 heC0 σ t z xs J).mpr hpFull⟩
end Bamler.MetricFlow.Correspondence
