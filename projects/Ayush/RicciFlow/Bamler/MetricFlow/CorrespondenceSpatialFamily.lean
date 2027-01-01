/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceSelectedExtension
/-! # Spatial inclusions at new times and identity at old times -/
open Set Filter TopologicalSpace MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
universe u v w
namespace Bamler.MetricFlow.Correspondence
variable {I : Bool → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A B : Set ℝ}
/-- Fill the missing spatial inclusions from actual new-time witnesses, using
the identity at every old time fixed by the rounding map. -/
theorem exists_spatial_family_of_new_times
    (C : Correspondence.{u, v} F A) (hC : C.IsFullyDefinedOn A)
    (μ : ∀ i, (F i).ConjugateHeatFlow) (hBA : B ⊆ A)
    (τ : A → B) (hge : ∀ t : A, (t : ℝ) ≤ τ t)
    (hfix : ∀ t : A, (t : ℝ) ∈ B → (τ t : ℝ) = t) (a : Bool → ℝ≥0∞)
    (hnew : ∀ t : (A \ B : Set ℝ), ∃ e : C.Space ⟨τ ⟨t,t.2.1⟩,hBA (τ ⟨t,t.2.1⟩).2⟩ →
        C.Space ⟨t,t.2.1⟩, Isometry e ∧ ∀ i : Bool,
      (∫⁻ z, ∫⁻ x, edist (C.embedding i ⟨t,hC i t.2.1⟩ x)
        (e (C.embedding i ⟨τ ⟨t,t.2.1⟩,hC i (hBA (τ ⟨t,t.2.1⟩).2)⟩ z))
        ∂(F i).kernel ⟨t,C.subset_domain i (hC i t.2.1)⟩
          ⟨τ ⟨t,t.2.1⟩,C.subset_domain i (hC i (hBA (τ ⟨t,t.2.1⟩).2))⟩ (hge ⟨t,t.2.1⟩) z
        ∂((μ i).probability ⟨τ ⟨t,t.2.1⟩,C.subset_domain i (hC i (hBA (τ ⟨t,t.2.1⟩).2))⟩ :
          Measure _)) ≤ a i) :
    ∃ e : ∀ t : A, C.Space ⟨τ t,hBA (τ t).2⟩ → C.Space t,
      (∀ t, Isometry (e t)) ∧ ∀ (t : A) (i : Bool),
      (∫⁻ z, ∫⁻ x, edist (C.embedding i ⟨t,hC i t.2⟩ x)
        (e t (C.embedding i ⟨τ t,hC i (hBA (τ t).2)⟩ z))
        ∂(F i).kernel ⟨t,C.subset_domain i (hC i t.2)⟩
          ⟨τ t,C.subset_domain i (hC i (hBA (τ t).2))⟩ (hge t) z
        ∂((μ i).probability ⟨τ t,C.subset_domain i (hC i (hBA (τ t).2))⟩ : Measure _)) ≤ a i := by
  classical
  have hex (t : A) : ∃ e : C.Space ⟨τ t,hBA (τ t).2⟩ → C.Space t,
      Isometry e ∧ ∀ i : Bool,
      (∫⁻ z, ∫⁻ x, edist (C.embedding i ⟨t,hC i t.2⟩ x)
        (e (C.embedding i ⟨τ t,hC i (hBA (τ t).2)⟩ z))
        ∂(F i).kernel ⟨t,C.subset_domain i (hC i t.2)⟩
          ⟨τ t,C.subset_domain i (hC i (hBA (τ t).2))⟩ (hge t) z
        ∂((μ i).probability ⟨τ t,C.subset_domain i (hC i (hBA (τ t).2))⟩ : Measure _)) ≤ a i := by
    by_cases ht : (t : ℝ) ∈ B
    · have heq : (⟨τ t,hBA (τ t).2⟩ : A) = t := Subtype.ext (hfix t ht)
      have hself (s : A) (heq : s = t) (hst : (t : ℝ) ≤ s) :
          ∃ e : C.Space s → C.Space t, Isometry e ∧ ∀ i : Bool,
          (∫⁻ z, ∫⁻ x, edist (C.embedding i ⟨t,hC i t.2⟩ x)
            (e (C.embedding i ⟨s,hC i s.2⟩ z))
            ∂(F i).kernel ⟨t,C.subset_domain i (hC i t.2)⟩
              ⟨s,C.subset_domain i (hC i s.2)⟩ hst z
            ∂((μ i).probability ⟨s,C.subset_domain i (hC i s.2)⟩ : Measure _)) ≤ a i := by
        subst s
        refine ⟨id,isometry_id,?_⟩
        intro i
        simp [(F i).kernel_refl, Kernel.id_apply]
      exact hself ⟨τ t,hBA (τ t).2⟩ heq (hge t)
    · exact hnew ⟨t,t.2,ht⟩
  choose e he hc using hex
  exact ⟨e,he,hc⟩
end Bamler.MetricFlow.Correspondence
