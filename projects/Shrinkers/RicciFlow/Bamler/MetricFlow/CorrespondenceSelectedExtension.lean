/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceNearbyModels
import RicciFlow.Bamler.MetricFlow.NearMinimalSpatialModels
/-! # One exact correspondence extension before all accuracies -/
universe u v w
open Set MeasureTheory
open scoped ENNReal
namespace Bamler.MetricFlow.Correspondence
/-- One exact old-correspondence-preserving extension chosen before every
accuracy test. Both actual canonical cross costs are near-minimal against
EVERY competitor, with error the square root of the time gap. -/
theorem exists_exact_near_minimal_extension {I : Bool → Set ℝ}
    {F : ∀ i, MetricFlow.{u} (I i)} {A B : Set ℝ}
    (C : Correspondence.{u, v} F B) (μ : ∀ i, (F i).ConjugateHeatFlow)
    (hBA : B ⊆ A) (hA : ∀ i, A ⊆ I i) (hC : C.IsFullyDefinedOn B)
    (τ : (A \ B : Set ℝ) → B) (hτ : ∀ t : (A \ B : Set ℝ), (t : ℝ) < τ t) :
    ∃ E : Correspondence.{u, v} F A, ∃ hE : E.IsFullyDefinedOn A,
      E.restrictTime hBA = C ∧
      ∀ t : (A \ B : Set ℝ), ∃ e : C.Space (τ t) → E.Space ⟨t,t.2.1⟩,
        Isometry e ∧ ∀ i : Bool,
          ∀ f : Metric.CommonEmbedding ((F i).Slice ⟨t,hA i t.2.1⟩)
            ((F i).Slice ⟨τ t,C.subset_domain i (hC i (τ t).2)⟩),
          (∫⁻ y, ∫⁻ x, edist (E.embedding i ⟨t,hE i t.2.1⟩ x)
            (e (C.embedding i ⟨τ t,hC i (τ t).2⟩ y))
            ∂(F i).kernel ⟨t,hA i t.2.1⟩
              ⟨τ t,C.subset_domain i (hC i (τ t).2)⟩ (hτ t).le y
            ∂((μ i).probability ⟨τ t,C.subset_domain i (hC i (τ t).2)⟩ :
              Measure ((F i).Slice ⟨τ t,C.subset_domain i (hC i (τ t).2)⟩))) ≤
          (∫⁻ y, ∫⁻ x, edist (f.left x) (f.right y)
            ∂(F i).kernel ⟨t,hA i t.2.1⟩
              ⟨τ t,C.subset_domain i (hC i (τ t).2)⟩ (hτ t).le y
            ∂((μ i).probability ⟨τ t,C.subset_domain i (hC i (τ t).2)⟩ :
              Measure ((F i).Slice ⟨τ t,C.subset_domain i (hC i (τ t).2)⟩))) +
            ENNReal.ofReal (Real.sqrt ((τ t : ℝ) - t)) := by
  choose models hmodels using fun i => (F i).exists_near_minimal_spatial_models (μ i)
  let m (i : Bool) (t : (A \ B : Set ℝ)) := models i ⟨t,hA i t.2.1⟩
    ⟨τ t,C.subset_domain i (hC i (τ t).2)⟩ (hτ t)
  obtain ⟨E,hE,hold,hcross⟩ :=
    C.exists_exact_extension_of_nearby_models hBA hA hC τ (m false) (m true)
  refine ⟨E,hE,hold,?_⟩
  intro t
  obtain ⟨e,he,hl,hr⟩ := hcross t
  have hc (i : Bool) (x : (F i).Slice ⟨t,hA i t.2.1⟩)
      (y : (F i).Slice ⟨τ t,C.subset_domain i (hC i (τ t).2)⟩) :
      edist (E.embedding i ⟨t,hE i t.2.1⟩ x)
        (e (C.embedding i ⟨τ t,hC i (τ t).2⟩ y)) =
          edist ((m i t).left x) ((m i t).right y) := by
    cases i
    · exact hl x y
    · exact hr x y
  refine ⟨e,he,?_⟩
  intro i f
  calc
    _ = ∫⁻ y, ∫⁻ x, edist ((m i t).left x) ((m i t).right y)
        ∂(F i).kernel ⟨t,hA i t.2.1⟩
          ⟨τ t,C.subset_domain i (hC i (τ t).2)⟩ (hτ t).le y
        ∂((μ i).probability ⟨τ t,C.subset_domain i (hC i (τ t).2)⟩ :
          Measure ((F i).Slice ⟨τ t,C.subset_domain i (hC i (τ t).2)⟩)) :=
      lintegral_congr (fun y => lintegral_congr (fun x => hc i x y))
    _ ≤ _ := hmodels i _ _ (hτ t) f
end Bamler.MetricFlow.Correspondence
