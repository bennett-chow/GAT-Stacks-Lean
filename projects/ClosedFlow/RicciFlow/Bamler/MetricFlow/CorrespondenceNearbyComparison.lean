/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ComparisonTimeRounding
import RicciFlow.Bamler.MetricFlow.CorrespondenceSpatialFamily
/-! # Exact old-correspondence preservation with actual comparison couplings -/
open Set Filter TopologicalSpace MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
universe u v w
namespace Bamler.MetricFlow.Correspondence
variable {I : Bool → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A B : Set ℝ}
/-- Extend the ENTIRE original binary correspondence exactly, then construct
an actual all-time comparison. Its couplings are the original comparison
couplings pushed independently backward; no distance infimum is assumed attained. -/
theorem exists_extension_comparison_of_nearby_models
    (C : Correspondence.{u, v} F B) (μ : ∀ i, (F i).ConjugateHeatFlow)
    (hBA : B ⊆ A) (hA : ∀ i, A ⊆ I i) (hC : C.IsFullyDefinedOn B)
    (τ : A → B) (hτ : Monotone τ) (hge : ∀ t : A, (t : ℝ) ≤ τ t)
    (hfix : ∀ t : A, (t : ℝ) ∈ B → (τ t : ℝ) = t)
    (H : Bool → NNReal) (hH : ∀ i, (F i).IsHConcentrated (H i))
    (m : ∀ (i : Bool) (t : (A \ B : Set ℝ)),
      Metric.CommonEmbedding ((F i).Slice ⟨t,hA i t.2.1⟩)
        ((F i).Slice ⟨τ ⟨t,t.2.1⟩,C.subset_domain i (hC i (τ ⟨t,t.2.1⟩).2)⟩))
    (a : Bool → ℝ≥0∞)
    (hm : ∀ (i : Bool) (t : (A \ B : Set ℝ)),
      (∫⁻ y, ∫⁻ x, edist ((m i t).left x) ((m i t).right y)
        ∂(F i).kernel ⟨t,hA i t.2.1⟩
          ⟨τ ⟨t,t.2.1⟩,C.subset_domain i (hC i (τ ⟨t,t.2.1⟩).2)⟩ (hge ⟨t,t.2.1⟩) y
        ∂((μ i).probability ⟨τ ⟨t,t.2.1⟩,C.subset_domain i (hC i (τ ⟨t,t.2.1⟩).2)⟩ :
          Measure _)) ≤ a i)
    {d : ℝ≥0∞} (htime : ∀ t : A,
      ENNReal.ofReal ((H false : ℝ) * ((τ t : ℝ) - t)) ^ (1 / (2 : ℝ)) +
      ENNReal.ofReal ((H true : ℝ) * ((τ t : ℝ) - t)) ^ (1 / (2 : ℝ)) ≤ d)
    {r R : ℝ} (D : C.AdmissibleComparison false true (μ false) (μ true) B r)
    (hR : 0 < R) (hsmall : a false + ENNReal.ofReal r + a true + d ≤ ENNReal.ofReal R) :
    ∃ E : Correspondence.{u, v} F A, ∃ _hE : E.IsFullyDefinedOn A,
      E.restrictTime hBA = C ∧
      ∃ D' : E.AdmissibleComparison false true (μ false) (μ true) A R,
        D'.exceptional = ∅ ∧
        ∀ t : A, D'.coupling ⟨t,D'.retained t.2⟩ =
          ((F false).kernel ⟨t,hA false t.2⟩
            ⟨τ t,C.subset_domain false (hC false (τ t).2)⟩ (hge t) ∥ₖ
          (F true).kernel ⟨t,hA true t.2⟩
            ⟨τ t,C.subset_domain true (hC true (τ t).2)⟩ (hge t)) ∘ₘ
              D.coupling ⟨τ t,D.retained (τ t).2⟩ := by
  obtain ⟨E,hE,hold,hcross⟩ := C.exists_exact_extension_of_nearby_models
    hBA hA hC (fun t => τ ⟨t,t.2.1⟩) (m false) (m true)
  subst C
  have hnew' : ∀ t : (A \ B : Set ℝ), ∃ e : E.Space ⟨τ ⟨t,t.2.1⟩,hBA (τ ⟨t,t.2.1⟩).2⟩ →
      E.Space ⟨t,t.2.1⟩, Isometry e ∧ ∀ i : Bool,
      (∫⁻ z, ∫⁻ x, edist (E.embedding i ⟨t,hE i t.2.1⟩ x)
        (e (E.embedding i ⟨τ ⟨t,t.2.1⟩,hE i (hBA (τ ⟨t,t.2.1⟩).2)⟩ z))
        ∂(F i).kernel ⟨t,E.subset_domain i (hE i t.2.1)⟩
          ⟨τ ⟨t,t.2.1⟩,E.subset_domain i (hE i (hBA (τ ⟨t,t.2.1⟩).2))⟩ (hge ⟨t,t.2.1⟩) z
        ∂((μ i).probability ⟨τ ⟨t,t.2.1⟩,E.subset_domain i (hE i (hBA (τ ⟨t,t.2.1⟩).2))⟩ :
          Measure _)) ≤ a i := by
    intro t
    obtain ⟨e,he,hl,hr⟩ := hcross t
    refine ⟨e,he,?_⟩
    intro i
    cases i
    · exact (lintegral_congr fun y => lintegral_congr fun x => hl x y).trans_le (hm false t)
    · exact (lintegral_congr fun y => lintegral_congr fun x => hr x y).trans_le (hm true t)
  obtain ⟨e,he,hcost⟩ := E.exists_spatial_family_of_new_times hE μ hBA τ hge hfix a hnew'
  obtain ⟨D',hex,heq⟩ := D.exists_of_time_rounding E false true (μ false) (μ true)
    (fun _ ht => ⟨hE false ht,hE true ht⟩) hBA τ hτ hge (hH false) (hH true)
    e he (fun t => hcost t false) (fun t => hcost t true) htime hR hsmall
  exact ⟨E,hE,rfl,D',hex,heq⟩
end Bamler.MetricFlow.Correspondence
