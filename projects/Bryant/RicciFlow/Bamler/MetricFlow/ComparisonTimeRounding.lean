/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceRoundedCouplings
/-! # Actual comparisons from a restricted-time comparison -/
open Set Filter TopologicalSpace MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
universe u v w
namespace Bamler.MetricFlow.Correspondence
variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A B : Set ℝ}
/-- An actual comparison on the sampled times constructs an all-time comparison
with no exceptional set. Every coupling is exactly the parallel backward push
of the ORIGINAL sampled comparison coupling. -/
theorem AdmissibleComparison.exists_of_time_rounding
    (C : Correspondence.{u, v} F A) (i j : ι)
    (μ : (F i).ConjugateHeatFlow) (ν : (F j).ConjugateHeatFlow)
    (hfull : A ⊆ C.commonTimes i j) (hBA : B ⊆ A)
    {r R : ℝ} (D : (C.restrictTime hBA).AdmissibleComparison i j μ ν B r)
    (τ : A → B) (hτ : Monotone τ) (hge : ∀ t : A, (t : ℝ) ≤ τ t)
    {H₁ H₂ : NNReal} (hH₁ : (F i).IsHConcentrated H₁) (hH₂ : (F j).IsHConcentrated H₂)
    (e : ∀ t : A, C.Space ⟨τ t,hBA (τ t).2⟩ → C.Space t)
    (he : ∀ t, Isometry (e t)) {a c d : ℝ≥0∞}
    (hleft : ∀ s : A,
      (∫⁻ z, ∫⁻ x, edist (C.embedding i ⟨s,(hfull s.2).1⟩ x)
        (e s (C.embedding i ⟨τ s,(hfull (hBA (τ s).2)).1⟩ z))
        ∂(F i).kernel ⟨s,C.subset_domain i (hfull s.2).1⟩
          ⟨τ s,C.subset_domain i (hfull (hBA (τ s).2)).1⟩ (hge s) z
        ∂(μ.probability ⟨τ s,C.subset_domain i (hfull (hBA (τ s).2)).1⟩ : Measure _)) ≤ a)
    (hright : ∀ s : A,
      (∫⁻ z, ∫⁻ x, edist (C.embedding j ⟨s,(hfull s.2).2⟩ x)
        (e s (C.embedding j ⟨τ s,(hfull (hBA (τ s).2)).2⟩ z))
        ∂(F j).kernel ⟨s,C.subset_domain j (hfull s.2).2⟩
          ⟨τ s,C.subset_domain j (hfull (hBA (τ s).2)).2⟩ (hge s) z
        ∂(ν.probability ⟨τ s,C.subset_domain j (hfull (hBA (τ s).2)).2⟩ : Measure _)) ≤ c)
    (htime : ∀ t : A,
      ENNReal.ofReal ((H₁ : ℝ) * ((τ t : ℝ) - t)) ^ (1 / (2 : ℝ)) +
      ENNReal.ofReal ((H₂ : ℝ) * ((τ t : ℝ) - t)) ^ (1 / (2 : ℝ)) ≤ d)
    (hR : 0 < R) (hsmall : a + ENNReal.ofReal r + c + d ≤ ENNReal.ofReal R) :
    ∃ E : C.AdmissibleComparison i j μ ν A R, E.exceptional = ∅ ∧
      ∀ t : A, E.coupling ⟨t,E.retained t.2⟩ =
        ((F i).kernel ⟨t,C.subset_domain i (hfull t.2).1⟩
          ⟨τ t,C.subset_domain i (hfull (hBA (τ t).2)).1⟩ (hge t) ∥ₖ
        (F j).kernel ⟨t,C.subset_domain j (hfull t.2).2⟩
          ⟨τ t,C.subset_domain j (hfull (hBA (τ t).2)).2⟩ (hge t)) ∘ₘ
          D.coupling ⟨τ t,D.retained (τ t).2⟩ := by
  let toA (t : C.commonTimes i j) : A := ⟨t,C.subset_ambient i t.2.1⟩
  let τ' (t : C.commonTimes i j) : C.commonTimes i j := ⟨τ (toA t),hfull (hBA (τ (toA t)).2)⟩
  have hτ' : Monotone τ' := fun _ _ h => hτ h
  let q (t : C.commonTimes i j) := D.coupling ⟨τ (toA t),D.retained (τ (toA t)).2⟩
  obtain ⟨E,hE,hcoupling⟩ := C.exists_comparison_of_rounded_couplings i j μ ν hfull
    τ' hτ' (fun t => hge (toA t)) hH₁ hH₂ q
    (fun t => D.isCoupling ⟨τ (toA t),D.retained (τ (toA t)).2⟩)
    (fun t => e (toA t)) (fun t => he (toA t))
    (fun s t hst => D.kernel_cost_le
      ⟨τ (toA s),D.retained (τ (toA s)).2⟩
      ⟨τ (toA t),D.retained (τ (toA t)).2⟩ (hτ hst))
    (fun s => hleft (toA s)) (fun s => hright (toA s))
    (fun t => htime (toA t)) hR hsmall
  exact ⟨E,hE,hcoupling⟩
end Bamler.MetricFlow.Correspondence
