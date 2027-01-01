/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.SignedMovingTest

/-!
# Moving tests against signed densities with bounded absolute mass

A uniform bound on the integrals of the absolute densities replaces positivity
and probability normalization. Both the densities and the base measures may
vary. This applies in particular to signed finite parametrices.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RicciFlow.Analysis.Integration.Measure

/-- A jointly continuous moving test with one common compact support preserves
a signed weak limit on a possibly noncompact space with varying measures. -/
theorem tendsto_integral_signed_density_mul_of_common_compact_test
    {T X : Type*} [TopologicalSpace T] [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {S : Set T} {q : T} (hq : q ∈ S) {l : Filter T} (hl : l ≤ 𝓝[S] q)
    {Q : Set X} (hQ : IsCompact Q)
    (μ : T → Measure X) (u h : T → X → ℝ)
    (hh : ContinuousOn (Function.uncurry h) (S ×ˢ univ))
    (hz : ∀ t ∈ S, ∀ x ∉ Q, h t x = 0) {B : ℝ} (hB : 0 ≤ B)
    (hu : ∀ᶠ i in l, Integrable (u i) (μ i) ∧ (∫ x, |u i x| ∂μ i) ≤ B) {a : ℝ}
    (hlim : Tendsto (fun i => ∫ x, u i x * h q x ∂μ i) l (𝓝 a)) :
    Tendsto (fun i => ∫ x, u i x * h i x ∂μ i) l (𝓝 a) := by
  have hc (t : T) (ht : t ∈ S) : Continuous (h t) :=
    hh.comp_continuous (continuous_const.prodMk continuous_id) (fun x => ⟨ht, mem_univ x⟩)
  have hi (t : T) (ht : t ∈ S) (i : T) (hi : Integrable (u i) (μ i)) :
      Integrable (fun x => u i x * h t x) (μ i) := by
    obtain ⟨C, hC⟩ := hQ.exists_bound_of_continuousOn (hc t ht).continuousOn
    exact hi.mul_bdd (hc t ht).aestronglyMeasurable
      (Eventually.of_forall fun x => show ‖h t x‖ ≤ max C 0 from by
        by_cases hx : x ∈ Q
        · exact (hC x hx).trans (le_max_left _ _)
        · rw [hz t ht x hx, norm_zero]
          exact le_max_right _ _)
  have huni := RicciFlow.Topology.tendstoUniformly_of_continuousOn_common_compact_support
    hq hQ hh hz
  apply tendsto_integral_signed_density_mul_of_uniform μ u h (h q) hB ?_ ?_ hlim
  · filter_upwards [hu, hl self_mem_nhdsWithin] with i hi' hiS
    exact ⟨hi'.1, hi'.2, hi i hiS i hi'.1, hi q hq i hi'.1⟩
  · rw [Metric.tendstoUniformly_iff] at huni ⊢
    exact fun ε hε => (huni ε hε).filter_mono hl

end RicciFlow.Analysis.Integration.Measure
